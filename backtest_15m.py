#!/usr/bin/env python3
"""
Backtest of the 15m ("Day" cycle) SMT + TCISD alert, comparing: SMT only, 15m MMXM filter, 4H MMXM direction filter.
Uses the detection code inside bot.py, so the rules are the same as the live alerts.

  python backtest_15m.py --days 90
Output: backtest_results/summary.md and one trades CSV per set.
"""
import argparse
import bisect
import csv
import os
import time
from datetime import datetime

import bot

TF, CYCLE, HOUR = 15, "Day", 3_600_000
OUT = "backtest_results"
FIELDS = ["time_ny", "asset", "side", "quarter", "mmxm", "mm_why", "mm4h", "entry", "stop", "target",
          "result", "R", "mae", "max_sd"]


def fetch_long(asset, n_bars, want_start):
    """try the sources in order, keep the one whose history reaches back furthest"""
    best, name = None, None
    for prov, sym in asset.get("fast", []) + asset["src"]:
        try:
            d = bot.PROVIDERS[prov](sym, TF, n_bars)
        except Exception as e:  # noqa: BLE001
            print(f"   ! {asset['name']} via {prov}: {e}", flush=True)
            continue
        if d and (best is None or min(d) < min(best)):
            best, name = d, f"{prov} {sym}"
        if best and min(best) <= want_start + 4 * 24 * HOUR:
            break
    return best, name


def r_multiple(row, data):
    """result in R (1R = distance entry -> stop). None = not a trade or still running"""
    entry, stop, target = float(row["entry"]), float(row["stop"]), float(row["target"])
    risk = abs(entry - stop)
    if not risk:
        return None
    if row["result"] == "sl":
        return -1.0
    if row["result"] == "tp":
        return abs(target - entry) / risk
    end = int(row["known_ms"]) + bot.TRACK_HOURS * HOUR
    if row["result"] != "open" or max(data) < end:
        return None
    row["result"] = "timeout"                       # close at market after TRACK_HOURS
    last = data[max(t for t in data if t <= end)][3]
    return (last - entry if row["side"] == "bull" else entry - last) / risk


def model_4h(bars, ts, daily, t_ms):
    """direction of the 4H MMXM at time t_ms: "bull", "bear" or "none". Only candles closed by then are used.
    A model counts when it tapped a daily PD array, has its MSS and has not repriced to O.C. yet;
    if both a buy and a sell model qualify, the one with the newer reversal wins."""
    n = bisect.bisect_right(ts, t_ms - 240 * 60_000)
    live = []
    for bull in (True, False):
        m = bot.mm_model(bars[:n], ts[:n], daily, 1440, bull)
        if m and m["pda"] and m["mss"] and m["phase"] != "repriced to O.C.":
            live.append((m["t_ts"], "bull" if bull else "bear"))
    return max(live)[1] if live else "none"


def stats(rows):
    rows = sorted(rows, key=lambda r: int(r["known_ms"]))
    rs = [r["R"] for r in rows]
    if not rs:
        return "0 | – | – | – | – | – | – | –"
    count = lambda k: sum(r["result"] == k for r in rows)
    won = sum(x for x in rs if x > 0)
    lost = -sum(x for x in rs if x < 0)
    eq = peak = dd = 0.0
    for x in rs:
        eq += x
        peak = max(peak, eq)
        dd = max(dd, peak - eq)
    pf = f"{won / lost:.2f}" if lost else "∞"
    return (f"{len(rs)} | {count('tp')}/{count('sl')}/{count('timeout')} | {sum(x > 0 for x in rs) / len(rs):.0%} | "
            f"{eq:+.1f} | {eq / len(rs):+.2f} | {pf} | {dd:.1f} | {max(rs):+.1f}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--days", type=int, default=90)
    ap.add_argument("--tp-sd", type=float, default=bot.TARGET_SD, help="target SD level, e.g. -2 or -3.5")
    a = ap.parse_args()

    bot.TARGET_SD = a.tp_sd
    bot.FILTER_MMXM = False          # keep every signal; the mmxm column splits them afterwards
    bot.SEND_MMXM_STAGES = False
    bot.SEND_CHART = False
    bot.LOG_SIGNALS = True
    bot.CYCLES = [CYCLE]

    now = int(time.time() * 1000)
    start = now - a.days * 24 * HOUR
    warmup = 60                      # extra days so the 4H model and PD arrays exist from the first trade
    n_bars = (a.days + warmup) * 96
    os.makedirs(OUT, exist_ok=True)
    table = ["| Set | Filter | Trades | TP/SL/Time | Win | Total R | Avg R | PF | Max DD (R) | Best R |",
             "|---|---|---|---|---|---|---|---|---|---|"]
    notes = []

    for set_name in bot.ENABLED_SETS:
        assets = bot.SETS[set_name]
        data = []
        for asset in assets:
            d, src = fetch_long(asset, n_bars, start - warmup * 24 * HOUR)
            if d is None:
                break
            data.append(d)
            first = datetime.fromtimestamp(min(d) / 1000, tz=bot.NY)
            notes.append(f"- {set_name} {asset['name']}: {len(d)} candles from {first:%Y-%m-%d} ({src})")
            print(notes[-1], flush=True)
        if len(data) != len(assets):
            notes.append(f"- {set_name}: skipped, no data for one asset")
            continue

        bot.HTF_DATA[(set_name, TF)] = bot.resample(data[0], "4hu")
        h4 = bot.HTF_DATA[(set_name, TF)]
        h4_ts = sorted(h4)
        h4_bars = [h4[t] for t in h4_ts]
        daily, src = bot.get_candles(assets[0], 1440, 260)
        if daily is None:
            notes.append(f"- {set_name}: no daily data, the 4H MMXM row will be empty ({src})")
        bot.RECORDS.clear()
        real_log, bot.log = bot.log, lambda *x: None
        try:
            bot.detect_set(set_name, [x["name"] for x in assets], data, now,
                           (a.days + warmup + 5) * 1440, TF, [CYCLE])
        finally:
            bot.log = real_log

        first_ok = max(start, max(min(d) for d in data) + 2 * 24 * HOUR)
        rows = {k: r for k, r in bot.RECORDS.items()
                if r["known_ms"] >= first_ok and r["status"] == "signal"
                and r["late_candles"] <= bot.MAX_ALERT_DELAY_CANDLES}
        bot.update_results(rows, {(set_name, TF): data[0]}, now)

        trades = []
        for r in sorted(rows.values(), key=lambda r: r["known_ms"]):
            r["R"] = r_multiple(r, data[0])
            if r["R"] is None:
                continue
            r["R"] = round(r["R"], 2)
            r["mm4h"] = "yes" if model_4h(h4_bars, h4_ts, daily, r["known_ms"]) == r["side"] else "no"
            r["time_ny"] = datetime.fromtimestamp(r["known_ms"] / 1000, tz=bot.NY).strftime("%Y-%m-%d %H:%M")
            trades.append(r)

        with open(f"{OUT}/trades_{set_name.replace(' ', '').lower()}.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, FIELDS, extrasaction="ignore")
            w.writeheader()
            w.writerows(trades)

        label = f"{set_name} ({assets[0]['name']})"
        table.append(f"| {label} | SMT only | {stats(trades)} |")
        table.append(f"| {label} | SMT + 15m MMXM | {stats([t for t in trades if t['mmxm'] == 'yes'])} |")
        table.append(f"| {label} | SMT + 4H MMXM | {stats([t for t in trades if t['mm4h'] == 'yes'])} |")

    text = (f"# 15m SMT backtest: last {a.days} days, target {a.tp_sd} SD, timeout {bot.TRACK_HOURS}h\n\n"
            + "\n".join(table)
            + "\n\nTrades are taken on the first asset of each set. No spread, fees or slippage. "
              "A candle touching both stop and target counts as a loss.\n\n## Data used\n" + "\n".join(notes) + "\n")
    with open(f"{OUT}/summary.md", "w", encoding="utf-8") as f:
        f.write(text)
    print(text)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write(text)


if __name__ == "__main__":
    main()
