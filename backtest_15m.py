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
from collections import Counter
from datetime import datetime

import bot

TF, CYCLE, HOUR = 15, "Day", 3_600_000
OUT = "backtest_results"
FIELDS = ["time_ny", "asset", "side", "quarter", "mmxm", "mm_why", "mm4h", "mm4h_why", "entry", "stop", "target",
          "result", "R", "gross_R", "cost_R", "stop_pct", "smt_stop",
          "stop_4h", "result_4h", "R_4h", "mmxm_stop", "mmxm_target", "mmxm_result", "mmxm_R", "mae", "max_sd"]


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


def model_4h(bars, ts, daily, t_ms, side):
    """("yes"/"no", reason, model terminus = invalidation) for a trade of direction `side` at t_ms. Only candles closed by then are used.
    A 4H model counts when it tapped a daily PD array, has its MSS and has not repriced to O.C. yet;
    if both a buy and a sell model qualify, the one with the newer reversal wins."""
    n = bisect.bisect_right(ts, t_ms - 240 * 60_000)
    live, why = [], {}
    for bull in (True, False):
        d = "bull" if bull else "bear"
        m = bot.mm_model(bars[:n], ts[:n], daily, 1440, bull)
        if not m:
            why[d] = "no 4H model"
        elif not m["pda"]:
            why[d] = "no daily PD array at the reversal"
        elif not m["mss"]:
            why[d] = "no MSS yet"
        elif m["phase"] == "repriced to O.C.":
            why[d] = "already repriced to O.C."
        else:
            live.append((m["t_ts"], d, m["terminus"]))
    if live and max(live)[1] == side:
        return "yes", "", max(live)[2]
    return "no", why.get(side, "opposite 4H model is newer"), None


def day_extreme(data, t_ms, bull):
    """MMXM invalidation on 15m: the lowest low (buy) / highest high (sell) made after Q1 of the Day cycle
    (from 00:00 NY) up to the entry, i.e. the extreme of the sweep that started the reversal."""
    ts = t_ms - TF * 60_000                          # the entry candle
    values = []
    while ts in data or not values:
        if ts in data:
            values.append(data[ts][2 if bull else 1])
        ts -= TF * 60_000
        if bot.quarter_index(ts, CYCLE) == 0:
            break
    return min(values) if bull else max(values)


COSTS = {"Set 1": 0.10, "Set 2": 0.03, "Set 3": 0.04}   # assumed round trip cost, % of price


def h4_model_start(h4_ts, h4, level, bull, t_ms):
    """open time of the newest closed 4H candle that made the 4H invalidation level"""
    for t in reversed(h4_ts):
        if t + 240 * 60_000 <= t_ms and h4[t][2 if bull else 1] == level:
            return t
    return t_ms


def model_15m(bars, ts, h4, t_ms, side):
    """(stop, target, "") from the 15m MMXM at the entry, or (None, None, reason).
    Needs a 4H PD array and a 15m MSS. Stop = the swing that launched the MSS (model reversal),
    target = the original consolidation."""
    n = bisect.bisect_right(ts, t_ms - TF * 60_000)
    lo = max(0, n - bot.MM_LOOKBACK - bot.MM_OC_LEN - 10)
    m = bot.mm_model(bars[lo:n], ts[lo:n], h4, 240, side == "bull")
    why = ("no 15m model" if not m else "no 4H PD array" if not m["pda"] else "no 15m MSS yet" if not m["mss"]
           else "already repriced to O.C." if m["phase"] == "repriced to O.C." else "")
    return (None, None, why) if why else (m["terminus"], m["oc"], "")


def stats(rows):
    rows = sorted(rows, key=lambda r: int(r["known_ms"]))
    rs = [r["R"] for r in rows]
    if not rs:
        return "0 | – | – | – | – | – | – | – | –"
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
            f"{sum(r['gross_R'] for r in rows):+.1f} | {eq:+.1f} | {eq / len(rs):+.2f} | {pf} | {dd:.1f} | {max(rs):+.1f}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--days", type=int, default=180)
    ap.add_argument("--tp-sd", type=float, default=bot.TARGET_SD, help="target SD level, e.g. -2 or -3.5")
    for name, pct in COSTS.items():
        ap.add_argument(f"--cost-{name.replace(' ', '').lower()}", type=float, default=pct,
                        help=f"{name} round trip cost in %% of price")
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
    table = ["| Set | Filter | Trades | TP/SL/Time | Win | Gross R | Net R | Avg R | PF | Max DD (R) | Best R |",
             "|---|---|---|---|---|---|---|---|---|---|---|"]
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
        else:
            notes.append(f"- {set_name}: {len(daily)} daily candles for the 4H model ({src})")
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

        cost_pct = getattr(a, f"cost_{set_name.replace(' ', '').lower()}")
        prices = {(set_name, TF): data[0]}
        day_rows, h4_rows, mm_rows = {}, {}, {}
        ts15 = sorted(data[0])
        bars15 = [data[0][t] for t in ts15]
        mm_why = Counter()
        for k, r in rows.items():
            t_ms, bull, entry = int(r["known_ms"]), r["side"] == "bull", float(r["entry"])
            r["smt_stop"] = r["stop"]
            r["stop"] = (min if bull else max)(day_extreme(data[0], t_ms, bull), float(r["stop"]))  # never tighter than SMT
            r["mm4h"], r["mm4h_why"], level = model_4h(h4_bars, h4_ts, daily, t_ms, r["side"])
            if level is not None:
                since = [c[2 if bull else 1] for t, c in data[0].items() if t_ms - 40 * 24 * HOUR <= t < t_ms
                         and t >= h4_model_start(h4_ts, h4, level, bull, t_ms)]
                if since and (min(since) < level if bull else max(since) > level):
                    r["mm4h"], r["mm4h_why"] = "no", "4H invalidation already broken"
                elif level != entry:
                    h4_rows[k] = dict(r, stop=level)
            stop, target, why = model_15m(bars15, ts15, h4, t_ms, r["side"])
            if not why and not (stop < entry < target if bull else target < entry < stop):
                why = "entry outside stop-target range"
            if why:
                mm_why[why] += 1
            else:
                mm_rows[k] = dict(r, stop=stop, target=target)
            if float(r["stop"]) != entry:
                day_rows[k] = r

        def finish(group):
            bot.update_results(group, prices, now)
            done = []
            for r in sorted(group.values(), key=lambda r: int(r["known_ms"])):
                gross = r_multiple(r, data[0])
                if gross is None:
                    continue
                entry = float(r["entry"])
                risk = abs(entry - float(r["stop"]))
                cost = entry * cost_pct / 100 / risk
                r.update(gross_R=round(gross, 2), cost_R=round(cost, 2), R=round(gross - cost, 2),
                         stop_pct=round(risk / entry * 100, 3),
                         time_ny=datetime.fromtimestamp(int(r["known_ms"]) / 1000, tz=bot.NY).strftime("%Y-%m-%d %H:%M"))
                done.append(r)
            return done

        trades, trades_4h = finish(day_rows), finish(h4_rows)
        trades_mm = finish(mm_rows)
        by_key_mm = {(t["known_ms"], t["side"]): t for t in trades_mm}
        by_key = {(t["known_ms"], t["side"]): t for t in trades_4h}
        for t in trades:
            m = by_key_mm.get((t["known_ms"], t["side"]))
            if m:
                t.update(mmxm_stop=m["stop"], mmxm_target=m["target"], mmxm_result=m["result"], mmxm_R=m["R"])
            h = by_key.get((t["known_ms"], t["side"]))
            if h:
                t.update(stop_4h=h["stop"], result_4h=h["result"], R_4h=h["R"])

        with open(f"{OUT}/trades_{set_name.replace(' ', '').lower()}.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, FIELDS, extrasaction="ignore")
            w.writeheader()
            w.writerows(trades)

        why = Counter(t["mm4h_why"] for t in trades if t["mm4h"] == "no")
        median = lambda g: sorted(t["stop_pct"] for t in g)[len(g) // 2] if g else 0
        notes.append(f"- {set_name}: median stop {median(trades)}% (15m rows), {median(trades_4h)}% (4H row). "
                     f"Cost {cost_pct}%. 4H rejections: "
                     + (", ".join(f"{k} {v}" for k, v in why.most_common()) or "none"))
        notes.append(f"- {set_name} full MMXM row rejections: "
                     + (", ".join(f"{k} {v}" for k, v in mm_why.most_common()) or "none"))
        label = f"{set_name} ({assets[0]['name']})"
        table.append(f"| {label} | SMT only | {stats(trades)} |")
        table.append(f"| {label} | SMT + 15m MMXM | {stats([t for t in trades if t['mmxm'] == 'yes'])} |")
        table.append(f"| {label} | SMT + 4H MMXM | {stats(trades_4h)} |")
        table.append(f"| {label} | Full MMXM (15m MSS stop, O.C. target) | {stats(trades_mm)} |")

    text = (f"# 15m SMT backtest: last {a.days} days, target {a.tp_sd} SD, timeout {bot.TRACK_HOURS}h\n\n"
            + "\n".join(table)
            + "\n\nTrades are taken on the first asset of each set. Net R and the other figures include the assumed costs. "
              "Stops are at the MMXM invalidation: the extreme after Q1 (rows SMT only and 15m MMXM) "
              "or the 4H model terminus (4H row). The Full MMXM row uses the 15m model reversal as stop "
              "and the original consolidation as target. "
              "A candle touching both stop and target counts as a loss.\n\n## Data used\n" + "\n".join(notes) + "\n")
    with open(f"{OUT}/summary.md", "w", encoding="utf-8") as f:
        f.write(text)
    print(text)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write(text)


if __name__ == "__main__":
    main()

