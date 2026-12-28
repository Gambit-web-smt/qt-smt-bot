#!/usr/bin/env python3
"""
Backtest of the 6H sweep + TCISD / MSS strategy, trigger and entry on 15m vs 5m, using the same sweep6h() as the alert bot (bot.py).

  python backtest_15m.py --days 180
Output: backtest_results/summary.md and one trades CSV per set.
"""
import argparse
import csv
import os
import time
from datetime import datetime

import bot

HOUR = 3_600_000
OUT = "backtest_results"
COSTS = {"Set 1": 0.10, "Set 2": 0.03, "Set 3": 0.04}   # assumed round trip cost, % of price
TFS = (15, 5)
FIELDS = ["time_ny", "tf", "trigger", "sd", "asset", "side", "reason", "entry", "stop", "target", "result",
          "gross_R", "cost_R", "R"]


def fetch_long(asset, tf, n_bars, want_start):
    """try the sources in order, keep the one whose history reaches back furthest"""
    best, name = None, None
    for prov, sym in asset.get("fast", []) + asset["src"]:
        try:
            d = bot.PROVIDERS[prov](sym, tf, n_bars)
        except Exception as e:  # noqa: BLE001
            print(f"   ! {asset['name']} via {prov}: {e}", flush=True)
            continue
        if d and (best is None or min(d) < min(best)):
            best, name = d, f"{prov} {sym}"
        if best and min(best) <= want_start + 4 * 24 * HOUR:
            break
    return best, name


def score(row, data, cost_pct, now):
    """adds gross_R, cost_R and net R to the row; False while the trade is still running"""
    entry, stop, target = float(row["entry"]), float(row["stop"]), float(row["target"])
    risk = abs(entry - stop)
    if row["result"] == "sl":
        gross = -1.0
    elif row["result"] == "tp":
        gross = abs(target - entry) / risk
    else:
        end = row["known_ms"] + bot.TRACK_HOURS * HOUR
        if row["result"] != "open" or now < end:
            return False
        row["result"] = "timeout"
        last = data[max(t for t in data if t <= end)][3]
        gross = (last - entry if row["side"] == "bull" else entry - last) / risk
    cost = entry * cost_pct / 100 / risk
    row.update(gross_R=round(gross, 2), cost_R=round(cost, 2), R=round(gross - cost, 2),
               time_ny=datetime.fromtimestamp(row["known_ms"] / 1000, tz=bot.NY).strftime("%Y-%m-%d %H:%M"))
    return True


def stats(rows, weeks):
    rs = [r["R"] for r in rows]
    if not rs:
        return "0 | – | – | – | – | – | – | –"
    eq = peak = dd = 0.0
    for x in rs:
        eq += x
        peak = max(peak, eq)
        dd = max(dd, peak - eq)
    return (f"{len(rs)} | {len(rs) / weeks:.1f} | {sum(x > 0 for x in rs) / len(rs):.0%} | "
            f"{sum(r['gross_R'] for r in rows):+.1f} | {eq:+.1f} | {sum(sorted(rs, reverse=True)[3:]):+.1f} | "
            f"{dd:.1f} | {sum(r['result'] == 'timeout' for r in rows)}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--days", type=int, default=180)
    ap.add_argument("--tp-sd", type=float, default=bot.SWEEP_SD)
    a = ap.parse_args()
    targets = sorted({a.tp_sd, bot.SWEEP_SD_FAR}, reverse=True)

    now = int(time.time() * 1000)
    start = now - a.days * 24 * HOUR
    os.makedirs(OUT, exist_ok=True)
    table = ["| Set | TF | Trigger | Target | Trades | Per week | Win | Gross R | Net R | Net without best 3 | Max DD | Timeouts |",
             "|---|---|---|---|---|---|---|---|---|---|---|---|"]
    notes = []

    for set_name in bot.ENABLED_SETS:
        assets = bot.SETS[set_name]
        frames = {}
        for tf in TFS:
            data = []
            for asset in assets:
                d, src = fetch_long(asset, tf, (a.days + 3) * 1440 // tf, start - 3 * 24 * HOUR)
                if d is None:
                    break
                data.append(d)
                first = datetime.fromtimestamp(min(d) / 1000, tz=bot.NY)
                notes.append(f"- {set_name} {asset['name']} {tf}m: {len(d)} candles from {first:%Y-%m-%d} ({src})")
                print(notes[-1], flush=True)
            if len(data) == len(assets):
                frames[tf] = data
        if not frames:
            notes.append(f"- {set_name}: skipped, no data")
            continue

        # same start date for both timeframes, so the comparison is fair
        begin = max([start] + [min(d) + 24 * HOUR for data in frames.values() for d in data])
        weeks = (now - begin) / (7 * 24 * HOUR)
        notes.append(f"- {set_name}: trades compared from {datetime.fromtimestamp(begin / 1000, tz=bot.NY):%Y-%m-%d}")
        names = [x["name"] for x in assets]
        trades = []
        for tf, data in frames.items():
            for trigger in ("first", "tcisd", "mss"):
                signals = [x for x in bot.sweep6h(names, data, now, trigger, tf) if x["ts"] >= begin]
                for sd in targets:
                    rows = {}
                    for x in signals:
                        r = bot.sweep_record(set_name, names[0], x, sd, tf)
                        if r:
                            rows[r["id"]] = r
                    bot.update_results(rows, {(set_name, tf): data[0]}, now)
                    done = [r for r in sorted(rows.values(), key=lambda r: r["known_ms"])
                            if score(r, data[0], COSTS[set_name], now)]
                    for r in done:
                        r.update(trigger=trigger, sd=sd)
                    trades += done
                    table.append(f"| {set_name} ({names[0]}) | {tf}m | {trigger} | {sd:g} | {stats(done, weeks)} |")

        with open(f"{OUT}/trades_{set_name.replace(' ', '').lower()}.csv", "w", newline="", encoding="utf-8") as f:
            w = csv.DictWriter(f, FIELDS, extrasaction="ignore")
            w.writeheader()
            w.writerows(trades)

    text = (f"# 6H sweep backtest, 15m vs 5m: last {a.days} days, timeout {bot.TRACK_HOURS}h\n\n" + "\n".join(table)
            + "\n\n\"first\" = TCISD or MSS, whichever closes first (the alert bot uses this on 15m). Both timeframes are tested over the same dates. Trades are on the first "
              "asset of each set. Net R includes the assumed costs. A candle touching both stop and target is a loss.\n\n"
              "## Data used\n" + "\n".join(notes) + "\n")
    with open(f"{OUT}/summary.md", "w", encoding="utf-8") as f:
        f.write(text)
    print(text)
    if os.environ.get("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as f:
            f.write(text)


if __name__ == "__main__":
    main()



