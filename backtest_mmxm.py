#!/usr/bin/env python3
"""
Backtest of the bot's SMT + TCISD signals, MMXM filter OFF vs ON.
BTC / ETH / XRP, 15m candles, Day cycle, key level on 4H.

Put this file next to the updated bot file, then:
    python backtest_mmxm.py                      # 180 days, bot_qt_mmxm.txt
    python backtest_mmxm.py --days 365 --bot bot.py

Entry = close of the confirming candle, stop = SMT extreme. Stop and target in one candle counts as a loss.
Still open after 24h = closed at market. The MSS entry is NOT tested.
"""
import argparse, csv, os, time, importlib.util
from importlib.machinery import SourceFileLoader

p = argparse.ArgumentParser()
p.add_argument("--days", type=int, default=180)
p.add_argument("--bot", default="bot_qt_mmxm.txt")
p.add_argument("--cost", type=float, default=0.10, help="round trip fee + slippage, percent")
a = p.parse_args()

path = a.bot if os.path.isabs(a.bot) else os.path.join(os.path.dirname(os.path.abspath(__file__)), a.bot)
loader = SourceFileLoader("bot", path)
bot = importlib.util.module_from_spec(importlib.util.spec_from_loader("bot", loader))
loader.exec_module(bot)
bot.SEND_CHART = False
_print = bot.log
bot.log = lambda *x: None

TF, HOLD = 15, 96                       # 96 x 15m = 24h
assets = bot.SETS["Set 1"]
names = [x["name"] for x in assets]

def load(asset, tf, n):
    d, src = bot.fetch_asset(asset, n, tf)
    if d is None:
        raise SystemExit(f"{asset['name']} {tf}m: {src}")
    days = (max(d) - min(d)) / 86400_000
    _print(f"{asset['name']} {tf}m: {len(d)} candles ({days:.0f} days) via {src}")
    return d

data = [load(x, TF, a.days * 96) for x in assets]
htf = bot.resample(load(assets[0], 60, (a.days + 40) * 24), "4hu")
now = int(time.time() * 1000)
ref = data[0]
keys = sorted(ref)
pos = {k: i for i, k in enumerate(keys)}

def trade(r, target):
    """result in R after costs, or None when the trade cannot be taken"""
    k = int(r["confirm_ms"]) - TF * 60_000
    if k not in pos:
        return None
    i, entry, stop, bull = pos[k], ref[k][3], float(r["stop"]), r["side"] == "bull"
    s = 1 if bull else -1
    risk = s * (entry - stop)
    if risk <= 0:
        return None
    tp = entry + s * 2 * risk if target == "2R" else (float(r["mm_target"]) if r["mm_target"] else None)
    if tp is None or s * (tp - entry) <= 0:
        return None
    cost = entry * a.cost / 100 / risk
    later = keys[i + 1:i + 1 + HOLD]
    for t in later:
        _, h, l, _ = ref[t]
        if (l <= stop) if bull else (h >= stop):
            return -1 - cost
        if (h >= tp) if bull else (l <= tp):
            return s * (tp - entry) / risk - cost
    if len(later) < HOLD:                # still running
        return None
    return s * (ref[later[-1]][3] - entry) / risk - cost

out = []
print(f"\n{'filter':7}{'target':8}{'trades':>7}{'win%':>7}{'avg R':>8}{'total R':>9}{'max DD':>8}")
for on in (False, True):
    bot.FILTER_MMXM = on
    bot.RECORDS.clear()
    bot.BIAS.clear()
    bot.detect_set("Set 1", names, data, now, a.days * 1440, TF, ["Day"], htf)
    sigs = sorted((r for r in bot.RECORDS.values() if r["status"] == "signal"), key=lambda r: r["confirm_ms"])
    for target in ("range", "2R"):
        res = []
        for r in sigs:
            x = trade(r, target)
            if x is not None:
                res.append(x)
                out.append([on, target, r["confirm_ms"], r["side"], r["stop"], r["mm_target"], round(x, 3)])
        eq = peak = dd = 0.0
        for x in res:
            eq += x
            peak = max(peak, eq)
            dd = max(dd, peak - eq)
        n = len(res)
        win = 100 * sum(x > 0 for x in res) / n if n else 0
        print(f"{'ON' if on else 'OFF':7}{target:8}{n:>7}{win:>7.1f}{eq / n if n else 0:>8.2f}{eq:>9.1f}{dd:>8.1f}")

with open("backtest_trades.csv", "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["mmxm_filter", "target", "confirm_ms", "side", "stop", "range_target", "result_R"])
    w.writerows(out)
print("\nSaved backtest_trades.csv")
