#!/usr/bin/env python3
"""
5m (Session cycle) backtest of bot.py. Replays the bot candle by candle, so it uses the bot's own rules.

    python backtest_5m.py                 # 30 days, all sets
    python backtest_5m.py --days 60 --delay 3

Two alert types are tested separately, on the FIRST asset of each set:
  TCISD = SMT + TCISD alert: market entry, hard stop at the SMT extreme, target = far side of the Q1 range
  MMXM  = SMT + MMXM alert: limit at the FVG, exit on a CLOSE beyond invalidation, target = O.C.
          (one trade per model; the limit is cancelled after 4h or if target / invalidation comes first)
--delay = candles between the signal and your entry (late runs). Trades still open at the end are left out.
"""
import argparse, bisect, csv, importlib.util, os, re, time
from datetime import datetime

p = argparse.ArgumentParser()
p.add_argument("--days", type=int, default=30)
p.add_argument("--delay", type=int, default=1)
p.add_argument("--cost", type=float, default=0.10, help="round trip fee + slippage, percent")
p.add_argument("--sets", default="Set 1,Set 2,Set 3")
p.add_argument("--bot", default="bot.py")
a = p.parse_args()

spec = importlib.util.spec_from_file_location("bot", os.path.join(os.path.dirname(os.path.abspath(__file__)), a.bot))
bot = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bot)
say = bot.log
bot.log = lambda *x: None
bot.SEND_CHART = False

TF, STEP = 5, 300_000
HOLD, FILL_WAIT = 288, 48                      # 24h to close a trade, 4h to fill a limit
PLAN = re.compile(r"Entry \(FVG limit\) (\S+) · Invalidation: close \w+ (\S+) · Target (\S+) ·")


def load(asset, tf, n):
    d, src = bot.fetch_asset(asset, n, tf)
    if d is None:
        say(f"{asset['name']} {tf}m: no data ({src})")
        return None
    d = {k: v for k, v in d.items() if bot.bar_end(k, tf) <= time.time() * 1000}
    say(f"{asset['name']} {tf}m: {len(d)} candles, {(max(d) - min(d)) / 86400_000:.0f} days, via {src}")
    return d


def simulate(t, keys, ref):
    """t = trade dict; returns result in R after costs, or a text saying why there is no trade"""
    s = 1 if t["bull"] else -1
    start = t["i"] + a.delay                   # candle whose close you act on
    if start >= len(keys):
        return "no data"
    stop, tp = t["stop"], t["target"]
    c0 = ref[keys[start]][3]
    close_stop = t["kind"] == "MMXM"

    def broken(bar):
        v = bar[3] if close_stop else (bar[2] if s == 1 else bar[1])
        return s * (v - stop) < 0 if close_stop else s * (v - stop) <= 0

    def reached(bar):
        return s * ((bar[1] if s == 1 else bar[2]) - tp) >= 0

    if s * (c0 - stop) <= 0 or s * (tp - c0) <= 0:
        return "too late"
    entry, fill = c0, start
    if t["kind"] == "MMXM" and s * (c0 - t["entry"]) > 0:       # price not back at the limit yet
        for j in range(start + 1, min(start + 1 + FILL_WAIT, len(keys))):
            bar = ref[keys[j]]
            if s * ((bar[2] if s == 1 else bar[1]) - t["entry"]) <= 0:
                entry, fill = t["entry"], j
                break
            if reached(bar) or broken(bar):
                return "not filled"
        else:
            return "not filled"
    risk = s * (entry - stop)
    if risk <= 0 or s * (tp - entry) <= 0:
        return "bad levels"
    cost = entry * a.cost / 100 / risk
    if fill > start and broken(ref[keys[fill]]):               # stopped on the fill candle itself
        exit_px = ref[keys[fill]][3] if close_stop else stop
        return s * (exit_px - entry) / risk - cost
    for j in range(fill + 1, min(fill + 1 + HOLD, len(keys))):
        bar = ref[keys[j]]
        if broken(bar):                                        # both in one candle = loss
            exit_px = bar[3] if close_stop else stop
            return s * (exit_px - entry) / risk - cost
        if reached(bar):
            return s * (tp - entry) / risk - cost
    if fill + HOLD >= len(keys):
        return "still open"
    return s * (ref[keys[fill + HOLD]][3] - entry) / risk - cost


rows = []
for set_name in a.sets.split(","):
    assets = bot.SETS[set_name.strip()]
    set_name = set_name.strip()
    names = [x["name"] for x in assets]
    data = [load(x, TF, (a.days + 3) * 288) for x in assets]
    htf = load(assets[0], 60, (a.days + 20) * 24)
    if htf is None or any(d is None for d in data):
        say(f"{set_name} skipped")
        continue
    allk = [sorted(d) for d in data]
    keys, ref = allk[0], data[0]
    hkeys = sorted(htf)
    first = bisect.bisect_left(keys, max(keys[-1] - a.days * 86400_000, max(k[0] for k in allk) + 2 * 86400_000))
    say(f"{set_name}: replaying {len(keys) - first} candles from {datetime.fromtimestamp(keys[first] / 1000, tz=bot.NY):%Y-%m-%d}")
    bot.RECORDS.clear()
    bot.BIAS.clear()
    seen, models, t0 = set(), set(), time.time()
    for i in range(first, len(keys)):
        now = keys[i] + STEP
        window = []
        for d, ks in zip(data, allk):
            lo, hi = bisect.bisect_left(ks, now - 2 * 86400_000), bisect.bisect_left(ks, now)
            window.append({k: d[k] for k in ks[lo:hi]})
        if any(len(w) < 30 for w in window):
            continue
        h = bisect.bisect_left(hkeys, now)
        bot.HTF_DATA[(set_name, TF)] = {k: htf[k] for k in hkeys[max(0, h - 220):h]}
        for e in bot.detect_set(set_name, names, window, now, 15, TF, ["Session"]):
            if e["key"] in seen or e["parent"]:
                continue
            if "|tc|" in e["key"]:
                r = bot.RECORDS.get(e["key"].replace("|tc|", "|"))
                if not r or (now - int(r["confirm_ms"])) / STEP > bot.MAX_ALERT_DELAY_CANDLES or not r["mm_target"]:
                    continue
                seen.add(e["key"])
                rows.append({"set": set_name, "kind": "TCISD", "i": i, "time": now, "bull": r["side"] == "bull",
                             "entry": None, "stop": float(r["stop"]), "target": float(r["mm_target"])})
            elif "|mm|" in e["key"]:
                seen.add(e["key"])
                model = tuple(e["key"].split("|")[3:5])            # side + reversal candle
                plan = PLAN.search(e["text"])
                if not plan or model in models:
                    continue
                models.add(model)
                entry, stop, target = map(float, plan.groups())
                rows.append({"set": set_name, "kind": "MMXM", "i": i, "time": now, "bull": model[0] == "True",
                             "entry": entry, "stop": stop, "target": target})
        if (i - first) % 2000 == 1999:
            say(f"   {i - first + 1}/{len(keys) - first} candles, {(time.time() - t0) / 60:.1f} min")
    for r in rows:
        if r["set"] == set_name:
            r["result"] = simulate(r, keys, ref)

say(f"\n{'set':7}{'alert':7}{'alerts':>7}{'trades':>7}{'win%':>7}{'avg R':>8}{'total R':>9}{'max DD':>8}")
groups = [(s.strip(), k) for s in a.sets.split(",") for k in ("TCISD", "MMXM")] + [("ALL", "TCISD"), ("ALL", "MMXM")]
for s, kind in groups:
    g = sorted((r for r in rows if r["kind"] == kind and s in ("ALL", r["set"])), key=lambda r: r["time"])
    res = [r["result"] for r in g if not isinstance(r["result"], str)]
    eq = peak = dd = 0.0
    for x in res:
        eq += x
        peak = max(peak, eq)
        dd = max(dd, peak - eq)
    n = len(res)
    win = 100 * sum(x > 0 for x in res) / n if n else 0
    say(f"{s:7}{kind:7}{len(g):>7}{n:>7}{win:>7.1f}{eq / n if n else 0:>8.2f}{eq:>9.1f}{dd:>8.1f}")

with open("backtest_5m_trades.csv", "w", newline="") as f:
    w = csv.writer(f)
    w.writerow(["set", "alert", "time_ny", "side", "entry_limit", "stop", "target", "result_R_or_reason"])
    for r in rows:
        w.writerow([r["set"], r["kind"], datetime.fromtimestamp(r["time"] / 1000, tz=bot.NY).strftime("%Y-%m-%d %H:%M"),
                    "long" if r["bull"] else "short", r["entry"] or "market", r["stop"], r["target"],
                    r["result"] if isinstance(r["result"], str) else round(r["result"], 3)])
say("\nSaved backtest_5m_trades.csv")
