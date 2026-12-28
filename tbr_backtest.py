"""6-9 sweep-and-reclaim backtest (research only, places no orders)."""
import argparse, copy, json, os, time, urllib.request
import numpy as np
import pandas as pd

NY = "America/New_York"

ASSETS = {"btc": ("mexc", "BTC_USDT"), "nas100": ("mexc", "NAS100_USDT"), "xau": ("okx", "XAU-USDT-SWAP")}
TF = {"1m": (60, "Min1"), "5m": (300, "Min5"), "15m": (900, "Min15")}

def get_json(url):
    for attempt in range(5):
        try:
            req = urllib.request.Request(url, headers={"User-Agent": "tbr-backtest"})
            with urllib.request.urlopen(req, timeout=30) as r:
                return json.load(r)
        except OSError:
            if attempt == 4:
                raise
            time.sleep(2 ** attempt)

def fetch(exchange, symbol, tf, days):
    """Public futures candles, timestamped at candle open."""
    step, mexc_tf = TF[tf]
    end = int(time.time()) // step * step           # skip the unfinished candle
    start, rows = end - days * 86400, []
    if exchange == "mexc":
        for s0 in range(start, end, 1000 * step):
            res = get_json(f"https://contract.mexc.com/api/v1/contract/kline/{symbol}"
                           f"?interval={mexc_tf}&start={s0}&end={min(s0 + 1000 * step, end) - 1}")
            if not res.get("success"):
                raise RuntimeError(f"MEXC error: {res}")
            d = res["data"]
            rows += zip(d["time"], d["open"], d["high"], d["low"], d["close"])
            time.sleep(0.2)
    else:
        after = end * 1000
        while after > start * 1000:
            res = get_json("https://www.okx.com/api/v5/market/history-candles"
                           f"?instId={symbol}&bar={tf}&after={after}&limit=100")
            if res.get("code") != "0":
                raise RuntimeError(f"OKX error: {res}")
            if not res["data"]:
                break
            rows += [(int(r[0]) // 1000, *map(float, r[1:5])) for r in res["data"]]
            after = int(res["data"][-1][0])
            time.sleep(0.15)
    df = pd.DataFrame(rows, columns=["timestamp", "open", "high", "low", "close"])
    df = df[(df.timestamp >= start) & (df.timestamp < end)].drop_duplicates("timestamp")
    df["timestamp"] = pd.to_datetime(df.timestamp, unit="s", utc=True)
    return df.sort_values("timestamp")

def load_csv(path, csv_tz, days):
    """Columns: timestamp (candle OPEN time), open, high, low, close."""
    df = pd.read_csv(path)
    df.columns = df.columns.str.lower().str.strip()
    ts = df["timestamp"]
    if pd.api.types.is_numeric_dtype(ts):
        ts = pd.to_datetime(ts, unit="ms" if ts.iloc[0] > 1e11 else "s", utc=True)
    else:
        first = pd.Timestamp(ts.iloc[0])
        if first.tzinfo:
            ts = pd.to_datetime(ts, utc=True)
        else:
            ts = pd.to_datetime(ts).dt.tz_localize(csv_tz, ambiguous="NaT", nonexistent="NaT")
    df["timestamp"] = ts
    df = df.dropna(subset=["timestamp"])
    return df[df.timestamp >= df.timestamp.max() - pd.Timedelta(days=days)]

def backtest(df, a):
    df = df.drop_duplicates("timestamp").sort_values("timestamp")
    df = df.set_index(df.timestamp.dt.tz_convert(NY))
    tf_min = int(df.index.to_series().diff().median().total_seconds() // 60)
    w0, w1 = [int(x[:2]) * 60 + int(x[2:]) for x in a.window.split("-")]
    trades, sizes = [], []
    for date, day in df.groupby(df.index.date):
        if date.weekday() >= 5:
            continue
        mins = day.index.hour * 60 + day.index.minute
        rng = day[(mins >= 360) & (mins < 540)]
        if len(rng) < 0.9 * 180 / tf_min:           # incomplete range: skip day
            continue
        rH, rL = rng.high.max(), rng.low.min()
        size, eq = rH - rL, (rH + rL) / 2
        ratio = size / np.mean(sizes[-20:]) if len(sizes) >= 20 else None
        sizes.append(size)
        if size <= 0 or (a.use_size and (ratio is None or not a.min_ratio <= ratio <= a.max_ratio)):
            continue
        post = day[(mins >= 540) & (mins < 1080)]
        exH, exL, prev, pos, pending = -np.inf, np.inf, None, None, None
        for t, b in post.iterrows():
            m = t.hour * 60 + t.minute
            if pending:                             # fill at next bar open
                d, sl, tp = pending
                entry = b.open + d * a.slippage
                pending = None
                if d * (entry - sl) <= 0 or d * (tp - entry) <= 0:
                    break                           # gapped past stop/target
                pos = (d, entry, sl, tp, t)
            if pos:
                d, entry, sl, tp, t_in = pos
                adverse, best = (b.low, b.high) if d == 1 else (b.high, b.low)
                px = None
                if d * (b.open - sl) <= 0:
                    px, why = b.open - d * a.slippage, "stop"
                elif d * (adverse - sl) <= 0:        # stop first if both touched
                    px, why = sl - d * a.slippage, "stop"
                elif d * (best - tp) >= 0:
                    px, why = tp, "target"
                elif m >= 950 or t == post.index[-1]:
                    px, why = b.close - d * a.slippage, "eod"
                if px is not None:
                    cost = (entry + px) * a.fee_pct / 100 * a.point_value + 2 * a.commission
                    pnl = d * (px - entry) * a.point_value - cost
                    risk = abs(entry - sl) * a.point_value
                    trades.append(dict(entry_time=t_in, exit_time=t, side="long" if d == 1 else "short",
                                       entry=entry, stop=sl, target=tp, exit=px, reason=why,
                                       pnl=pnl, R=pnl / risk))
                    break                           # one trade per day
                continue
            if m >= 950:
                break
            exH, exL = max(exH, b.high), min(exL, b.low)
            sweptL, sweptH = exL <= rL - a.min_sweep * size, exH >= rH + a.min_sweep * size
            if w0 <= m < w1 and prev is not None:
                c, buf = b.close, a.buffer
                if (a.side != "short" and sweptL and not sweptH and exL >= rL - a.max_sweep * size
                        and min(b.low, prev.low) < rL and rL < c < eq):
                    sl, tp = exL - buf, eq if a.target == "eq" else rH
                    if (tp - c) / (c - sl) >= a.min_rr:
                        pending = (1, sl, tp)
                if (a.side != "long" and sweptH and not sweptL and exH <= rH + a.max_sweep * size
                        and max(b.high, prev.high) > rH and eq < c < rH):
                    sl, tp = exH + buf, eq if a.target == "eq" else rL
                    if (c - tp) / (sl - c) >= a.min_rr:
                        pending = (-1, sl, tp)
            prev = b
    return pd.DataFrame(trades)

def stats(t):
    if t.empty:
        return dict(trades=0)
    gain, loss = t.R[t.R > 0].sum(), -t.R[t.R < 0].sum()
    eq = t.R.cumsum()
    return dict(trades=len(t), win_rate=f"{(t.R > 0).mean():.1%}", avg_R=round(float(t.R.mean()), 3),
                total_R=round(float(t.R.sum()), 2), profit_factor_R=round(float(gain / loss), 2) if loss else "n/a",
                max_drawdown_R=round(float((eq.cummax().clip(lower=0) - eq).max()), 2),
                net_pnl=round(float(t.pnl.sum()), 2))

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--asset", choices=["all", *ASSETS, "csv"], default="all")
    p.add_argument("--timeframe", choices=list(TF), default="5m")
    p.add_argument("--days", type=int, default=180)
    p.add_argument("--csv", default="tbr_data.csv")
    p.add_argument("--csv-tz", default="UTC")
    p.add_argument("--window", default="0930-1100")
    p.add_argument("--min-sweep", type=float, default=0.10)
    p.add_argument("--max-sweep", type=float, default=0.66)
    p.add_argument("--target", choices=["eq", "opposite"], default="eq")
    p.add_argument("--side", choices=["both", "long", "short"], default="both")
    p.add_argument("--min-rr", type=float, default=1.0)
    p.add_argument("--use-size", action="store_true")
    p.add_argument("--min-ratio", type=float, default=0.5)
    p.add_argument("--max-ratio", type=float, default=1.25)
    # costs; unset values get a default that depends on the source
    for name in ("buffer", "slippage", "fee-pct", "commission", "point-value"):
        p.add_argument("--" + name, type=float)
    args = p.parse_args()
    os.makedirs("tbr_results", exist_ok=True)
    names = list(ASSETS) if args.asset == "all" else [args.asset]
    report, failed = "", 0
    for name in names:
        try:
            report += run(name, copy.copy(args))
        except Exception as e:                      # one bad feed must not stop the others
            failed += 1
            report += f"## {name}\nFAILED: {e}\n\n"
    print(report)
    with open("tbr_results/summary.md", "w") as f:
        f.write(report)
    return failed

def run(name, a):

    crypto = name != "csv"           # CSV defaults assume MNQ
    df = fetch(*ASSETS[name], a.timeframe, a.days) if crypto else load_csv(a.csv, a.csv_tz, a.days)
    if df.empty:
        raise RuntimeError("No candles returned.")
    price = df.close.median()
    defaults = dict(buffer=price * 0.0002 if crypto else 1.0,
                    slippage=price * 0.0001 if crypto else 0.5,
                    fee_pct=0.05 if crypto else 0.0,
                    commission=0.0 if crypto else 1.0,
                    point_value=1.0 if crypto else 2.0)
    for k, v in defaults.items():
        if getattr(a, k) is None:
            setattr(a, k, v)

    trades = backtest(df, a)
    trades.to_csv(f"tbr_results/trades_{name}.csv", index=False)
    cut = df.timestamp.min() + (df.timestamp.max() - df.timestamp.min()) * 0.7
    old = trades[trades.entry_time < cut] if len(trades) else trades
    new = trades[trades.entry_time >= cut] if len(trades) else trades
    rows = {"All": stats(trades), "First 70%": stats(old), "Last 30%": stats(new)}
    got = (df.timestamp.max() - df.timestamp.min()).total_seconds() / 86400
    label = " ".join(ASSETS[name]) if crypto else a.csv
    warn = f"**WARNING: only {got:.0f} of {a.days} days available.**\n\n" if got < a.days - 3 else ""
    return (f"## {label} {a.timeframe if crypto else ''}\n"
            f"Data: {df.timestamp.min():%Y-%m-%d} to {df.timestamp.max():%Y-%m-%d}, {len(df)} candles\n\n" + warn
            + "".join(f"- **{k}:** {v}\n" for k, v in rows.items()) + "\n")

if __name__ == "__main__":
    raise SystemExit(main())
