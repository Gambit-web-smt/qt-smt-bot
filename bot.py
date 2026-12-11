#!/usr/bin/env python3
"""
QT SMT · Telegram bot  (free GitHub Actions edition)

Every run it:
  1. downloads recent candles for 3 sets x 3 correlated assets
  2. finds every Quarterly-Theory quarter that just ended (Week / Day / Session ...)
  3. checks for SMT (sSMT / Hidden / Closure) against the quarter before it
  4. sends NEW ones to Telegram (already-sent ones are remembered in state.json)

Only the Python standard library is used - nothing to install.

Secrets (set in GitHub -> Settings -> Secrets and variables -> Actions):
  TELEGRAM_BOT_TOKEN   required
  TELEGRAM_CHAT_ID     required
  TWELVE_DATA_KEY      optional (free twelvedata.com API key, backup source for indices / metals)

Command line:
  python bot.py              normal run
  python bot.py --test       send a "connected" message and exit
  python bot.py --dry        do not send anything, only print what would be sent
  python bot.py --lookback 720   look back 720 min instead of LOOKBACK_MIN (use with --dry to check the logic)
"""
import json
import os
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo

# ═══════════════════════════════ SETTINGS (edit here) ═══════════════════════════════
TIMEFRAME_MIN = 5            # candle size used for the analysis: 1, 5, 15, 30, 60 or 240
CYCLES = ["Quad", "Quarter", "Month", "Week", "Day", "Session"]   # any of: Quad, Year, Quarter, Month, Week, Day, Session, Micro
MIN_BARS_PER_QUARTER = 3     # skip a cycle if one quarter has fewer candles than this
MONTH_WEEKS_ON_4H = True     # on 4H, the Week cycle uses month weeks 1-4 as Q1-Q4
QUAD_ANCHOR = 2024           # year that is Q1 of the 4-year cycle
LOOKBACK_MIN = 180           # only report SMT that formed within the last N minutes
# Slow cycles are checked on bigger candles so they need little history (cycles not listed use TIMEFRAME_MIN)
CYCLE_TF = {"Quad": 1440, "Year": 1440, "Quarter": 60, "Month": 60}
# Slow cycles end rarely, so they get a longer "recent" window than LOOKBACK_MIN (minutes)
CYCLE_LOOKBACK_MIN = {"Quad": 1440, "Year": 1440, "Quarter": 360, "Month": 180}
ERROR_NOTICE_HOURS = 6       # how often a "data problem" notice may be sent per asset

ENABLED_SETS = ["Set 1", "Set 2", "Set 3"]

SEND_SSMT = True             # wicks only
SEND_HIDDEN = True           # bodies only
SEND_CLOSURE = True          # wicks + bodies
SEND_BEARISH = True          # high swept by some assets, not all
SEND_BULLISH = True          # low swept by some assets, not all

# Each asset lists data sources in order; the first one that works is used.
#   coinbase = Coinbase spot (USD)         okx   = OKX swap           bybit = Bybit USDT perpetual (blocked on many US servers)
#   twelve   = Twelve Data (needs TWELVE_DATA_KEY, free = 800 calls/day, so keep it as a BACKUP only)
#   yahoo    = Yahoo Finance (NQ=F / ES=F / YM=F futures trade ~23h a day, unlike the cash indices ^NDX etc.)
SETS = {
    "Set 1": [
        {"name": "BTCUSD", "src": [("coinbase", "BTC-USD"), ("okx", "BTC-USDT-SWAP"), ("bybit", "BTCUSDT")]},
        {"name": "ETHUSD", "src": [("coinbase", "ETH-USD"), ("okx", "ETH-USDT-SWAP"), ("bybit", "ETHUSDT")]},
        {"name": "XRPUSD", "src": [("coinbase", "XRP-USD"), ("okx", "XRP-USDT-SWAP"), ("bybit", "XRPUSDT")]},
    ],
    "Set 2": [
        {"name": "NDX", "src": [("yahoo", "NQ=F"), ("twelve", "NDX"), ("yahoo", "^NDX")]},
        {"name": "SPX", "src": [("yahoo", "ES=F"), ("twelve", "SPX"), ("yahoo", "^GSPC")]},
        {"name": "DJI", "src": [("yahoo", "YM=F"), ("twelve", "DJI"), ("yahoo", "^DJI")]},
    ],
    "Set 3": [
        {"name": "XAUUSD", "src": [("yahoo", "GC=F"), ("twelve", "XAU/USD")]},
        {"name": "XAGUSD", "src": [("yahoo", "SI=F"), ("twelve", "XAG/USD")]},
        {"name": "XPTUSD", "src": [("yahoo", "PL=F"), ("twelve", "XPT/USD")]},
    ],
}
# ═══════════════════════════════════════════════════════════════════════════════════

NY = ZoneInfo("America/New_York")
STATE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "state.json")
CYCLE_SEC = {"Quad": 31536000, "Year": 7889400, "Quarter": 1971000, "Month": 604800,
             "Week": 86400, "Day": 21600, "Session": 5400, "Micro": 1350}
# how much history each cycle needs (the quarter that ended + the one before it + margin)
HIST_DAYS = {"Quad": 800, "Year": 200, "Quarter": 60, "Month": 30, "Week": 9, "Day": 2, "Session": 1, "Micro": 1}
REMAP_4H = MONTH_WEEKS_ON_4H and TIMEFRAME_MIN == 240


def tf_name(tf):
    return "1D" if tf == 1440 else f"{tf // 60}h" if tf >= 60 else f"{tf}m"


def cycle_tf(cyc):
    return CYCLE_TF.get(cyc, TIMEFRAME_MIN)


def log(*a):
    print(*a, flush=True)


# ───────────────────────────── HTTP ─────────────────────────────
def http_json(url, headers=None, data=None, timeout=25):
    h = {"User-Agent": "Mozilla/5.0 (qt-smt-bot)"}
    if headers:
        h.update(headers)
    body = None
    if data is not None:
        body = json.dumps(data).encode()
        h["Content-Type"] = "application/json"
    req = urllib.request.Request(url, data=body, headers=h)
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode())


# ───────────────────────────── DATA PROVIDERS ─────────────────────────────
# each returns {bar_start_ms: (open, high, low, close)} including the still-forming bar

def f_bybit(sym, tf, n):
    out, end = {}, None
    while len(out) < n:
        url = f"https://api.bybit.com/v5/market/kline?category=linear&symbol={sym}&interval={'D' if tf == 1440 else tf}&limit=1000"
        if end:
            url += f"&end={end}"
        d = http_json(url)
        if d.get("retCode") != 0:
            raise RuntimeError(f"bybit: {d.get('retMsg')}")
        rows = d["result"]["list"]
        if not rows:
            break
        for r in rows:
            out[int(r[0])] = (float(r[1]), float(r[2]), float(r[3]), float(r[4]))
        end = int(rows[-1][0]) - 1
        if len(rows) < 1000:
            break
        time.sleep(0.15)
    return out


def f_okx(inst, tf, n):
    bar = {1: "1m", 5: "5m", 15: "15m", 30: "30m", 60: "1H", 240: "4H", 1440: "1D"}[tf]
    out, after = {}, None
    for ep, lim in (("candles", 300), ("history-candles", 100)):
        while len(out) < n:
            url = f"https://www.okx.com/api/v5/market/{ep}?instId={inst}&bar={bar}&limit={lim}"
            if after:
                url += f"&after={after}"
            d = http_json(url)
            if d.get("code") != "0":
                raise RuntimeError(f"okx: {d.get('msg')}")
            rows = d["data"]
            if not rows:
                break
            for r in rows:
                out[int(r[0])] = (float(r[1]), float(r[2]), float(r[3]), float(r[4]))
            after = rows[-1][0]
            if len(rows) < lim:
                break
            time.sleep(0.15)
    return out


def f_coinbase(prod, tf, n):
    gran = {1: 60, 5: 300, 15: 900, 60: 3600, 1440: 86400}.get(tf)
    if not gran:
        raise RuntimeError("coinbase: unsupported timeframe")
    out = {}
    end = datetime.now(timezone.utc)
    while len(out) < n:
        start = end - timedelta(seconds=gran * 300)
        url = (f"https://api.exchange.coinbase.com/products/{prod}/candles?granularity={gran}"
               f"&start={start.strftime('%Y-%m-%dT%H:%M:%SZ')}&end={end.strftime('%Y-%m-%dT%H:%M:%SZ')}")
        rows = http_json(url)
        if isinstance(rows, dict):
            raise RuntimeError(f"coinbase: {rows.get('message')}")
        if not rows:
            break
        for r in rows:  # [time, low, high, open, close, volume]
            out[int(r[0]) * 1000] = (float(r[3]), float(r[2]), float(r[1]), float(r[4]))
        end = start
        time.sleep(0.2)
    return out


def f_twelve(sym, tf, n):
    key = os.environ.get("TWELVE_DATA_KEY", "").strip()
    if not key:
        raise RuntimeError("twelve: no TWELVE_DATA_KEY secret")
    iv = {1: "1min", 5: "5min", 15: "15min", 30: "30min", 60: "1h", 240: "4h", 1440: "1day"}[tf]
    url = (f"https://api.twelvedata.com/time_series?symbol={urllib.parse.quote(sym)}&interval={iv}"
           f"&outputsize={min(n, 5000)}&timezone=UTC")
    d = http_json(url, {"Authorization": "apikey " + key})
    if d.get("status") == "error" or "values" not in d:
        raise RuntimeError(f"twelve: {d.get('message', d)}")
    out = {}
    for v in d["values"]:
        fmt = "%Y-%m-%d %H:%M:%S" if len(v["datetime"]) > 10 else "%Y-%m-%d"
        ts = int(datetime.strptime(v["datetime"][:19], fmt).replace(tzinfo=timezone.utc).timestamp() * 1000)
        out[ts] = (float(v["open"]), float(v["high"]), float(v["low"]), float(v["close"]))
    return out


def f_yahoo(sym, tf, n):
    iv = {1: "1m", 5: "5m", 15: "15m", 30: "30m", 60: "60m", 1440: "1d"}.get(tf)
    if not iv:
        raise RuntimeError("yahoo: unsupported timeframe")
    q_sym = urllib.parse.quote(sym)
    if tf == 1440:
        now = int(time.time())
        url = (f"https://query1.finance.yahoo.com/v8/finance/chart/{q_sym}?interval=1d"
               f"&period1={now - (n + 5) * 86400}&period2={now + 86400}")
    else:
        cap = 7 if tf == 1 else 59 if tf < 60 else 729
        days = min(cap, int(n * tf / 1440) + 2)
        url = f"https://query1.finance.yahoo.com/v8/finance/chart/{q_sym}?interval={iv}&range={days}d"
    d = http_json(url)
    res = d["chart"]["result"][0]
    q = res["indicators"]["quote"][0]
    out = {}
    for i, ts in enumerate(res.get("timestamp") or []):
        o, h, l, c = q["open"][i], q["high"][i], q["low"][i], q["close"][i]
        if None in (o, h, l, c):
            continue
        out[int(ts) * 1000] = (float(o), float(h), float(l), float(c))
    return out


PROVIDERS = {"bybit": f_bybit, "okx": f_okx, "coinbase": f_coinbase, "twelve": f_twelve, "yahoo": f_yahoo}


def fetch_asset(asset, n_bars, tf):
    """try each source in order; returns (candles, source_name) or (None, last_error)"""
    err = "no source"
    for prov, sym in asset["src"]:
        try:
            data = PROVIDERS[prov](sym, tf, n_bars)
            if len(data) >= 20:
                return data, prov
            err = f"{prov}: only {len(data)} candles"
        except Exception as e:  # noqa: BLE001
            err = f"{prov}: {type(e).__name__} {e}"
        log(f"   ! {asset['name']} via {prov} failed -> {err}")
    return None, err


# ───────────────────────────── QUARTER INDEX ─────────────────────────────
_qcache = {}


def quarter_index(ts_ms, cyc):
    """Q index 0..3 of the cycle at this candle (same rules as the Pine indicator)."""
    key = (ts_ms, cyc)
    if key in _qcache:
        return _qcache[key]
    sh = datetime.fromtimestamp(ts_ms / 1000 + 21600, tz=NY)   # trading day (18:00 NY) starts at 00:00
    t = datetime.fromtimestamp(ts_ms / 1000, tz=NY)
    tdm = (t.hour * 60 + t.minute + 360) % 1440                # minutes since 18:00 NY
    if cyc == "Quad":
        q = (sh.year - QUAD_ANCHOR) % 4
    elif cyc == "Year":
        q = (sh.month - 1) // 3
    elif cyc == "Quarter":
        mq = 3 * ((sh.month - 1) // 3) + 1
        qs = datetime(sh.year, mq, 1, tzinfo=NY).timestamp() * 1000
        qe = (datetime(sh.year + 1, 1, 1, tzinfo=NY) if mq == 10 else datetime(sh.year, mq + 3, 1, tzinfo=NY)).timestamp() * 1000
        q = min(3, max(0, int((ts_ms + 21600000 - qs) / (qe - qs) * 4)))
    elif cyc == "Month" or (cyc == "Week" and REMAP_4H):
        d = sh.day
        q = 0 if d <= 7 else 1 if d <= 14 else 2 if d <= 21 else 3
    elif cyc == "Week":
        wd = (sh.weekday() + 2) % 7 or 7           # Pine style: Sunday=1, Monday=2 ...
        q = 0 if wd == 2 else 1 if wd == 3 else 2 if wd == 4 else 3
    elif cyc == "Day":
        q = min(3, tdm // 360)
    elif cyc == "Session":
        q = min(3, (tdm % 360) // 90)
    else:  # Micro
        q = min(3, int((tdm % 90) // 22.5))
    _qcache[key] = q
    return q


# ───────────────────────────── SMT ENGINE ─────────────────────────────
def upd(arr, i, v, is_high):
    if v is None:
        return
    cur = arr[i]
    arr[i] = v if cur is None else (max(cur, v) if is_high else min(cur, v))


def divergence(cur, prev, is_high):
    """SMT = at least one asset swept the previous extreme and at least one did not."""
    n = 0
    for a, b in zip(cur, prev):
        if a is None or b is None:
            return False
        if (a > b) if is_high else (a < b):
            n += 1
    return 1 <= n <= 2


def split_names(cur, prev, is_high, names):
    sw = [nm for nm, a, b in zip(names, cur, prev) if ((a > b) if is_high else (a < b))]
    hd = [nm for nm, a, b in zip(names, cur, prev) if not ((a > b) if is_high else (a < b))]
    return "Swept: " + ", ".join(sw) + "\nHeld: " + ", ".join(hd)


def type_ok(t):
    return {"sSMT": SEND_SSMT, "Hidden": SEND_HIDDEN, "Closure": SEND_CLOSURE}[t]


def detect_set(set_name, names, data, now_ms, lookback, tf, cycles):
    """returns a list of event dicts for one correlation set"""
    grid = sorted(set().union(*[d.keys() for d in data]))
    events = []
    tf_ms = tf * 60_000
    for cyc in cycles:
        sec = CYCLE_SEC[cyc] if not (cyc == "Week" and REMAP_4H) else 604800
        if sec / (tf * 60) < MIN_BARS_PER_QUARTER:
            continue
        min_event_ms = now_ms - max(lookback, CYCLE_LOOKBACK_MIN.get(cyc, 0)) * 60_000
        label = "Month" if (cyc == "Week" and REMAP_4H) else cyc
        # arrays: [high, low, bodyHigh, bodyLow] x 3 assets
        cur = [[None] * 3 for _ in range(4)]
        prv = [[None] * 3 for _ in range(4)]
        last_q = None
        for ts in grid:
            q = quarter_index(ts, cyc)
            if last_q is None:
                last_q = q
            elif q != last_q:
                if ts >= min_event_ms:
                    qn = f"Q{last_q + 1}"
                    hW, hB = divergence(cur[0], prv[0], True), divergence(cur[2], prv[2], True)
                    lW, lB = divergence(cur[1], prv[1], False), divergence(cur[3], prv[3], False)
                    if (hW or hB) and SEND_BEARISH:
                        typ = "Closure" if (hW and hB) else "sSMT" if hW else "Hidden"
                        if type_ok(typ):
                            det = split_names(cur[0], prv[0], True, names) if hW else split_names(cur[2], prv[2], True, names)
                            events.append({"ts": ts, "key": f"{set_name}|{cyc}|bear|{typ}|{ts}",
                                           "text": f"🔴 Bearish {typ} · {label} {qn} high\n{set_name} ({'/'.join(names)}) · {tf_name(tf)} data\n{det}"})
                    if (lW or lB) and SEND_BULLISH:
                        typ = "Closure" if (lW and lB) else "sSMT" if lW else "Hidden"
                        if type_ok(typ):
                            det = split_names(cur[1], prv[1], False, names) if lW else split_names(cur[3], prv[3], False, names)
                            events.append({"ts": ts, "key": f"{set_name}|{cyc}|bull|{typ}|{ts}",
                                           "text": f"🟢 Bullish {typ} · {label} {qn} low\n{set_name} ({'/'.join(names)}) · {tf_name(tf)} data\n{det}"})
                prv = cur
                cur = [[None] * 3 for _ in range(4)]
                last_q = q
            if ts + tf_ms <= now_ms:          # forming candle only marks the boundary, never feeds the extremes
                for i, d in enumerate(data):
                    c = d.get(ts)
                    if c is None:
                        continue
                    o, h, l, cl = c
                    upd(cur[0], i, h, True)
                    upd(cur[1], i, l, False)
                    upd(cur[2], i, max(o, cl), True)
                    upd(cur[3], i, min(o, cl), False)
    return events


# ───────────────────────────── STATE / TELEGRAM ─────────────────────────────
def load_state():
    try:
        with open(STATE_FILE) as f:
            s = json.load(f)
    except Exception:  # noqa: BLE001
        s = {}
    s.setdefault("sent", {})
    s.setdefault("errors", {})
    return s


def save_state(s, now_ms):
    s["sent"] = {k: v for k, v in s["sent"].items() if v > now_ms - 3 * 86400_000}
    with open(STATE_FILE, "w") as f:
        json.dump(s, f, indent=1, sort_keys=True)


def send_telegram(text, dry):
    if dry:
        log("--- DRY RUN, would send ---\n" + text + "\n---------------------------")
        return True
    token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    chat = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
    if not token or not chat:
        log("ERROR: TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID secrets are missing")
        return False
    for attempt in range(2):
        try:
            d = http_json(f"https://api.telegram.org/bot{token}/sendMessage", data={"chat_id": chat, "text": text})
            if d.get("ok"):
                return True
            log("Telegram refused:", d)
        except urllib.error.HTTPError as e:
            log("Telegram HTTP error:", e.code, e.read().decode(errors="ignore")[:300])
        except Exception as e:  # noqa: BLE001
            log("Telegram error:", e)
        time.sleep(2)
    return False


# ───────────────────────────── MAIN ─────────────────────────────
def main():
    args = sys.argv[1:]
    dry = "--dry" in args
    lookback = LOOKBACK_MIN
    if "--lookback" in args:
        lookback = int(args[args.index("--lookback") + 1])

    if "--test" in args:
        ok = send_telegram(f"✅ QT SMT Bot connected\nTF {TIMEFRAME_MIN}m · cycles: {', '.join(CYCLES)}\nSets: {', '.join(ENABLED_SETS)}", dry)
        sys.exit(0 if ok else 1)

    now_ms = int(time.time() * 1000)
    state = load_state()
    groups = {}                                   # candle size -> cycles that use it
    for c in CYCLES:
        tf = cycle_tf(c)
        if CYCLE_SEC[c] / (tf * 60) >= MIN_BARS_PER_QUARTER:
            groups.setdefault(tf, []).append(c)
    if not groups:
        log("No cycle fits this timeframe - change TIMEFRAME_MIN or CYCLES")
        return
    log(f"run {datetime.now(NY):%Y-%m-%d %H:%M} NY | " + " | ".join(f"{tf_name(t)}: {cs}" for t, cs in groups.items()))

    new_events = []
    errors = []
    for tf, cycles in groups.items():
        days = max(HIST_DAYS[c] for c in cycles) + 1
        n_bars = min(int(days * 1440 / tf), 20000)
        for set_name in ENABLED_SETS:
            assets = SETS[set_name]
            data, ok = [], True
            for a in assets:
                d, src = fetch_asset(a, n_bars, tf)
                if d is None:
                    ok = False
                    errors.append((f"{set_name}:{a['name']}:{tf}", f"{a['name']} ({set_name}, {tf_name(tf)}): {src}"))
                else:
                    log(f"   {tf_name(tf):>3} {set_name} {a['name']:<10} {len(d):>5} candles via {src}")
                    data.append(d)
            if not ok:
                log(f"   {set_name} ({tf_name(tf)}) skipped (missing data)")
                continue
            new_events += detect_set(set_name, [a["name"] for a in assets], data, now_ms, lookback, tf, cycles)

    # unsent events only, oldest first
    fresh = sorted([e for e in new_events if e["key"] not in state["sent"]], key=lambda e: e["ts"])
    log(f"events in window: {len(new_events)} | new: {len(fresh)}")

    if fresh:
        stamp = datetime.fromtimestamp(now_ms / 1000, tz=NY).strftime("%Y-%m-%d %H:%M")
        # Telegram allows ~4096 characters per message: split into several messages instead of cutting events off
        chunks, cur_ev, cur_len = [], [], 0
        for e in fresh:
            if cur_ev and cur_len + len(e["text"]) + 2 > 3500:
                chunks.append(cur_ev)
                cur_ev, cur_len = [], 0
            cur_ev.append(e)
            cur_len += len(e["text"]) + 2
        if cur_ev:
            chunks.append(cur_ev)
        for part in chunks:
            text = "\n\n".join(e["text"] for e in part) + f"\n\n{stamp} NY"
            if send_telegram(text, dry):
                if not dry:
                    for e in part:
                        state["sent"][e["key"]] = now_ms
            else:
                log("send failed - these events stay unsent and will be retried next run")
                break

    # throttled data-problem notices
    for key, msg in errors:
        last = state["errors"].get(key, 0)
        if now_ms - last > ERROR_NOTICE_HOURS * 3600_000:
            if send_telegram("⚠️ QT SMT Bot data problem\n" + msg[:600], dry) and not dry:
                state["errors"][key] = now_ms

    if not dry:
        save_state(state, now_ms)


if __name__ == "__main__":
    main()
