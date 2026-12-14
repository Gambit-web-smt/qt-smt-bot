#!/usr/bin/env python3
"""
QT SMT · Telegram bot  (free GitHub Actions edition)

Every run it:
  1. downloads recent candles for 3 sets x 3 correlated assets
  2. re-checks the running quarter of each cycle on every closed candle
  3. reports live SMT (bearish above / bullish below the True Open)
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
CYCLES = ["Year", "Quad", "Quarter", "Month", "Week", "Day", "Session"]   # any of: Quad, Year, Quarter, Month, Week, Day, Session, Micro
MIN_BARS_PER_QUARTER = 3     # skip a cycle if one quarter has fewer candles than this
MONTH_WEEKS_ON_4H = True     # on 4H, the Week cycle uses month weeks 1-4 as Q1-Q4
QUAD_ANCHOR = 2024           # year that is Q1 of the 4-year cycle
LOOKBACK_MIN = 180           # only report SMT that formed within the last N minutes
# Slow cycles are checked on bigger candles so they need little history (cycles not listed use TIMEFRAME_MIN)
CYCLE_TF = {"Quad": 43200, "Year": 10080, "Quarter": 1440, "Month": 240, "Week": 60, "Day": 15, "Session": 5}
# ^ candle size (minutes) each cycle is judged on, also where TCISD must close:
#   Session 5m, Day 15m, Week 1H, Month 4H, Quarter 1D, Year 1W, Quad 1M
# Slow cycles end rarely, so they get a longer "recent" window than LOOKBACK_MIN (minutes)
CYCLE_LOOKBACK_MIN = {"Quad": 1440, "Year": 1440, "Quarter": 360, "Month": 180}
YAHOO_DELAY_MIN = 15         # wait this long after a candle closes before trusting delayed Yahoo data
ERROR_NOTICE_HOURS = 6       # how often a "data problem" notice may be sent per asset

SEND_TCISD = True            # the only alert: TCISD confirmed after a valid SMT
SEND_REMOVED = False         # tell me when a sent SMT / TCISD disappears from the chart
TCISD_LEVEL = "sequence"     # "sequence" = open of the first candle of the run, "candle" = open of the last one
TCISD_BARS = 10              # candles after the swing in which a close must confirm
INVALIDATE_BY_CLOSE = True   # False = a wick beyond the SMT extreme invalidates it
MAX_ACTIVE_SMT = 6           # per cycle, same as the indicator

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
    # "fast" = near real-time perpetuals, used for Session (indices) or Session + Day (metals)
    # "src"  = long history, used by the higher cycles, and as backup if "fast" fails
    "Set 2": [
        {"name": "NDX", "fast": [("hyperliquid", "xyz:XYZ100")], "src": [("yahoo", "NQ=F"), ("yahoo", "^NDX")]},
        {"name": "SPX", "fast": [("hyperliquid", "xyz:SP500")], "src": [("yahoo", "ES=F"), ("yahoo", "^GSPC")]},
        {"name": "DJI", "fast": [("mexc", "US30_USDT")], "src": [("yahoo", "YM=F"), ("yahoo", "^DJI")]},
    ],
    "Set 3": [
        {"name": "XAUUSD", "fast_tf": 15, "fast": [("hyperliquid", "xyz:GOLD")], "src": [("yahoo", "GC=F"), ("twelve", "XAU/USD")]},
        {"name": "XAGUSD", "fast_tf": 15, "fast": [("hyperliquid", "xyz:SILVER")], "src": [("yahoo", "SI=F"), ("twelve", "XAG/USD")]},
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
    return {1440: "1D", 10080: "1W", 43200: "1M"}.get(tf) or (f"{tf // 60}h" if tf >= 60 else f"{tf}m")


def cycle_tf(cyc):
    return CYCLE_TF.get(cyc, TIMEFRAME_MIN)


# 4H / 1W / 1M candles are built from smaller ones: (base candle, kind, base candles per bar)
AGG = {240: (60, "4h", 4), 10080: (1440, "week", 7), 43200: (1440, "month", 31)}
CRYPTO_SRC = ("coinbase", "okx", "bybit")     # these days / 4H slots follow UTC (like the Bybit chart), the rest follow 18:00 NY


def nominal(y, m, d):
    """start of the trading day that carries calendar date y-m-d (18:00 NY the evening before)"""
    return int(datetime(y, m, d, tzinfo=NY).timestamp() * 1000) - 21_600_000


def bar_end(ts, tf):
    """exact end of a candle (weeks and months are not a fixed length)"""
    if tf == 43200:
        sh = datetime.fromtimestamp(ts / 1000 + 21600, tz=NY)
        y, m = (sh.year + 1, 1) if sh.month == 12 else (sh.year, sh.month + 1)
        return nominal(y, m, 1)
    if tf == 10080:
        d = datetime.fromtimestamp(ts / 1000 + 21600, tz=NY).date() + timedelta(days=7)
        return nominal(d.year, d.month, d.day)
    return ts + tf * 60_000


def aggregate(data, kind, utc):
    groups = {}
    for ts in sorted(data):
        if utc:
            t = datetime.fromtimestamp(ts / 1000, tz=timezone.utc)
            day, slot = t.date(), t.hour // 4
        else:
            t = datetime.fromtimestamp(ts / 1000, tz=NY)
            day = datetime.fromtimestamp(ts / 1000 + 21600, tz=NY).date()
            slot = ((t.hour * 60 + t.minute + 360) % 1440) // 240
        key = (day, slot) if kind == "4h" else day.isocalendar()[:2] if kind == "week" else (day.year, day.month)
        groups.setdefault(key, []).append(ts)
    out = {}
    for key, tss in groups.items():
        rows = [data[t] for t in tss]
        if kind == "week":
            mon = datetime.fromisocalendar(key[0], key[1], 1)
            start = nominal(mon.year, mon.month, mon.day)
        elif kind == "month":
            start = nominal(key[0], key[1], 1)
        else:
            start = tss[0]
        out[start] = (rows[0][0], max(r[1] for r in rows), min(r[2] for r in rows), rows[-1][3])
    return out


def base_need(tf, cycles):
    """(candle size to download, how many of them) for the cycles judged on candle size tf"""
    days = max(HIST_DAYS[c] for c in cycles) + 1
    n_bars = min(int(days * 1440 / tf) + 2, 20000)
    if tf in AGG:
        return AGG[tf][0], n_bars * AGG[tf][2]
    return tf, n_bars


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
        key = int(ts) * 1000
        if tf == 1440:  # stamp daily candles at the 18:00 NY day start, so they close at 18:00, not midnight
            day = datetime.fromtimestamp(int(ts) + 21600, tz=NY).date()
            key = nominal(day.year, day.month, day.day)
        out[key] = (float(o), float(h), float(l), float(c))
    return out


def market_open(ts_ms):
    """perpetuals trade 24/7: drop the hours the real market is closed, so quarters match the chart"""
    t = datetime.fromtimestamp(ts_ms / 1000, tz=NY)
    wd, h = t.weekday(), t.hour                      # Monday = 0
    return not (h == 17 or wd == 5 or (wd == 4 and h >= 17) or (wd == 6 and h < 18))


def f_hyperliquid(sym, tf, n):
    iv = {1: "1m", 5: "5m", 15: "15m"}[tf]
    now = int(time.time() * 1000)
    rows = http_json("https://api.hyperliquid.xyz/info", {"Content-Type": "application/json"},
                     {"type": "candleSnapshot", "req": {"coin": sym, "interval": iv,
                      "startTime": now - min(n, 5000) * tf * 60_000, "endTime": now}})
    return {int(r["t"]): (float(r["o"]), float(r["h"]), float(r["l"]), float(r["c"]))
            for r in rows if market_open(int(r["t"]))}


def f_mexc(sym, tf, n):
    iv = {1: "Min1", 5: "Min5", 15: "Min15"}[tf]
    end = int(time.time())
    first = end - n * tf * 60
    out = {}
    while end > first:
        start = max(first, end - 1900 * tf * 60)
        d = http_json(f"https://contract.mexc.com/api/v1/contract/kline/{sym}?interval={iv}&start={start}&end={end}")
        if not d.get("success"):
            raise RuntimeError(f"mexc: {d.get('message', d.get('code'))}")
        k = d["data"]
        if not k.get("time"):
            break
        for t, o, h, l, c in zip(k["time"], k["open"], k["high"], k["low"], k["close"]):
            if market_open(int(t) * 1000):
                out[int(t) * 1000] = (float(o), float(h), float(l), float(c))
        end = start - 1
        time.sleep(0.15)
    return out


PROVIDERS = {"hyperliquid": f_hyperliquid, "mexc": f_mexc, "bybit": f_bybit, "okx": f_okx, "coinbase": f_coinbase, "twelve": f_twelve, "yahoo": f_yahoo}


def fetch_asset(asset, n_bars, tf):
    """try each source in order; returns (candles, source_name) or (None, last_error)"""
    err = "no source"
    fast = asset.get("fast", []) if tf <= asset.get("fast_tf", 5) else []      # indices: Session only; metals: Session + Day
    for prov, sym in fast + asset["src"]:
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
    return 1 <= n < len(cur)          # at least one swept, at least one held


def split_names(cur, prev, is_high, names):
    sw = [nm for nm, a, b in zip(names, cur, prev) if ((a > b) if is_high else (a < b))]
    hd = [nm for nm, a, b in zip(names, cur, prev) if not ((a > b) if is_high else (a < b))]
    return "Swept: " + ", ".join(sw) + "\nHeld: " + ", ".join(hd)


def type_ok(t):
    return {"sSMT": SEND_SSMT, "Hidden": SEND_HIDDEN, "Closure": SEND_CLOSURE}[t]


def tcisd_level(bars, sw, bull):
    """open of the opposing-candle run that delivered price into the swing (None if there is none)"""
    def opp(i):
        o, _, _, c = bars[i]
        return c < o if bull else c > o
    e = next((i for i in range(sw, max(-1, sw - 5), -1) if opp(i)), None)
    if e is None:
        return None
    s = e
    while s > 0 and opp(s - 1):
        s -= 1
    return bars[s if TCISD_LEVEL == "sequence" else e][0]


def detect_set(set_name, names, data, now_ms, lookback, tf, cycles):
    """
    Live version, same rules as the indicator: re-checked on every CLOSED candle.
    The first asset of the set plays the role of the chart symbol (True Open, swing, invalidation, TCISD).
    """
    grid = sorted(set().union(*[d.keys() for d in data]))
    # never judge a candle that one of the three feeds has not delivered yet (avoids false SMT)
    last_ts = min(max(d) for d in data)
    events = []
    for cyc in cycles:
        sec = CYCLE_SEC[cyc] if not (cyc == "Week" and REMAP_4H) else 604800
        if sec / (tf * 60) < MIN_BARS_PER_QUARTER:
            continue
        min_event_ms = now_ms - max(lookback, CYCLE_LOOKBACK_MIN.get(cyc, 0)) * 60_000
        label = "Month" if (cyc == "Week" and REMAP_4H) else cyc
        head = f"{set_name} ({'/'.join(names)}) · {tf_name(tf)} data"

        def emit(ts, key, text, parent=None):
            if bar_end(ts, tf) >= min_event_ms:
                when = datetime.fromtimestamp(bar_end(ts, tf) / 1000, tz=NY).strftime("%m-%d %H:%M")
                events.append({"ts": ts, "key": key, "parent": parent,
                               "text": f"{text}\n{head}\nCandle closed {when} NY"})

        def cancel(ts, key, what, why):
            emit(ts, key + "|cancel", f"❌ Removed: {what}\n{why}", parent=key)

        def drop(ts, e, why, whole_smt=True):
            if e["tc_key"]:
                cancel(ts, e["tc_key"], f"{e['name']} TCISD", why)
            if whole_smt and e["sent"]:
                cancel(ts, e["key"], e["name"] + " SMT", why)
            if e in entries:
                entries.remove(e)

        def check_tcisd(ts, e, i):
            """confirm on a close through the level, within TCISD_BARS of the swing"""
            if e["level"] is None:
                return
            c = bars[i][3]
            if i - e["sw"] > TCISD_BARS:
                e["level"] = None
            elif (c > e["level"]) if e["bull"] else (c < e["level"]):
                if SEND_TCISD and e["sent"]:
                    e["tc_key"] = f"{e['key']}|tc|{e['sw_ts']}"
                    icon = "🟩" if e["bull"] else "🟥"
                    emit(ts, e["tc_key"], f"{icon} {e['name']} SMT + TCISD confirmed (live)\n{e['info']}\n{names[0]} closed through {e['level']:g}")
                e["level"] = None

        cur = [[None] * len(data) for _ in range(4)]     # [high, low, bodyHigh, bodyLow] per asset
        prv = [[None] * len(data) for _ in range(4)]
        bars, entries = [], []                   # reference-asset candles, live + past SMTs
        live = {"bear": None, "bull": None}
        count = {"bear": 0, "bull": 0}
        last_q, q_start, true_open, need_to = None, None, None, False
        chi = clo = None                         # (price, bar index, ts) of the quarter's extremes

        for ts in grid:
            if ts > last_ts or bar_end(ts, tf) > now_ms:
                break
            q = quarter_index(ts, cyc)
            if q != last_q:
                if last_q is not None:
                    prv, cur = cur, [[None] * len(data) for _ in range(4)]
                    live = {"bear": None, "bull": None}
                    count = {"bear": 0, "bull": 0}
                    chi = clo = None
                    if q == 0:
                        true_open, need_to = None, False
                    elif q == 1:
                        need_to = True
                last_q, q_start = q, ts

            ref = data[0].get(ts)
            i = None
            if ref:
                bars.append(ref)
                i = len(bars) - 1
                o, h, l, c = ref
                if need_to:
                    true_open, need_to = o, False
                # 1) invalidation, 2) pending TCISD
                for e in list(entries):
                    if e["bull"]:
                        broken = (c if INVALIDATE_BY_CLOSE else l) < e["lv"]
                    else:
                        broken = (c if INVALIDATE_BY_CLOSE else h) > e["lv"]
                    if broken and e is not live["bull" if e["bull"] else "bear"]:   # the live one just moves
                        drop(ts, e, f"{names[0]} broke the SMT extreme {e['lv']:g}")
                    else:
                        check_tcisd(ts, e, i)
                if chi is None or h > chi[0]:
                    chi = (h, i, ts)
                if clo is None or l < clo[0]:
                    clo = (l, i, ts)

            for a, d in enumerate(data):
                k = d.get(ts)
                if k is None:
                    continue
                o, h, l, c = k
                upd(cur[0], a, h, True)
                upd(cur[1], a, l, False)
                upd(cur[2], a, max(o, c), True)
                upd(cur[3], a, min(o, c), False)

            # 3) live SMT: bearish only ABOVE the True Open, bullish only BELOW it
            for side, bull, ext in (("bear", False, chi), ("bull", True, clo)):
                if i is None or ext is None:
                    continue
                wick, body = (1, 3) if bull else (0, 2)
                hw = divergence(cur[wick], prv[wick], not bull)
                hb = divergence(cur[body], prv[body], not bull)
                ok = ((hw or hb) and true_open is not None
                      and (ext[0] < true_open if bull else ext[0] > true_open)
                      and (SEND_BULLISH if bull else SEND_BEARISH))
                e = live[side]
                if not ok:
                    if e:
                        drop(ts, e, "Divergence is no longer valid")
                        live[side] = None
                    continue
                typ = "Closure" if (hw and hb) else "sSMT" if hw else "Hidden"
                moved = e is None or e["lv"] != ext[0]
                if e is None:
                    count[side] += 1
                    e = {"bull": bull, "sent": False, "tc_key": None,
                         "key": f"{set_name}|{cyc}|{side}|{q_start}|{count[side]}"}
                elif moved:
                    drop(ts, e, "SMT moved to a new extreme", whole_smt=False)
                if moved:
                    e.update(lv=ext[0], sw=ext[1], sw_ts=ext[2], tc_key=None,
                             level=tcisd_level(bars, ext[1], bull))
                    entries.append(e)
                    del entries[:-MAX_ACTIVE_SMT]
                    live[side] = e
                if not e["sent"] and type_ok(typ):
                    e["sent"] = True
                    e["name"] = f"{'Bullish' if bull else 'Bearish'} {label} Q{q + 1}"
                    which = wick if hw else body
                    e["info"] = (f"{typ}\n{split_names(cur[which], prv[which], not bull, names)}\n"
                                 f"{names[0]} {'below' if bull else 'above'} True Open {true_open:g}")
                    emit(ts, e["key"],
                         f"{'🟢 Bullish' if bull else '🔴 Bearish'} {typ} · {label} Q{q + 1} {'low' if bull else 'high'} (live)\n"
                         f"{split_names(cur[which], prv[which], not bull, names)}\n"
                         f"{names[0]} {'below' if bull else 'above'} True Open {true_open:g}")
                # the swing candle itself never confirms; later candles do
                if moved and i > e["sw"]:
                    for j in range(e["sw"] + 1, i + 1):
                        check_tcisd(ts, e, j)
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
    s["sent"] = {k: v for k, v in s["sent"].items() if v > now_ms - 45 * 86400_000}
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
    need = {}                                     # base candle size -> how many candles to download
    for tf, cycles in groups.items():
        base, n = base_need(tf, cycles)
        need[base] = max(need.get(base, 0), n)
    raw = {}
    for set_name in ENABLED_SETS:
        for a in SETS[set_name]:
            for base, n in need.items():
                d, src = fetch_asset(a, n, base)
                raw[(set_name, a["name"], base)] = (d, src)
                if d is None:
                    errors.append((f"{set_name}:{a['name']}:{base}", f"{a['name']} ({set_name}, {tf_name(base)}): {src}"))
                else:
                    log(f"   {tf_name(base):>3} {set_name} {a['name']:<10} {len(d):>5} candles via {src}")
    for tf, cycles in groups.items():
        base, _ = base_need(tf, cycles)
        for set_name in ENABLED_SETS:
            assets = SETS[set_name]
            data = []
            delay = 0
            for a in assets:
                d, src = raw[(set_name, a["name"], base)]
                if d is None:
                    break
                if src == "yahoo":
                    delay = YAHOO_DELAY_MIN * 60_000
                data.append(aggregate(d, AGG[tf][1], src in CRYPTO_SRC) if tf in AGG else d)
            else:
                new_events += detect_set(set_name, [a["name"] for a in assets], data, now_ms - delay, lookback, tf, cycles)
                continue
            log(f"   {set_name} ({tf_name(tf)}) skipped (missing data)")

    # unsent events only, oldest first
    fresh = sorted([e for e in new_events if e["key"] not in state["sent"]], key=lambda e: e["ts"])
    # alert only on TCISD confirmation; skip one whose SMT died on that very candle
    died = {(e["parent"], e["ts"]) for e in fresh if e["parent"]}
    fresh = [e for e in fresh if e["parent"] is None and "|tc|" in e["key"] and (e["key"], e["ts"]) not in died]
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


