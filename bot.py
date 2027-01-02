#!/usr/bin/env python3
"""
QT SMT · Telegram bot  (free GitHub Actions edition)

Every run it:
  1. downloads recent candles for 3 sets x 3 correlated assets
  2. re-checks the running quarter of each cycle on every closed candle
  3. reports live SMT (bearish above / bullish below the True Open)
  4. sends NEW ones to Telegram + Discord with a chart image (already-sent ones are remembered in state.json)

The bot itself only needs the Python standard library; the chart image needs matplotlib (pip install matplotlib).
If matplotlib is missing, alerts are sent as text only.

Secrets (set in GitHub -> Settings -> Secrets and variables -> Actions):
  TELEGRAM_BOT_TOKEN   required
  TELEGRAM_CHAT_ID     required
  DISCORD_WEBHOOK      optional (Discord channel webhook URL, alerts are also sent there)
  TWELVE_DATA_KEY      optional (free twelvedata.com API key, main source for metals)
  CAPITAL_API_KEY / CAPITAL_EMAIL / CAPITAL_PASSWORD   optional (Capital.com candles for US100 / US500 / US30 / GOLD / SILVER)
  CAPITAL_DEMO         optional, set to 1 to use the Capital.com demo server

Command line:
  python bot.py              normal run
  python bot.py --test       send a "connected" message and exit
  python bot.py --dry        do not send anything, only print what would be sent
  python bot.py --lookback 720   look back 720 min instead of LOOKBACK_MIN (use with --dry to check the logic)
"""
import bisect
import csv
import json
import os
import random
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import datetime, timedelta, timezone
from zoneinfo import ZoneInfo

# ═══════════════════════════════ SETTINGS (edit here) ═══════════════════════════════
TIMEFRAME_MIN = 5            # candle size used for the analysis: 1, 5, 15, 30, 60 or 240
CYCLES = ["Quad", "Year", "Quarter", "Month", "Week", "Day"]   # any of: Quad, Year, Quarter, Month, Week, Day, Session, Micro
MIN_BARS_PER_QUARTER = 3     # skip a cycle if one quarter has fewer candles than this
MONTH_WEEKS_ON_4H = True     # on 4H, the Week cycle uses month weeks 1-4 as Q1-Q4
QUAD_ANCHOR = 2023           # year that is Q1 of the 4-year cycle
LOOKBACK_MIN = 180           # only report SMT that formed within the last N minutes
# Candle size (minutes) used to analyse each cycle: SMT, True Open, swing and TCISD confirmation all use these candles.
# 5, 15, 60 (1H), 240 (4H), 1440 (1D), 10080 (1W), 43200 (1M). Cycles not listed use TIMEFRAME_MIN.
CYCLE_TF = {"Session": 5, "Day": 15, "Week": 60, "Month": 240, "Quarter": 1440, "Year": 10080, "Quad": 43200}
# Slow cycles end rarely, so they get a longer "recent" window than LOOKBACK_MIN (minutes)
CYCLE_LOOKBACK_MIN = {"Quad": 1440, "Year": 1440, "Quarter": 360, "Month": 180}
ERROR_NOTICE_HOURS = 6       # how often a "data problem" notice may be sent per asset

SEND_TCISD = True            # the only alert: TCISD confirmed after a valid SMT
SEND_REMOVED = False         # tell me when a sent SMT / TCISD disappears from the chart
TCISD_LEVEL = "sequence"     # "sequence" = open of the first candle of the run, "candle" = open of the last one
TCISD_BARS = 10              # max candles after the swing for the confirming close (0 = no limit)

# ── noise filters (True / False) ──
FILTER_TCISD_TRUE_OPEN = False   # TCISD level below True Open (bullish) / above it (bearish)
FILTER_DISPLACEMENT = True       # confirming body must be bigger than the average of the previous bodies
DISPLACEMENT_BARS = 10
FILTER_HTF_ALIGN = False         # needs a live SMT in the same direction on a higher cycle
HTF_PARENTS = {"Session": ("Day", "Week"), "Day": ("Week",), "Week": ("Month",), "Month": ("Quarter",),
               "Quarter": ("Year",), "Year": ("Quad",)}
FILTER_ONE_PER_QUARTER = False   # only the first confirmed signal per set + cycle + quarter
FILTER_QUARTERS = True
ALLOWED_QUARTERS = (3, 4)        # only SMT between Q2 and Q3 (formed in Q3) or between Q3 and Q4 (formed in Q4)
LOG_SIGNALS = True               # write every signal (sent AND filtered) and its result to signals.csv
TARGET_SD = -3.5                   # the result is "tp" when this SD level is hit before the SMT extreme ("sl")
MAX_ALERT_DELAY_CANDLES = 2     # no alert when the confirming candle closed more than this many candles ago (late run)
MAX_DELAY_BY_SET = {"Set 2": 4}  # Yahoo futures data can lag, so the indices get more room
TRACK_HOURS = 24                 # mae / max_sd keep being tracked this long after the signal
RECORDS = {}                     # confirmations found in this run
BIAS = {}                        # (set, cycle) -> [(candle close time, sides with a live SMT)], filled every run
INVALIDATE_BY_CLOSE = True   # False = a wick beyond the SMT extreme invalidates it
MAX_ACTIVE_SMT = 6           # per cycle, same as the indicator
SEND_CHART = True            # attach a chart image to every alert (all assets of the set)
# candle size of the chart picture, per cycle (same choices as CYCLE_TF). Default: same as the analysis candles.
CHART_TF = dict(CYCLE_TF)
# how many candles the chart shows, per cycle
CHART_BARS = {"Session": 80, "Day": 80, "Week": 80, "Month": 80, "Quarter": 80, "Year": 80, "Quad": 60, "Micro": 80}
# Auto SD / Fib column drawn at every TCISD, same formula as the indicator:
#   price = TCISD level + (SMT swing - TCISD level) * level      0 = TCISD, 1 = SMT swing, negative = beyond TCISD
SHOW_SD = True
SD_LEVELS = [0, -1, -2, -2.5, -3.5, -4]
CHART_TF_NAME = {5: "5m", 15: "15m", 60: "1H", 240: "4H", 1440: "1D", 10080: "1W", 43200: "1M"}

ENABLED_SETS = ["Set 1", "Set 2", "Set 3"]

SEND_SSMT = True             # wicks only
SEND_HIDDEN = True           # bodies only
SEND_CLOSURE = True          # wicks + bodies
SEND_BEARISH = True          # high swept by some assets, not all
SEND_BULLISH = True          # low swept by some assets, not all

# Each asset lists data sources in order; the first one that works is used.
#   coinbase = Coinbase spot (USD)         okx   = OKX swap           bybit = Bybit USDT perpetual (blocked on many US servers)
#   capital  = Capital.com REST API (needs the 3 CAPITAL_* secrets; candles 5m / 15m / 1H, 4H is built from 1H)
#   twelve   = Twelve Data (needs TWELVE_DATA_KEY, free = 8 calls/min and 800/day; 15m / 4H / 1D are cached in state.json)
#   yahoo    = Yahoo Finance (NQ=F / ES=F / YM=F futures trade ~23h a day, unlike the cash indices ^NDX etc.)
SETS = {
    "Set 1": [
        {"name": "BTCUSD", "fast": [("mexc", "BTC_USDT"), ("hyperliquid", "BTC")], "src": [("mexc", "BTC_USDT"), ("coinbase", "BTC-USD"), ("okx", "BTC-USDT-SWAP"), ("bybit", "BTCUSDT")]},
        {"name": "ETHUSD", "fast": [("mexc", "ETH_USDT"), ("hyperliquid", "ETH")], "src": [("mexc", "ETH_USDT"), ("coinbase", "ETH-USD"), ("okx", "ETH-USDT-SWAP"), ("bybit", "ETHUSDT")]},
        {"name": "XRPUSD", "fast": [("mexc", "XRP_USDT"), ("hyperliquid", "XRP")], "src": [("mexc", "XRP_USDT"), ("coinbase", "XRP-USD"), ("okx", "XRP-USDT-SWAP"), ("bybit", "XRPUSDT")]},
    ],
    # "fast" = near real-time perpetuals, used on small candles (Week / Day / Session)
    # "src"  = long history, used by Month / Quarter / Quad and as backup if "fast" fails
    "Set 2": [   # indices: MEXC perpetuals are the main source, Yahoo / Hyperliquid are backups
        {"name": "NDX", "src": [("mexc", "NAS100_USDT"), ("yahoo", "NQ=F"), ("yahoo", "^NDX"), ("hyperliquid", "xyz:XYZ100")]},
        {"name": "SPX", "src": [("mexc", "SP500_USDT"), ("mexc", "SPX500_USDT"), ("yahoo", "ES=F"), ("yahoo", "^GSPC"), ("hyperliquid", "xyz:SP500")]},
        {"name": "DJI", "src": [("mexc", "US30_USDT"), ("yahoo", "YM=F"), ("yahoo", "^DJI")]},
    ],
    "Set 3": [   # metals: OKX perpetuals are the main source, Twelve Data / Yahoo are backups
        {"name": "XAUUSD", "src": [("okx", "XAU-USDT-SWAP"), ("twelve", "XAU/USD"), ("yahoo", "GC=F")]},
        {"name": "XAGUSD", "src": [("okx", "XAG-USDT-SWAP"), ("twelve", "XAG/USD"), ("yahoo", "SI=F")]},
    ],
}
# ═══════════════════════════════════════════════════════════════════════════════════

NY = ZoneInfo("America/New_York")
STATE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "state.json")
CSV_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "signals.csv")
CYCLE_SEC = {"Quad": 31536000, "Year": 7889400, "Quarter": 1971000, "Month": 604800,
             "Week": 86400, "Day": 21600, "Session": 5400, "Micro": 1350}
# how much history each cycle needs (the quarter that ended + the one before it + margin)
HIST_DAYS = {"Quad": 1200, "Year": 300, "Quarter": 60, "Month": 30, "Week": 9, "Day": 2, "Session": 1, "Micro": 1}
REMAP_4H = MONTH_WEEKS_ON_4H and TIMEFRAME_MIN == 240


def tf_name(tf):
    return ("1M" if tf == 43200 else "1W" if tf == 10080 else "1D" if tf == 1440
            else f"{tf // 60}H" if tf >= 60 else f"{tf}m")


def bar_end(ts, tf):
    """closing time (ms) of the candle that opens at ts; monthly candles have different lengths"""
    if tf == 43200:
        d = datetime.fromtimestamp(ts / 1000, tz=timezone.utc)
        y, m = (d.year + 1, 1) if d.month == 12 else (d.year, d.month + 1)
        return int(datetime(y, m, 1, tzinfo=timezone.utc).timestamp() * 1000)
    return ts + tf * 60_000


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

# perpetuals that follow a market which closes (nights / weekends are removed)
MARKET_HOURS_ONLY = {"NAS100_USDT", "SP500_USDT", "SPX500_USDT", "US30_USDT", "XAU-USDT-SWAP", "XAG-USDT-SWAP"}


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
    bar = {1: "1m", 5: "5m", 15: "15m", 30: "30m", 60: "1H", 240: "4H", 1440: "1Dutc"}[tf]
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
    if inst in MARKET_HOURS_ONLY:
        out = {t: v for t, v in out.items() if market_open(t)}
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


TWELVE_CACHE = {}      # 15m / 4H / 1D candles, saved inside state.json between runs
_twelve_run = {}       # 5m candles, reused within one run


def f_twelve(sym, tf, n):
    """5m, 15m, 4H and 1D are downloaded directly; 1H is built from 15m to stay under 800 calls/day"""
    if tf == 5:
        if sym not in _twelve_run:
            _twelve_run[sym] = _twelve_get(sym, 5, 1500)
        return _twelve_run[sym]
    if tf == 60:
        d, out = f_twelve(sym, 15, 1500), {}
        for ts in sorted(d):
            o, h, l, c = d[ts]
            k = ts - ts % 3_600_000
            if k in out:
                po, ph, pl, _ = out[k]
                out[k] = (po, max(ph, h), min(pl, l), c)
            else:
                out[k] = (o, h, l, c)
        return out
    if tf not in (15, 240, 1440):
        return _twelve_get(sym, tf, n)
    now = time.time()
    key = f"{sym}|{tf}"
    hit = TWELVE_CACHE.get(key)
    if not hit or "next" not in hit or (now >= hit["next"] and market_open(now * 1000)):
        d = _twelve_get(sym, tf, 1500)
        # keep closed candles only, a half-formed one must not look closed later
        closed = sorted((ts, v) for ts, v in d.items() if ts + tf * 60_000 <= now * 1000)
        due = closed[-1][0] / 1000 + 2 * tf * 60 + 30 if closed else 0   # when the next candle has closed
        retry = {15: 290, 240: 3600, 1440: 43200}[tf]                    # if it is late
        hit = TWELVE_CACHE[key] = {
            "next": due if due > now else now + retry,
            "rows": ";".join(f"{ts},{o},{h},{l},{c}" for ts, (o, h, l, c) in closed),
        }
    out = {}
    for row in filter(None, hit["rows"].split(";")):
        ts, o, h, l, c = row.split(",")
        out[int(ts)] = (float(o), float(h), float(l), float(c))
    return out


def _twelve_get(sym, tf, n):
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


def market_open(ts_ms):
    """perpetuals trade 24/7: drop the hours the real market is closed, so quarters match the chart"""
    t = datetime.fromtimestamp(ts_ms / 1000, tz=NY)
    wd, h = t.weekday(), t.hour                      # Monday = 0
    return not (h == 17 or wd == 5 or (wd == 4 and h >= 17) or (wd == 6 and h < 18))


def f_hyperliquid(sym, tf, n):
    iv = {1: "1m", 5: "5m", 15: "15m", 60: "1h", 240: "4h", 1440: "1d"}[tf]
    now = int(time.time() * 1000)
    rows = http_json("https://api.hyperliquid.xyz/info", {"Content-Type": "application/json"},
                     {"type": "candleSnapshot", "req": {"coin": sym, "interval": iv,
                      "startTime": now - min(n, 5000) * tf * 60_000, "endTime": now}})
    return {int(r["t"]): (float(r["o"]), float(r["h"]), float(r["l"]), float(r["c"]))
            for r in rows if not sym.startswith("xyz:") or market_open(int(r["t"]))}


CAPITAL_PRICE = "bid"            # "bid", "ask" or "mid" - the broker chart is drawn on bid
_cap = {}


def _capital_call(method, path, body=None, auth=None):
    base = ("https://demo-api-capital.backend-capital.com" if os.environ.get("CAPITAL_DEMO", "").strip() in ("1", "true")
            else "https://api-capital.backend-capital.com")
    key = os.environ.get("CAPITAL_API_KEY", "").strip()
    if not key:
        raise RuntimeError("capital: no CAPITAL_API_KEY secret")
    h = {"X-CAP-API-KEY": key, "Content-Type": "application/json", "User-Agent": "qt-smt-bot"}
    h.update(auth or {})
    req = urllib.request.Request(base + path, data=json.dumps(body).encode() if body is not None else None,
                                 headers=h, method=method)
    with urllib.request.urlopen(req, timeout=25) as r:
        return json.loads(r.read().decode() or "{}"), r.headers


def _capital_login():
    email, pw = os.environ.get("CAPITAL_EMAIL", "").strip(), os.environ.get("CAPITAL_PASSWORD", "")
    if not email or not pw:
        raise RuntimeError("capital: no CAPITAL_EMAIL / CAPITAL_PASSWORD secret")
    _, hd = _capital_call("POST", "/api/v1/session", {"identifier": email, "password": pw, "encryptedPassword": False})
    _cap["auth"] = {"CST": hd["CST"], "X-SECURITY-TOKEN": hd["X-SECURITY-TOKEN"]}


def f_capital(sym, tf, n):
    res = {5: "MINUTE_5", 15: "MINUTE_15", 60: "HOUR"}.get(tf)
    if not res:
        raise RuntimeError("capital: only 5m / 15m / 1H candles are used")
    if "auth" not in _cap:
        _capital_login()
    out, end = {}, datetime.now(timezone.utc)
    for _ in range(8):                                   # max 1000 candles per request, walk backwards
        start = end - timedelta(minutes=tf * 1000)
        q = (f"/api/v1/prices/{urllib.parse.quote(sym)}?resolution={res}&max=1000"
             f"&from={start:%Y-%m-%dT%H:%M:%S}&to={end:%Y-%m-%dT%H:%M:%S}")
        try:
            d, _ = _capital_call("GET", q, auth=_cap["auth"])
        except urllib.error.HTTPError as e:
            if e.code != 401:
                raise
            _capital_login()                             # session lives 10 minutes: log in again once
            d, _ = _capital_call("GET", q, auth=_cap["auth"])
        rows = d.get("prices", [])
        if not rows:
            break
        for r in rows:
            ts = int(datetime.strptime(r["snapshotTimeUTC"][:19], "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc).timestamp() * 1000)
            def px(k):
                v = r[k]
                return (v["bid"] + v["ask"]) / 2 if CAPITAL_PRICE == "mid" else v[CAPITAL_PRICE]
            out[ts] = (px("openPrice"), px("highPrice"), px("lowPrice"), px("closePrice"))
        if len(out) >= n:
            break
        end = start
    return out


def f_mexc(sym, tf, n):
    iv = {1: "Min1", 5: "Min5", 15: "Min15", 60: "Min60", 240: "Hour4", 1440: "Day1"}[tf]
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
            if sym not in MARKET_HOURS_ONLY or market_open(int(t) * 1000):   # crypto trades 24/7, indices / metals do not
                out[int(t) * 1000] = (float(o), float(h), float(l), float(c))
        end = start - 1
        time.sleep(0.15)
    return out


PROVIDERS = {"capital": f_capital, "hyperliquid": f_hyperliquid, "mexc": f_mexc, "bybit": f_bybit, "okx": f_okx, "coinbase": f_coinbase, "twelve": f_twelve, "yahoo": f_yahoo}


def fetch_asset(asset, n_bars, tf, use_fast=True):
    """try each source in order; returns (candles, source_name) or (None, last_error)"""
    err = "no source"
    # crypto on Hyperliquid also serves 1H / 4H; "xyz:" markets only the small candles
    # "xyz:" indices (NDX / SPX) also serve 1H and 1D here; 4H, 1W and 1M are built from those, Yahoo is the backup
    def hl_ok(p, s):
        return p == "hyperliquid" and ((tf <= 240 and not s.startswith("xyz:")) or (tf in (60, 1440) and s.startswith("xyz:")))
    fast = [(p, s) for p, s in asset.get("fast", []) if use_fast and (tf <= 15 or hl_ok(p, s) or (p in ("capital", "mexc") and tf == 60))]
    best = None                          # longest daily history seen, if no source has enough
    for prov, sym in fast + asset["src"]:
        try:
            data = PROVIDERS[prov](sym, tf, n_bars)
            if len(data) >= 20:
                if tf != 1440:
                    return data, prov
                # same timestamp (00:00 UTC) for every source, so the assets of a set line up
                data = {(t + 21_600_000) // 86_400_000 * 86_400_000: v for t, v in sorted(data.items())}
                if min(data) <= (time.time() - 0.85 * n_bars * 86400) * 1000:
                    return data, prov
                if best is None or min(data) < min(best[0]):
                    best = (data, prov)
                log(f"   ! {asset['name']} via {prov}: history too short, trying the next source")
                continue
            err = f"{prov}: only {len(data)} candles"
        except Exception as e:  # noqa: BLE001
            err = f"{prov}: {type(e).__name__} {e}"
        log(f"   ! {asset['name']} via {prov} failed -> {err}")
    return best if best else (None, err)


_base_cache = {}


def fetch_cached(asset, n, base, use_fast=True):
    """fetch_asset, but a bigger download of the same asset + candle size is reused within one run"""
    k = (asset["name"], base, use_fast)
    hit = _base_cache.get(k)
    if hit and hit[2] >= n:
        return hit[0], hit[1]
    d, src = fetch_asset(asset, n, base, use_fast)
    if d is not None:
        _base_cache[k] = (d, src, n)
    return d, src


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


def levels_text(e):
    """invalidation + standard deviation prices for the alert text"""
    side = "below" if e["bull"] else "above"
    how = "close" if INVALIDATE_BY_CLOSE else "wick"
    sd = " | ".join(f"{k:g}: {e['level'] + (e['lv'] - e['level']) * k:g}" for k in SD_LEVELS if k < 0)
    return f"Invalidation: {how} {side} {e['lv']:g}\nSD from TCISD: {sd}"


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

        def emit(ts, key, text, parent=None, chart=None):
            if bar_end(ts, tf) >= min_event_ms:
                when = datetime.fromtimestamp(bar_end(ts, tf) / 1000, tz=NY).strftime("%m-%d %H:%M")
                events.append({"ts": ts, "key": key, "parent": parent, "chart": chart,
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

        def blocked_by(ts, e, i):
            """name of the first noise filter that rejects this confirmation, or None"""
            bull, c = e["bull"], bars[i][3]
            if FILTER_QUARTERS and e["q"] not in ALLOWED_QUARTERS:
                return f"quarter Q{e['q']}"
            if FILTER_ONE_PER_QUARTER and q_start in fired:
                return "already one signal this quarter"
            if FILTER_TCISD_TRUE_OPEN:     # only the TCISD level counts, the confirming close may go through True Open
                if true_open is None:
                    return "no True Open"
                if not ((e["level"] < true_open) if bull else (e["level"] > true_open)):
                    return f"TCISD {e['level']:g} on the wrong side of True Open {true_open:g}"
            if FILTER_DISPLACEMENT:
                prev = [abs(b[3] - b[0]) for b in bars[max(0, i - DISPLACEMENT_BARS):i]]
                if prev and abs(c - bars[i][0]) <= sum(prev) / len(prev):
                    return "no displacement"
            parents = [p for p in HTF_PARENTS.get(cyc, ()) if p in CYCLES]
            if FILTER_HTF_ALIGN and parents:
                for p in parents:
                    hist = BIAS.get((set_name, p), [])
                    k = bisect.bisect_right([h[0] for h in hist], bar_end(ts, tf))
                    if k and bull in hist[k - 1][1]:
                        break
                else:
                    return "no higher-cycle SMT in the same direction"
            return None

        def record(ts, e, i, why):
            rid = f"{e['key']}|{e['sw_ts']}"
            # entry = the latest close at the moment the bot can know about the signal (realistic when it is late)
            entry, stop = bars[-1][3], e["lv"]
            target = e["level"] + (stop - e["level"]) * TARGET_SD
            missed = not (stop < entry < target) if e["bull"] else not (target < entry < stop)
            RECORDS.setdefault(rid, {
                "id": rid, "known_ms": bar_end(ts, tf), "confirm_ms": bar_end(bar_ts[i], tf), "tf": tf, "set": set_name, "asset": names[0], "cycle": cyc,
                "quarter": e["q"], "side": "bull" if e["bull"] else "bear", "status": "filtered" if why else "signal",
                "reason": why or "", "late_candles": len(bars) - 1 - i, "tcisd": f"{e['level']:g}",
                "entry": f"{entry:g}", "stop": f"{stop:g}", "target": f"{target:g}",
                "result": "missed" if missed else "open", "result_ms": "", "mae": "", "max_sd": ""})

        def check_tcisd(ts, e, i):
            """confirm on a close through the level, within TCISD_BARS of the swing"""
            if e["level"] is None:
                return
            c = bars[i][3]
            if TCISD_BARS and i - e["sw"] > TCISD_BARS:
                e["level"] = None
            elif (c > e["level"]) if e["bull"] else (c < e["level"]):
                why = blocked_by(ts, e, i)       # the first body break decides
                if LOG_SIGNALS and e["sent"] and bar_end(ts, tf) >= min_event_ms:
                    record(ts, e, i, why)
                if why:
                    if bar_end(ts, tf) >= min_event_ms:
                        log(f"   filtered {set_name} {e.get('name', label)}: {why}")
                elif SEND_TCISD and e["sent"]:
                    fired.add(q_start)
                    e["tc_key"] = f"{e['key']}|tc|{e['sw_ts']}"
                    icon = "🟩" if e["bull"] else "🟥"
                    chart = None
                    if SEND_CHART:
                        s0 = max(0, min(i - CHART_BARS.get(cyc, 80) + 1, e["sw"] - 5))
                        # bars/ts/tf = fallback picture in the analysis candle size; the rest are times and prices
                        chart = {"bars": bars[s0:i + 1], "ts": bar_ts[s0:i + 1], "tf": tf,
                                 "sw_ts": e["sw_ts"], "t_conf": bar_ts[i], "lv": e["lv"], "tcisd": e["level"],
                                 "true_open": true_open, "q_start": q_start, "bull": e["bull"],
                                 "cycle": cyc, "set": set_name, "title": f"{set_name} · {e['name']} SMT + TCISD",
                                 "names": names, "prev_q_start": prev_q_start,
                                 "others": [{t: v for t, v in d.items() if t <= bar_ts[i]} for d in data]}
                    emit(ts, e["tc_key"], f"{icon} {e['name']} SMT + TCISD confirmed (live)\n{e['info']}\n{names[0]} closed through {e['level']:g}\n{levels_text(e)}",
                         chart=chart)
                e["level"] = None

        fired = set()                                    # quarters that already gave a signal
        hist = BIAS[(set_name, cyc)] = []
        cur = [[None] * len(data) for _ in range(4)]     # [high, low, bodyHigh, bodyLow] per asset
        prv = [[None] * len(data) for _ in range(4)]
        bars, bar_ts, entries = [], [], []       # reference-asset candles (+ their times), live + past SMTs
        live = {"bear": None, "bull": None}
        count = {"bear": 0, "bull": 0}
        last_q, q_start, true_open, need_to = None, None, None, False
        prev_q_start = None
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
                prev_q_start, last_q, q_start = q_start, q, ts

            ref = data[0].get(ts)
            i = None
            if ref:
                bars.append(ref)
                bar_ts.append(ts)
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
                    e = {"bull": bull, "q": q + 1, "sent": False, "tc_key": None,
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
                # the swing candle can confirm too, if its body closes through the level
                if moved:
                    for j in range(e["sw"], i + 1):
                        check_tcisd(ts, e, j)
            hist.append((bar_end(ts, tf), {e["bull"] for e in entries if e["sent"]}))
        # status for the Actions log: which SMTs are still waiting, and why
        if bars:
            for e in entries:
                if e["sent"] and e["level"] is not None:
                    log(f"   wait {set_name} {e['name']}: no body close {'above' if e['bull'] else 'below'} "
                        f"TCISD {e['level']:g} yet (last close {bars[-1][3]:g})")
    return events


# ───────────────────────────── STATE / TELEGRAM / DISCORD ─────────────────────────────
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


def multipart(fields, file_field, filename, data):
    """build a multipart/form-data body (stdlib only) with text fields + one PNG file"""
    bd = "----qtsmt" + os.urandom(8).hex()
    out = []
    for k, v in fields.items():
        out.append(f'--{bd}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode())
    out.append(f'--{bd}\r\nContent-Disposition: form-data; name="{file_field}"; filename="{filename}"\r\n'
               f'Content-Type: image/png\r\n\r\n'.encode() + data + b"\r\n")
    out.append(f"--{bd}--\r\n".encode())
    return b"".join(out), f"multipart/form-data; boundary={bd}"


def send_discord(text, dry):
    """send the same text to a Discord channel webhook (optional: needs the DISCORD_WEBHOOK secret)"""
    url = os.environ.get("DISCORD_WEBHOOK", "").strip()
    if not url or dry:
        return True                      # not configured / dry run -> nothing to do, not an error
    # Discord allows 2000 characters per message: split instead of cutting off
    parts = [text[i:i + 1900] for i in range(0, len(text), 1900)] or [""]
    for part in parts:
        sent = False
        for attempt in range(3):
            try:
                req = urllib.request.Request(
                    url,
                    data=json.dumps({"content": part}).encode(),
                    headers={"Content-Type": "application/json", "User-Agent": "Mozilla/5.0 (qt-smt-bot)"},
                )
                with urllib.request.urlopen(req, timeout=25) as r:
                    r.read()
                sent = True
                break
            except urllib.error.HTTPError as e:
                if e.code == 429:        # rate limited: wait, then retry
                    time.sleep(2)
                    continue
                log("Discord HTTP error:", e.code, e.read().decode(errors="ignore")[:300])
                return False
            except Exception as e:  # noqa: BLE001
                log("Discord error:", e)
                time.sleep(2)
        if not sent:
            return False
        time.sleep(0.4)
    return True


def send_discord_photo(png, text):
    url = os.environ.get("DISCORD_WEBHOOK", "").strip()
    if not url:
        return True
    body, ctype = multipart({"payload_json": json.dumps({"content": text[:1900]})}, "files[0]", "chart.png", png)
    for attempt in range(3):
        try:
            req = urllib.request.Request(url, data=body, headers={"Content-Type": ctype, "User-Agent": "Mozilla/5.0 (qt-smt-bot)"})
            with urllib.request.urlopen(req, timeout=40) as r:
                r.read()
            return True
        except urllib.error.HTTPError as e:
            if e.code == 429:
                time.sleep(2)
                continue
            log("Discord photo HTTP error:", e.code, e.read().decode(errors="ignore")[:300])
            return False
        except Exception as e:  # noqa: BLE001
            log("Discord photo error:", e)
            time.sleep(2)
    return False


def _telegram_only(text, dry):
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


def _telegram_photo(png, caption):
    token = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    chat = os.environ.get("TELEGRAM_CHAT_ID", "").strip()
    if not token or not chat:
        log("ERROR: TELEGRAM_BOT_TOKEN / TELEGRAM_CHAT_ID secrets are missing")
        return False
    body, ctype = multipart({"chat_id": chat, "caption": caption[:1024]}, "photo", "chart.png", png)
    for attempt in range(2):
        try:
            req = urllib.request.Request(f"https://api.telegram.org/bot{token}/sendPhoto", data=body,
                                         headers={"Content-Type": ctype, "User-Agent": "Mozilla/5.0 (qt-smt-bot)"})
            with urllib.request.urlopen(req, timeout=40) as r:
                d = json.loads(r.read().decode())
            if d.get("ok"):
                return True
            log("Telegram photo refused:", d)
        except urllib.error.HTTPError as e:
            log("Telegram photo HTTP error:", e.code, e.read().decode(errors="ignore")[:300])
        except Exception as e:  # noqa: BLE001
            log("Telegram photo error:", e)
        time.sleep(2)
    return False


def send_telegram(text, dry):
    """send text to Telegram AND Discord. The result only depends on Telegram (Discord is an extra copy),
    so a Discord outage never makes the bot resend the same alert to Telegram."""
    ok = _telegram_only(text, dry)
    if not send_discord(text, dry):
        log("Discord send failed (the alert still counts as sent through Telegram)")
    return ok


def send_alert(text, dry, png=None):
    """alert with a chart image (caption = text). Falls back to plain text if the picture cannot be sent."""
    if png is None:
        return send_telegram(text, dry)
    if dry:
        log(f"--- DRY RUN, would send (+ chart image, {len(png)} bytes) ---\n" + text + "\n---------------------------")
        return True
    if len(text) <= 1024:
        ok = _telegram_photo(png, text)
    else:                                     # caption limit: picture with the headline, then the full text
        ok = _telegram_photo(png, text.split("\n")[0]) and _telegram_only(text, dry)
    if not ok:
        log("chart could not be sent, falling back to text only")
        return send_telegram(text, dry)
    if not send_discord_photo(png, text):
        log("Discord send failed (the alert still counts as sent through Telegram)")
    return True


# ───────────────────────────── CHART ─────────────────────────────
def resample(data, kind):
    """build 4H (New York 18:00 anchored, like the trading day), weekly (Monday) or monthly candles from smaller ones"""
    out = {}
    for ts in sorted(data):
        o, h, l, c = data[ts]
        if kind == "4h":
            t = datetime.fromtimestamp(ts / 1000, tz=NY)
            key = ts - ((t.hour * 60 + t.minute + 360) % 240) * 60_000
        elif kind == "4hu":                           # 4H candles at 00:00 / 04:00 ... UTC, like a crypto chart
            key = ts - ts % 14_400_000
        else:
            d = datetime.fromtimestamp(ts / 1000, tz=timezone.utc).date()
            d = d - timedelta(days=d.weekday()) if kind == "1w" else d.replace(day=1)
            key = int(datetime(d.year, d.month, d.day, tzinfo=timezone.utc).timestamp() * 1000)
        b = out.get(key)
        out[key] = (o, h, l, c) if b is None else (b[0], max(b[1], h), min(b[2], l), c)
    return out


def get_candles(asset, ctf, n_bars):
    """n_bars candles of candle size ctf for one asset: fetched directly, or built from 1H / 1D candles"""
    base, kind, mult = {240: (60, "4h", 4), 10080: (1440, "1w", 7), 43200: (1440, "1m", 31)}.get(ctf, (ctf, None, 1))
    crypto = [p for p, s in asset.get("fast", []) if p in ("hyperliquid", "mexc") and not s.startswith("xyz:")]
    if ctf == 240 and crypto:
        if crypto[0] == "hyperliquid":
            base, kind, mult = 240, None, 1      # native 4H candles (00:00 UTC), same as the TradingView chart
        else:
            base, kind, mult = 60, "4hu", 4      # MEXC: build the same 00:00 UTC 4H candles from 1H
    if ctf == 240 and asset["src"][0][0] == "twelve":
        d, src = fetch_cached(asset, n_bars + 10, 240)       # native 4H candles
        if d is not None:
            return d, src                                    # if it fails: build from 1H below
    # Quad (monthly) needs years of history, more than Hyperliquid has for the indices: Yahoo only
    d, src = fetch_cached(asset, n_bars * mult + 10, base, use_fast=ctf != 43200)
    if d is None:
        return None, src
    return (resample(d, kind) if kind else d), src


def chart_needs_fetch(c):
    """True when the analysis candles of the alert cannot be drawn as they are (other candle size or too few candles)"""
    return CHART_TF.get(c["cycle"], c["tf"]) != c["tf"] or len(c["bars"]) < CHART_BARS.get(c["cycle"], 80)


def chart_view(c, cache, need):
    """candles to draw for every asset of the set, in the chart candle size of the cycle
    (fallback: the analysis candles of the alert). Returns (reference bars, times, tf, candles per asset)."""
    ctf = CHART_TF.get(c["cycle"], c["tf"])
    if not chart_needs_fetch(c):
        return c["bars"], c["ts"], c["tf"], c["others"]
    datas = []
    for n, asset in enumerate(SETS[c["set"]]):
        key = (c["set"], ctf, n)
        if key not in cache:
            cache[key] = get_candles(asset, ctf, need[(c["set"], ctf)])
            log(f"   chart {asset['name']} {CHART_TF_NAME.get(ctf, ctf)}: " + (f"{len(cache[key][0])} candles via {cache[key][1]}" if cache[key][0] else f"failed ({cache[key][1]})"))
        datas.append(cache[key][0])
    ref = datas[0]
    if ref:
        keys = [k for k in sorted(ref) if k <= c["t_conf"]][-CHART_BARS.get(c["cycle"], 80):]
        if len(keys) >= 10:
            return [ref[k] for k in keys], keys, ctf, [d or c["others"][n] for n, d in enumerate(datas)]
    log("   chart: using the analysis candles instead (chart candles not available)")
    return c["bars"], c["ts"], c["tf"], c["others"]


def smt_points(c):
    """per asset: (previous quarter extreme, current quarter extreme, swept?) as ((time, price), (time, price), bool)"""
    bull, p0, q0 = c["bull"], c["prev_q_start"], c["q_start"]
    if p0 is None:
        return [None] * len(c["others"])

    def run(col):
        out = []
        for d in c["others"]:
            def val(t):
                o, h, l, cl = d[t]
                if col == "wick":
                    return l if bull else h
                return min(o, cl) if bull else max(o, cl)
            prev = [t for t in d if p0 <= t < q0]
            cur = [t for t in d if t >= q0]
            if not prev or not cur:
                out.append(None)
                continue
            pick = min if bull else max
            a, b = pick(prev, key=val), pick(cur, key=val)
            swept = val(b) < val(a) if bull else val(b) > val(a)
            out.append(((a, val(a)), (b, val(b)), swept))
        return out

    wick = run("wick")
    if len({x[2] for x in wick if x}) == 2:      # some swept, some held
        return wick
    return run("body")                           # hidden SMT: only the bodies diverge


def render_chart(c):
    """PNG (bytes): one panel per asset with the SMT lines; the first panel also has
    True Open, TCISD, invalidation and the standard deviation levels counted from TCISD"""
    try:
        import io
        import matplotlib
        matplotlib.use("Agg")
        import matplotlib.pyplot as plt
        from matplotlib.patches import Rectangle
    except Exception as e:  # noqa: BLE001
        log("chart skipped (matplotlib not installed):", e)
        return None
    try:
        ts, n, bull = c["ts"], len(c["bars"]), c["bull"]
        names, panels = c["names"], c["panels"]
        bg, fg, grid, up, dn = "#131722", "#d1d4dc", "#2a2e39", "#26a69a", "#ef5350"
        gold, red = "#f5c542", "#ff5252"
        rows = len(names)
        fig, axes = plt.subplots(rows, 1, figsize=(11, 6 + 2.7 * (rows - 1)), dpi=110, sharex=True,
                                 squeeze=False, gridspec_kw={"height_ratios": [2.2] + [1] * (rows - 1)})
        axes = [a[0] for a in axes]
        fig.patch.set_facecolor(bg)
        step_ms = c["tf"] * 60_000

        def pos(t):                          # x position of time t (None = left of the chart)
            k = bisect.bisect_right(ts, t) - 1
            return k if k >= 0 else None

        points = smt_points(c)
        for a, ax in enumerate(axes):
            ax.set_facecolor(bg)
            candles = [(k, c["bars"][k]) for k in range(n)] if a == 0 else \
                      [(pos(t), v) for t, v in sorted(panels[a].items()) if ts[0] <= t < ts[-1] + step_ms]
            ys = [v for _, b in candles for v in (b[1], b[2])]
            sd = []
            if a == 0:
                if SHOW_SD and c["lv"] != c["tcisd"]:
                    sd = [(k, c["tcisd"] + (c["lv"] - c["tcisd"]) * k) for k in SD_LEVELS if k < 0]
                ys += [y for _, y in sd]
                ys += [v for v in (c["lv"], c["tcisd"], c["true_open"]) if v is not None]
            pt = points[a]
            if pt:
                ys += [pt[0][1], pt[1][1]]
            if not ys:
                ax.set_title(f"{names[a]} (no candles)", color=fg, fontsize=10, loc="left")
                continue
            lo, hi = min(ys), max(ys)
            pad = (hi - lo) * 0.1 or 1.0
            min_body = (hi - lo) * 0.002
            for k, (o, h, l, cl) in candles:
                col = up if cl >= o else dn
                ax.vlines(k, l, h, color=col, linewidth=1)
                ax.add_patch(Rectangle((k - 0.32, min(o, cl)), 0.64, max(abs(cl - o), min_body), color=col, linewidth=0))

            q_ix = pos(c["q_start"])
            if q_ix is not None:
                ax.axvline(q_ix, color="#787b86", linestyle=":", linewidth=1)

            if a == 0:
                def hline(y, color, label, style="--", width=1.2):
                    if y is None:
                        return
                    ax.hlines(y, 0, n - 1, colors=color, linestyles=style, linewidth=width)
                    ax.text(n - 0.4, y, f" {label} {y:g}", color=color, va="center", ha="left", fontsize=8)
                hline(c["true_open"], "#b2b5be", "True Open", ":")
                hline(c["tcisd"], "#ff9800", "TCISD 0", "-")
                hline(c["lv"], red, "Invalidation (SD 1)", "-", 1.6)
                x1 = n + max(20, 0.24 * n)       # SD column at the right edge, clear of the candles and labels
                x2 = x1 + max(3, 0.04 * n)
                for k, y in sd:
                    ax.hlines(y, x1, x2, colors="#b388ff", linewidth=1.4)
                    ax.text(x2 + 0.5, y, f"SD {k:g}  {y:g}", color="#b388ff", va="center", ha="left", fontsize=7.5)
                ax.plot(n - 1, c["bars"][-1][3], marker="o", markersize=9, markerfacecolor="none", markeredgecolor="#ffffff")

            if pt:
                (t1, y1), (t2, y2), swept = pt
                x1, x2 = pos(t1), pos(t2)
                if x1 is not None and x2 is not None:
                    ax.plot([x1, x2], [y1, y2], color=gold, linewidth=2, marker="o", markersize=4)
                    ax.annotate("swept" if swept else "held", (x2, y2), color=gold, fontsize=9, ha="center",
                                va="top" if bull else "bottom", textcoords="offset points", xytext=(0, -6 if bull else 6))

            ax.set_ylim(lo - pad, hi + pad)
            ax.tick_params(colors=fg, labelsize=8)
            ax.grid(color=grid, linewidth=0.5)
            for sp in ax.spines.values():
                sp.set_color(grid)
            title = names[a]
            if a == 0:
                title = f"{c['title']} · {names[a]} · {CHART_TF_NAME.get(c['tf'], str(c['tf']) + 'm')} (NY time)"
            ax.set_title(title, color=fg, fontsize=11, loc="left")

        axes[-1].set_xlim(-1, n + max(40, n * 0.48))
        idx = list(range(0, n, max(1, n // 8)))
        fmt = "%Y-%m" if c["tf"] >= 43200 else "%y-%m-%d" if c["tf"] >= 10080 else "%m-%d" if c["tf"] >= 1440 else "%m-%d %H:%M"
        axes[-1].set_xticks(idx)
        axes[-1].set_xticklabels([datetime.fromtimestamp(ts[k] / 1000, tz=NY).strftime(fmt) for k in idx], rotation=30, ha="right")
        fig.tight_layout()
        buf = io.BytesIO()
        fig.savefig(buf, format="png", facecolor=bg)
        plt.close(fig)
        return buf.getvalue()
    except Exception as e:  # noqa: BLE001
        log("chart error:", type(e).__name__, e)
        return None


def demo_chart():
    """fake chart, only used by --test to check that the picture works"""
    rnd = random.Random(7)
    t0 = int(time.time() * 1000) // 300_000 * 300_000 - 60 * 300_000
    ts = [t0 + k * 300_000 for k in range(60)]
    others = []
    for start in (100.0, 50.0, 10.0):
        price, d = start, {}
        for k, t in enumerate(ts):
            o = price
            cl = o + start / 100 * (rnd.uniform(-0.6, 0.6) + (0.08 if k < 35 else -0.3))
            d[t] = (o, max(o, cl) + start / 100 * rnd.uniform(0.05, 0.4), min(o, cl) - start / 100 * rnd.uniform(0.05, 0.4), cl)
            price = cl
        others.append(d)
    bars = [others[0][t] for t in ts]
    sw = max(range(25, 60), key=lambda k: bars[k][1])
    return {"bars": bars, "ts": ts, "tf": 5, "sw_ts": ts[sw], "t_conf": ts[-1], "lv": bars[sw][1], "tcisd": bars[sw][0],
            "true_open": bars[25][0], "q_start": ts[25], "prev_q_start": ts[0], "bull": False, "cycle": "Day",
            "set": "Set 1", "names": ["BTCUSD", "ETHUSD", "XRPUSD"], "others": others, "panels": others,
            "title": "DEMO (not a real alert)"}


# ───────────────────────────── SIGNAL LOG ─────────────────────────────
CSV_FIELDS = ["id", "time_ny", "known_ms", "confirm_ms", "tf", "set", "asset", "cycle", "quarter", "side", "status", "reason",
              "late_candles", "tcisd", "entry", "stop", "target", "result", "result_ms", "mae", "max_sd"]


def load_signals():
    if not os.path.exists(CSV_FILE):
        return {}
    with open(CSV_FILE, newline="", encoding="utf-8") as f:
        return {r["id"]: r for r in csv.DictReader(f)}


def set_alert_entry(r, data, sent_ms):
    """entry = price when the alert appears: close of the last closed candle at send time"""
    last = max(ts for ts in data if bar_end(ts, r["tf"]) <= sent_ms)
    entry, stop, target = data[last][3], float(r["stop"]), float(r["target"])
    ok = (stop < entry < target) if r["side"] == "bull" else (target < entry < stop)
    r.update(entry=f"{entry:g}", known_ms=sent_ms, result="open" if ok else "missed")


def update_results(rows, prices, now_ms):
    """open rows: which was touched first on later CLOSED candles? both in one candle counts as "sl" (worst case).
    mae = how far beyond the stop price went, max_sd = how far toward the target (both in SD units = |TCISD - stop|)"""
    for r in rows.values():
        tf = int(r["tf"])
        data = prices.get((r["set"], tf))
        if r["result"] in ("missed", "skipped", "unknown") or not data:
            continue
        bull, stop, target = r["side"] == "bull", float(r["stop"]), float(r["target"])
        tcisd, start = float(r["tcisd"]), int(r["known_ms"])
        unit = abs(tcisd - stop) or 1.0
        if r["result"] == "open" and min(data) > start:      # history no longer reaches back to the signal
            r["result"] = "unknown"
            continue
        mae, mfe = float(r.get("mae") or 0), float(r.get("max_sd") or 0)
        for ts in sorted(data):
            if ts < start or bar_end(ts, tf) > now_ms or ts > start + TRACK_HOURS * 3600_000:
                continue
            _, h, l, _ = data[ts]
            mae = max(mae, (stop - l) / unit if bull else (h - stop) / unit)
            mfe = max(mfe, (h - tcisd) / unit if bull else (tcisd - l) / unit)
            if r["result"] == "open":
                sl = l <= stop if bull else h >= stop
                tp = h >= target if bull else l <= target
                if sl or tp:
                    r["result"], r["result_ms"] = "sl" if sl else "tp", str(bar_end(ts, tf))
        r["mae"], r["max_sd"] = f"{mae:.2f}", f"{mfe:.2f}"


def save_signals(rows):
    with open(CSV_FILE, "w", newline="", encoding="utf-8") as f:
        # columns from another bot version (the mm_* / mmxm ones) are dropped from the file
        w = csv.DictWriter(f, fieldnames=CSV_FIELDS, extrasaction="ignore")
        w.writeheader()
        for r in sorted(rows.values(), key=lambda r: int(r["known_ms"])):
            r["time_ny"] = datetime.fromtimestamp(int(r["known_ms"]) / 1000, tz=NY).strftime("%Y-%m-%d %H:%M")
            w.writerow(r)


# ───────────────────────────── MAIN ─────────────────────────────
def main():
    args = sys.argv[1:]
    dry = "--dry" in args
    lookback = LOOKBACK_MIN
    if "--lookback" in args:
        lookback = int(args[args.index("--lookback") + 1])

    if "--test" in args:
        msg = (f"✅ QT SMT Bot connected\nCycles: {', '.join(f'{c} {tf_name(cycle_tf(c))}' for c in CYCLES)}"
               f"\nSets: {', '.join(ENABLED_SETS)}")
        ok = send_alert(msg, dry, render_chart(demo_chart()) if SEND_CHART else None)
        sys.exit(0 if ok else 1)

    now_ms = int(time.time() * 1000)
    state = load_state()
    TWELVE_CACHE.update(state.get("twelve", {}))
    state["twelve"] = TWELVE_CACHE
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
    prices = {}                                   # (set, candle size) -> reference asset candles
    RECORDS.clear()
    alerted = {}                                  # records whose alert really went out in this run
    errors = []
    for tf, cycles in groups.items():
        days = max(HIST_DAYS[c] for c in cycles) + 1
        n_bars = min(int(days * 1440 / tf), 20000)
        for set_name in ENABLED_SETS:
            assets = SETS[set_name]
            data, ok = [], True
            for a in assets:
                d, src = get_candles(a, tf, n_bars)
                if d is None:
                    ok = False
                    errors.append((f"{set_name}:{a['name']}:{tf}", f"{a['name']} ({set_name}, {tf_name(tf)}): {src}"))
                else:
                    log(f"   {tf_name(tf):>3} {set_name} {a['name']:<10} {len(d):>5} candles via {src}")
                    data.append(d)
            if not ok:
                log(f"   {set_name} ({tf_name(tf)}) skipped (missing data)")
                continue
            prices[(set_name, tf)] = data[0]
            new_events += detect_set(set_name, [a["name"] for a in assets], data, now_ms, lookback, tf, cycles)

    # unsent events only, oldest first
    fresh = sorted([e for e in new_events if e["key"] not in state["sent"]], key=lambda e: e["ts"])
    # alert only on TCISD confirmation; skip one whose SMT died on that very candle
    died = {(e["parent"], e["ts"]) for e in fresh if e["parent"]}
    fresh = [e for e in fresh if e["parent"] is None and "|tc|" in e["key"] and (e["key"], e["ts"]) not in died]
    log(f"events in window: {len(new_events)} | new: {len(fresh)}")

    if fresh:
        stamp = datetime.fromtimestamp(now_ms / 1000, tz=NY).strftime("%Y-%m-%d %H:%M")
        # how many chart candles each (set, candle size) needs, including the age of the alert
        need, cache = {}, {}
        for e in fresh:
            c = e.get("chart")
            ctf = CHART_TF.get(c["cycle"], c["tf"]) if c else None
            if SEND_CHART and c and chart_needs_fetch(c):
                age = int((now_ms - c["t_conf"]) / (ctf * 60_000)) + 1
                k = (c["set"], ctf)
                need[k] = max(need.get(k, 0), CHART_BARS.get(c["cycle"], 80) + age)
        for n_sent, e in enumerate(fresh):
            rid = e["key"].replace("|tc|", "|")
            r = RECORDS.get(rid)
            if r and LOG_SIGNALS:                # entry at alert time, and is the signal still worth sending?
                set_alert_entry(r, prices[(r["set"], r["tf"])], int(time.time() * 1000))
                delay = (int(time.time() * 1000) - int(r["confirm_ms"])) / (r["tf"] * 60_000)
                why = ("price already beyond stop/target" if r["result"] == "missed"
                       else f"stale: confirmed {delay:.1f} candles ago" if delay > MAX_DELAY_BY_SET.get(r["set"], MAX_ALERT_DELAY_CANDLES) else "")
                if why:
                    log(f"   not sent {r['set']} {r['asset']} {r['cycle']} {r['side']}: {why}")
                    r.update(status="stale", reason=why, result="skipped")
                    alerted[rid] = r
                    if not dry:
                        state["sent"][e["key"]] = now_ms         # do not retry it every run
                    continue
            text = e["text"] + f"\n\n{stamp} NY"
            png = None
            if SEND_CHART and e.get("chart"):
                b_, t_, tf_, p_ = chart_view(e["chart"], cache, need)
                png = render_chart({**e["chart"], "bars": b_, "ts": t_, "tf": tf_, "panels": p_})
            if send_alert(text, dry, png):
                if not dry:
                    state["sent"][e["key"]] = now_ms
                    if r:
                        alerted[r["id"]] = r
            else:
                log("send failed - this and the remaining events stay unsent and will be retried next run")
                break
            if n_sent < len(fresh) - 1:
                time.sleep(1.2)             # stay below the Telegram / Discord rate limits

    # throttled data-problem notices
    for key, msg in errors:
        last = state["errors"].get(key, 0)
        if now_ms - last > ERROR_NOTICE_HOURS * 3600_000:
            if send_telegram("⚠️ QT SMT Bot data problem\n" + msg[:600], dry) and not dry:
                state["errors"][key] = now_ms

    if not dry:
        save_state(state, now_ms)
        if LOG_SIGNALS:
            rows = load_signals()
            for rid, r in RECORDS.items():
                rows.setdefault(rid, r)
            rows.update(alerted)                  # the entry at alert time wins over an earlier unsent record
            update_results(rows, prices, now_ms)
            save_signals(rows)


if __name__ == "__main__":
    main()













































































































































