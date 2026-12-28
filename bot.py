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
  TWELVE_DATA_KEY      optional (free twelvedata.com API key, backup source for indices / metals)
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
CYCLES = ["Day"]             # Full MMXM was only backtested on the 15m (Day) cycle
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
FILTER_QUARTERS = False
ALLOWED_QUARTERS = (1, 2, 3, 4)  # only used when FILTER_QUARTERS = True, e.g. (3, 4) = SMT in Q3 (vs Q2) and in Q4 (vs Q3)
# ── MMXM (Market Maker Model), checked on every SMT + TCISD confirmation ──
#   1 original consolidation = defining range of Q1 (last 2/3 of Q1, same as the indicator's DFR) of this cycle
#   2 liquidity engineered   = after Q1, price swept the range low (buy model) / range high (sell model)
#   3 smart money reversal   = the confirming candle is a displacement (body bigger than the recent average)
#   4 delivery               = price is still on the near side of the range, target = the far side of the range
MMXM_TAG = True                  # show the MMXM check in the alert and in signals.csv
MMXM_REQUIRE_PD = True           # True = the confirming close must be in discount (buy) / premium (sell) of the dealing range
MMXM_REQUIRE_FVG = True          # True = the reversal leg must have left a fair value gap in the signal direction
FILTER_MMXM = False              # True = only send signals where the MMXM check is valid
# ── MMXM full model (PD array, ERL/IRL, timeframe alignment, stages) ──
FULL_MMXM = True                 # alert only when the 15m model has a 4H PD array + MSS; stop = model reversal, target = O.C.
MMXM_REQUIRE_HTF_PDA = True      # part of the MMXM check: the reversal (terminus) must tap a higher-timeframe PD array
SEND_MMXM_STAGES = False         # extra alerts: MSS, 1st / 2nd re-accumulation (re-distribution), reprice to O.C.
COMBINE_SMT = True               # True = an MMXM stage alert needs a same-direction SMT at the reversal (both in one message)
SMT_NEAR_BARS = 10               # max candles between the SMT extreme and the model's reversal candle
MM_HTF = {1: 15, 5: 60, 15: 240, 60: 1440, 240: 10080, 1440: 43200, 10080: 43200}   # entry candle -> PD array candle
MM_LOOKBACK = 200                # candles searched for the model
MM_OC_LEN = 20                   # candles before the O.C. extreme that form the original consolidation
MM_PIVOT = 3                     # swing strength (candles on each side)
HTF_DATA = {}                    # (set, candle size) -> higher-timeframe candles of the reference asset
LOG_SIGNALS = True               # write every signal (sent AND filtered) and its result to signals.csv
TARGET_SD = -3.5                   # the result is "tp" when this SD level is hit before the SMT extreme ("sl")
MAX_ALERT_DELAY_CANDLES = 2     # no alert when the confirming candle closed more than this many candles ago (late run)
TRACK_HOURS = 24                 # mae / max_sd keep being tracked this long after the signal
RECORDS = {}                     # confirmations found in this run
BIAS = {}                        # (set, cycle) -> [(candle close time, sides with a live SMT)], filled every run
INVALIDATE_BY_CLOSE = True   # False = a wick beyond the SMT extreme invalidates it
MAX_ACTIVE_SMT = 6           # per cycle, same as the indicator
SEND_CHART = True            # attach a chart image to every alert (first asset of the set)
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
#   twelve   = Twelve Data (needs TWELVE_DATA_KEY, free = 800 calls/day, so keep it as a BACKUP only)
#   yahoo    = Yahoo Finance (NQ=F / ES=F / YM=F futures trade ~23h a day, unlike the cash indices ^NDX etc.)
MARKET_HOURS_ONLY = True      # indices / metals on MEXC / OKX trade 24/7: True = ignore the weekend (the 17:00 NY hour is kept)
SETS = {
    "Set 1": [
        {"name": "BTCUSD", "fast": [("mexc", "BTC_USDT"), ("hyperliquid", "BTC")], "src": [("coinbase", "BTC-USD"), ("okx", "BTC-USDT-SWAP"), ("bybit", "BTCUSDT")]},
        {"name": "ETHUSD", "fast": [("mexc", "ETH_USDT"), ("hyperliquid", "ETH")], "src": [("coinbase", "ETH-USD"), ("okx", "ETH-USDT-SWAP"), ("bybit", "ETHUSDT")]},
        {"name": "XRPUSD", "fast": [("mexc", "XRP_USDT"), ("hyperliquid", "XRP")], "src": [("coinbase", "XRP-USD"), ("okx", "XRP-USDT-SWAP"), ("bybit", "XRPUSDT")]},
    ],
    # "fast" = near real-time perpetuals, used on small candles (Week / Day / Session)
    # "src"  = long history, used by Month / Quarter / Quad and as backup if "fast" fails
    "Set 2": [
        {"name": "NDX", "main": True, "fast": [("mexc", "NAS100_USDT"), ("capital", "US100"), ("hyperliquid", "xyz:XYZ100")], "src": [("yahoo", "NQ=F"), ("yahoo", "^NDX")]},
        {"name": "SPX", "main": True, "fast": [("mexc", "SPX500_USDT"), ("capital", "US500"), ("hyperliquid", "xyz:SP500")], "src": [("yahoo", "ES=F"), ("yahoo", "^GSPC")]},
        {"name": "DJI", "main": True, "fast": [("mexc", "US30_USDT"), ("capital", "US30")], "src": [("yahoo", "YM=F"), ("yahoo", "^DJI")]},   # delete this line for a 2-asset Set 2
    ],
    "Set 3": [
        {"name": "XAUUSD", "main": True, "fast": [("okx", "XAU-USDT-SWAP"), ("capital", "GOLD"), ("hyperliquid", "xyz:GOLD")], "src": [("yahoo", "GC=F"), ("twelve", "XAU/USD")]},
        {"name": "XAGUSD", "main": True, "fast": [("okx", "XAG-USDT-SWAP"), ("capital", "SILVER"), ("hyperliquid", "xyz:SILVER")], "src": [("yahoo", "SI=F"), ("twelve", "XAG/USD")]},
    ],
}
# ═══════════════════════════════════════════════════════════════════════════════════

NY = ZoneInfo("America/New_York")
STATE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "state.json")
CSV_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "signals.csv")
CYCLE_SEC = {"Quad": 31536000, "Year": 7889400, "Quarter": 1971000, "Month": 604800,
             "Week": 86400, "Day": 21600, "Session": 5400, "Micro": 1350}
# how much history each cycle needs (the quarter that ended + the one before it + margin)
HIST_DAYS = {"Quad": 800, "Year": 200, "Quarter": 60, "Month": 30, "Week": 9, "Day": 2, "Session": 1, "Micro": 1}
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
                if not (MARKET_HOURS_ONLY and inst.startswith(("XAU-", "XAG-")) and not market_open(int(r[0]))):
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


def market_open(ts_ms):
    """perpetuals trade 24/7: ignore only the low volume weekend (Friday 18:00 to Sunday 18:00 NY).
    The 17:00 NY hour is kept, like on the exchange chart."""
    t = datetime.fromtimestamp(ts_ms / 1000, tz=NY)
    wd, h = t.weekday(), t.hour                      # Monday = 0
    return not (wd == 5 or (wd == 4 and h >= 18) or (wd == 6 and h < 18))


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
            if not (MARKET_HOURS_ONLY and sym.startswith(("US", "NAS100", "SPX500"))) or market_open(int(t) * 1000):   # crypto stays 24/7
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
    fast = [(p, s) for p, s in asset.get("fast", []) if use_fast and ((asset.get("main") and p in ("mexc", "okx") and tf <= 1440) or tf <= 15 or hl_ok(p, s) or (p in ("capital", "mexc") and tf == 60))]
    for prov, sym in fast + asset["src"]:
        try:
            data = PROVIDERS[prov](sym, tf, n_bars)
            young = asset.get("main") and prov in ("mexc", "okx") and tf >= 1440 and len(data) < 0.6 * n_bars
            if len(data) >= 20 and not young:            # a newly listed contract falls back to longer history
                return data, prov
            err = f"{prov}: only {len(data)} candles"
        except Exception as e:  # noqa: BLE001
            err = f"{prov}: {type(e).__name__} {e}"
        log(f"   ! {asset['name']} via {prov} failed -> {err}")
    return None, err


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


# ───────────────────────────── MMXM MODEL ─────────────────────────────
def _flip(b):
    """mirror a candle, so the sell model can reuse the buy model logic"""
    return (-b[0], -b[2], -b[1], -b[3])


def _pivot(x, i, p, high):
    if i - p < 0 or i + p >= len(x):
        return False
    w = x[i - p:i + p + 1]
    return x[i] == (max(w) if high else min(w))


def htf_pda(htf, htf_tf, t_ms, low, bull):
    """discount (buy) / premium (sell) PD arrays of the higher timeframe tapped by the terminus candle.
    Only higher-timeframe candles already CLOSED when the terminus opened are used (no look-ahead)."""
    if not htf:
        return []
    keys = [k for k in sorted(htf) if bar_end(k, htf_tf) <= t_ms][-200:]
    b = [htf[k] if bull else _flip(htf[k]) for k in keys]
    n = len(b)
    if n < 10:
        return []
    low = low if bull else -low
    H, L, C = [x[1] for x in b], [x[2] for x in b], [x[3] for x in b]
    avg = sum(h - l for h, l in zip(H[-50:], L[-50:])) / len(H[-50:])
    hits = []

    def add(name, lo, hi):
        lo, hi = (lo, hi) if bull else (-hi, -lo)
        hits.append((name, lo, hi))

    for j in range(2, n):
        if L[j] <= H[j - 2]:
            continue
        if min(C[j:]) >= H[j - 2] and H[j - 2] <= low <= L[j]:
            add("FVG", H[j - 2], L[j])
        k = j - 2                                                  # order block = opposing candle before the gap
        if b[k][3] < b[k][0] and min(C[k + 1:]) >= L[k] and L[k] <= low <= H[k]:
            add("OB", L[k], H[k])
    lows = []
    for j in range(2, n - 2):
        if _pivot(L, j, 2, False) and min(L[j + 1:]) >= L[j]:      # still untouched = external liquidity
            lows.append(L[j])
    for x in lows:
        if low < x:
            eq = any(y != x and abs(y - x) <= 0.1 * avg for y in lows)
            add("EQL/EQH" if eq else "old low" if bull else "old high", x, x)
    return hits[-3:]


def mm_model(bars, ts, htf, htf_tf, bull):
    """Market Maker Buy (bull) / Sell model on the closed candles `bars`. None = no model."""
    b = bars if bull else [_flip(x) for x in bars]
    n = len(b)
    p = MM_PIVOT
    w0 = max(0, n - MM_LOOKBACK)
    if n - w0 < 30:
        return None
    O, H, L, C = ([x[k] for x in b] for k in range(4))
    t = min(range(w0, n), key=lambda i: (L[i], -i))                # terminus / smart money reversal
    h = max(range(w0, t + 1), key=lambda i: H[i])                  # original consolidation extreme
    if t - h < 2 * p + 2:
        return None
    och, ocl = H[h], min(L[max(w0, h - MM_OC_LEN):h + 1])
    rng = och - L[t]
    if rng <= 0 or not any(C[i] < ocl for i in range(h + 1, t + 1)):
        return None
    ph = [i for i in range(h + 1, t) if _pivot(H, i, p, True) and H[i] < och]
    if not ph:
        return None
    ret = [i for i in ph if H[i] >= ocl]                           # return to the O.C.
    red = []
    for i in ph:                                                   # re-distributions: lower highs under the O.C.
        if H[i] < ocl and (not red or H[i] < H[red[-1]]):
            red.append(i)
    lrh = H[ph[-1]]                                                # high of the lowest re-distribution
    mss = next((i for i in range(t + 1, n) if C[i] > lrh), None)
    ssl = next((L[i] for i in range(t - 1, w0, -1) if _pivot(L, i, p, False) and L[i] > L[t]), None)

    lrb, reacc = None, []
    for i in range(t + 1, n - p):
        if not _pivot(L, i, p, False) or L[i] <= L[t]:
            continue
        if mss is None or i < mss:
            lrb = lrb if lrb is not None else i
        elif len(reacc) < 2 and (not reacc or (L[i] > L[reacc[-1]] and max(H[reacc[-1]:i]) > max(H[mss:reacc[-1] + 1]))):
            reacc.append(i)
    oc_hit = next((i for i in range(t + 1, n) if H[i] >= och), None)

    zones = []                                                     # up-close candle of each re-distribution high
    for i in ph:
        k = next((k for k in range(i, max(h, i - 5), -1) if C[k] > O[k]), None)
        if k is not None:
            zones.append((L[k], H[k]))
    fvg = None                                                     # latest open gap of the right side
    for j in range(n - 1, t + 1, -1):
        if L[j] > H[j - 2] and min(L[j:]) > H[j - 2]:
            fvg = (H[j - 2], L[j])
            break
    trusted = bool(fvg) and any(fvg[0] <= zh and fvg[1] >= zl for zl, zh in zones)
    irl = None                                                     # nearest internal liquidity (gap) ahead
    for j in range(h + 2, t + 1):
        if H[j] < L[j - 2] and max(C[j:]) < L[j - 2] and L[j - 2] > C[-1]:
            gap = (max(H[j], C[-1]), L[j - 2])
            if irl is None or gap[0] < irl[0]:
                irl = gap

    first = (L[reacc[0]] - L[t]) / rng if reacc else None
    pos = first if first is not None else (max(H[t:]) - L[t]) / rng
    expect = 1 if pos >= 0.5 else 2
    if oc_hit is not None:
        phase = "repriced to O.C."
    elif reacc:
        phase = f"re-{'accumulation' if bull else 'distribution'} {len(reacc)}"
    elif mss is not None:
        phase = "MSS"
    else:
        phase = f"low risk {'buy' if bull else 'sell'}" if lrb is not None else "smart money reversal"

    def px(v):
        return None if v is None else v if bull else -v

    def zn(z):
        return None if z is None else z if bull else (-z[1], -z[0])

    events = {}                                                    # name -> candle index where it became known
    if mss is not None:
        events["MSS"] = mss
    for k, i in enumerate(reacc):
        events[f"re-{'accumulation' if bull else 'distribution'} {k + 1}"] = i + p
    if oc_hit is not None and mss is not None:
        events["reprice to O.C."] = oc_hit
    return {"bull": bull, "t_ts": ts[t], "terminus": px(L[t]), "oc": px(och), "eq": px(L[t] + rng / 2), "ssl": px(ssl),
            "mss_level": px(lrh), "mss": mss is not None, "stages_left": len(red), "return_oc": bool(ret),
            "expect": expect, "phase": phase, "fvg": zn(fvg), "trusted": trusted, "irl": zn(irl),
            "pos": (C[-1] - L[t]) / rng, "pda": htf_pda(htf, htf_tf, ts[t], px(L[t]), bull), "events": events}


def mm_text(m, tf):
    z = lambda a: f"{a[0]:g}–{a[1]:g}"
    bull = m["bull"]
    htf = MM_HTF.get(tf)
    pda = ", ".join(f"{nm} {z((lo, hi))}" if lo != hi else f"{nm} {lo:g}" for nm, lo, hi in m["pda"]) or "none"
    draw = (f"IRL {z(m['irl'])} → " if m["irl"] else "") + f"ERL {m['oc']:g}"
    return (f"{'MMBM' if bull else 'MMSM'} · {m['phase']} · {tf_name(tf)} model\n"
            f"{tf_name(htf) if htf else 'HTF'} PDA: {pda}\n"
            f"Terminus {m['terminus']:g}" + (f" (ERL swept {m['ssl']:g})" if m["ssl"] is not None else "") + "\n"
            f"MSS {m['mss_level']:g} {'✅' if m['mss'] else '⏳'} · draw {draw}\n"
            f"Range position {m['pos']:.0%} · left side stages {m['stages_left']} · right side expect {m['expect']}"
            + (f"\nFVG {z(m['fvg'])}{' (overlaps left side = trusted)' if m['trusted'] else ''}" if m["fvg"] else ""))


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
    smts = {}                                     # (bull, extreme time) -> valid SMT, used by the MMXM stage alerts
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
            smts.pop((e["bull"], e.get("sw_ts")), None)
            if e["tc_key"]:
                cancel(ts, e["tc_key"], f"{e['name']} TCISD", why)
            if whole_smt and e["sent"]:
                cancel(ts, e["key"], e["name"] + " SMT", why)
            if e in entries:
                entries.remove(e)

        def mmxm(e, i):
            """MMXM for the confirming candle i: the 4 steps + PD array info (dealing range, FVG, order block, OTE)"""
            bull, c, o = e["bull"], bars[i][3], bars[i][0]
            out = {"ok": False, "pd": False, "fvg": None, "ob": None, "ote": None, "eq": None}
            if mc_hi is None or mc_lo is None:
                return {**out, "why": "no Q1 defining range"}
            sweep = mp_lo if bull else mp_hi
            swept = sweep is not None and ((sweep < mc_lo) if bull else (sweep > mc_hi))
            prev = [abs(b[3] - b[0]) for b in bars[max(0, i - DISPLACEMENT_BARS):i]]
            disp = bool(prev) and abs(c - o) > sum(prev) / len(prev)
            room = (c < mc_hi) if bull else (c > mc_lo)
            out.update(lo=mc_lo, hi=mc_hi, target=mc_hi if bull else mc_lo, sweep=sweep)
            sw = e["sw"]
            if sweep is not None:                                    # dealing range = sweep -> far side of the Q1 range
                out["eq"] = (sweep + mc_hi) / 2 if bull else (mc_lo + sweep) / 2
                out["pd"] = c < out["eq"] if bull else c > out["eq"]
                ext = max(b[1] for b in bars[sw:i + 1]) if bull else min(b[2] for b in bars[sw:i + 1])
                a, b = (ext - 0.79 * (ext - sweep), ext - 0.62 * (ext - sweep)) if bull else (ext + 0.62 * (sweep - ext), ext + 0.79 * (sweep - ext))
                out["ote"] = (min(a, b), max(a, b))                  # 62-79% retrace of the reversal leg
            for j in range(i, max(sw + 1, 2) - 1, -1):               # latest fair value gap inside the reversal leg
                lo_, hi_ = (bars[j - 2][1], bars[j][2]) if bull else (bars[j][1], bars[j - 2][2])
                if hi_ > lo_:
                    out["fvg"] = (lo_, hi_)
                    break
            for k in range(i, sw - 1, -1):                           # order block = last opposing candle before / at the swing
                if (bars[k][3] < bars[k][0]) if bull else (bars[k][3] > bars[k][0]):
                    out["ob"] = (bars[k][2], bars[k][1])
                    break
            model = mm_model(bars[:i + 1], bar_ts[:i + 1], HTF_DATA.get((set_name, tf)), MM_HTF.get(tf), bull)
            out["model"] = model
            no_pda = MMXM_REQUIRE_HTF_PDA and MM_HTF.get(tf) and not (model and model["pda"])
            why = ("" if swept else f"Q1 range {'low' if bull else 'high'} not swept") or ("" if disp else "no displacement") \
                or ("" if room else "price already past the range") \
                or ("" if out["pd"] or not MMXM_REQUIRE_PD else f"not in {'discount' if bull else 'premium'}") \
                or ("" if out["fvg"] or not MMXM_REQUIRE_FVG else "no FVG in the reversal leg") \
                or ("no HTF PD array at the reversal" if no_pda else "")
            out.update(ok=not why, why=why)
            return out

        def blocked_by(ts, e, i, mm):
            """name of the first noise filter that rejects this confirmation, or None"""
            bull, c = e["bull"], bars[i][3]
            if FILTER_QUARTERS and e["q"] not in ALLOWED_QUARTERS:
                return f"quarter Q{e['q']}"
            if FILTER_MMXM and not mm["ok"]:
                return f"no MMXM: {mm['why']}"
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

        def full_mmxm(e):
            """(stop, target, "") from the MMXM model at the current candle, or (None, None, reason)"""
            m = mm_model(bars, bar_ts, HTF_DATA.get((set_name, tf)), MM_HTF.get(tf), e["bull"])
            why = ("no model" if not m else "no higher-timeframe PD array" if not m["pda"] else "no MSS yet" if not m["mss"]
                   else "already repriced to O.C." if m["phase"] == "repriced to O.C." else "")
            if why:
                return None, None, why
            stop, target, entry = m["terminus"], m["oc"], bars[-1][3]
            if not (stop < entry < target if e["bull"] else target < entry < stop):
                return None, None, "entry outside stop-target range"
            return stop, target, ""

        def record(ts, e, i, why, mm, plan=None):
            rid = f"{e['key']}|{e['sw_ts']}"
            # entry = the latest close at the moment the bot can know about the signal (realistic when it is late)
            entry, stop = bars[-1][3], e["lv"]
            target = e["level"] + (stop - e["level"]) * TARGET_SD
            if plan:
                stop, target = plan
            missed = not (stop < entry < target) if e["bull"] else not (target < entry < stop)
            RECORDS.setdefault(rid, {
                "id": rid, "known_ms": bar_end(ts, tf), "confirm_ms": bar_end(bar_ts[i], tf), "tf": tf, "set": set_name, "asset": names[0], "cycle": cyc,
                "quarter": e["q"], "side": "bull" if e["bull"] else "bear", "status": "filtered" if why else "signal",
                "reason": why or "", "late_candles": len(bars) - 1 - i, "tcisd": f"{e['level']:g}",
                "entry": f"{entry:g}", "stop": f"{stop:g}", "target": f"{target:g}",
                "result": "missed" if missed else "open", "result_ms": "", "mae": "", "max_sd": "",
                "mmxm": "yes" if mm["ok"] else "no", "mm_pd": "yes" if mm["pd"] else "no", "mm_fvg": "yes" if mm["fvg"] else "no", "mm_target": f"{mm['target']:g}" if mm.get("target") is not None else "", "mm_why": mm.get("why", "")})

        def check_tcisd(ts, e, i):
            """confirm on a close through the level, within TCISD_BARS of the swing"""
            if e["level"] is None:
                return
            c = bars[i][3]
            if TCISD_BARS and i - e["sw"] > TCISD_BARS:
                e["level"] = None
            elif (c > e["level"]) if e["bull"] else (c < e["level"]):
                mm = mmxm(e, i)
                why = blocked_by(ts, e, i, mm)   # the first body break decides
                plan = None
                if FULL_MMXM and not why:
                    stop_, target_, why_ = full_mmxm(e)
                    if why_:
                        why = f"full MMXM: {why_}"
                    else:
                        plan = (stop_, target_)
                if LOG_SIGNALS and e["sent"] and bar_end(ts, tf) >= min_event_ms:
                    record(ts, e, i, why, mm, plan)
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
                                 "cycle": cyc, "set": set_name, "title": f"{names[0]} · {e['name']}"}
                    mm_line = ""
                    if plan:
                        rr = abs(plan[1] - bars[-1][3]) / abs(bars[-1][3] - plan[0])
                        mm_line = (f"\n\nFULL MMXM (paper trade)\n{'BUY' if e['bull'] else 'SELL'} near {bars[-1][3]:g}"
                                   f"\nStop {plan[0]:g}\nTarget {plan[1]:g} (O.C.)\nRR {rr:.2f}")
                    elif MMXM_TAG:
                        z = lambda t: f"{t[0]:g}–{t[1]:g}" if t else "—"
                        mm_line = (f"\nMMXM ✅ swept Q1 {'low' if e['bull'] else 'high'} {mm['sweep']:g} · range {mm['lo']:g}–{mm['hi']:g} "
                                   f"· target {mm['target']:g}" if mm["ok"] else f"\nMMXM — {mm['why']}")
                        if mm.get("eq") is not None:
                            mm_line += (f"\n{'Discount' if e['bull'] else 'Premium'} {'✅' if mm['pd'] else '❌'} (dealing EQ {mm['eq']:g}) · "
                                        f"FVG {z(mm['fvg'])} · OB {z(mm['ob'])} · OTE {z(mm['ote'])}")
                        if mm.get("model"):
                            mm_line += "\n" + mm_text(mm["model"], tf)
                    emit(ts, e["tc_key"], f"{icon} {e['name']} SMT + TCISD confirmed (live)\n{e['info']}\n{names[0]} closed through {e['level']:g}{mm_line}",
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
        p_start = mc_hi = mc_lo = mp_hi = mp_lo = None   # MMXM: cycle start, Q1 defining range, extremes after Q1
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
                if q == 0:
                    p_start = ts
                    mc_hi = mc_lo = mp_hi = mp_lo = None

            ref = data[0].get(ts)
            i = None
            if ref:
                bars.append(ref)
                bar_ts.append(ts)
                i = len(bars) - 1
                o, h, l, c = ref
                if need_to:
                    true_open, need_to = o, False
                if q == 0:                                   # Q1: only the last 2/3 counts (DFR)
                    if p_start is not None and ts >= p_start + sec * 1000 / 3:
                        mc_hi = h if mc_hi is None else max(mc_hi, h)
                        mc_lo = l if mc_lo is None else min(mc_lo, l)
                elif mc_hi is not None:                      # after Q1: did price sweep the range?
                    mp_hi = h if mp_hi is None else max(mp_hi, h)
                    mp_lo = l if mp_lo is None else min(mp_lo, l)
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
                if e["sent"]:
                    w_ = wick if hw else body         # which values diverge: wicks or bodies
                    info_ = (f"{typ}\n{split_names(cur[w_], prv[w_], not bull, names)}\n"    # latest reading, same as the chart
                             f"{names[0]} {'below' if bull else 'above'} True Open {true_open:g}")
                    smts[(bull, e["sw_ts"])] = (e["name"], info_, {"wick": w_ in (0, 1), "prv": list(prv[w_]),
                                                                       "cur": list(cur[w_]), "q_start": q_start})
                # the swing candle can confirm too, if its body closes through the level
                if moved:
                    for j in range(e["sw"], i + 1):
                        check_tcisd(ts, e, j)
            hist.append((bar_end(ts, tf), {e["bull"] for e in entries if e["sent"]}))
        # MMXM stage alerts: only models that started at a HTF PD array, only fresh events
        if SEND_MMXM_STAGES and bars:
            for bull in (True, False):
                if not (SEND_BULLISH if bull else SEND_BEARISH):
                    continue
                m = mm_model(bars, bar_ts, HTF_DATA.get((set_name, tf)), MM_HTF.get(tf), bull)
                if not m or not m["pda"]:
                    continue
                near = [(abs(t - m["t_ts"]), v) for (b_, t), v in smts.items()
                        if b_ == bull and abs(t - m["t_ts"]) <= SMT_NEAR_BARS * tf * 60_000]
                if COMBINE_SMT and not near:
                    log(f"   MMXM {set_name} {tf_name(tf)} {'MMBM' if bull else 'MMSM'}: no SMT at the reversal, not sent")
                    continue
                smt = min(near)[1] if near else None
                smt_line = f"\nSMT ✅ {smt[0]} · {smt[1]}" if smt else ""
                pic = None
                if SEND_CHART and smt:
                    pic = mm_chart_data(data, names, bars, bar_ts, m, smt[2], tf,
                                        f"{set_name} · {'MMBM' if bull else 'MMSM'} + {smt[0]} SMT")
                for name, j in m["events"].items():
                    if len(bars) - 1 - j > MAX_ALERT_DELAY_CANDLES:
                        continue
                    events.append({"ts": bar_ts[j], "key": f"{set_name}|{tf}|mm|{bull}|{m['t_ts']}|{name}",
                                   "parent": None, "chart": pic,
                                   "text": f"{'🔵' if bull else '🟠'} {'SMT + ' if smt else ''}MMXM {name} · {set_name} {names[0]}\n{mm_text(m, tf)}{mm_plan(m)}{smt_line}"})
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
    crypto = [p for p, s in asset.get("fast", []) if p in ("hyperliquid", "mexc", "okx") and not s.startswith("xyz:")]
    if ctf == 240 and crypto:
        if crypto[0] == "hyperliquid":
            base, kind, mult = 240, None, 1      # native 4H candles (00:00 UTC), same as the TradingView chart
        else:
            base, kind, mult = 60, "4hu", 4      # MEXC: build the same 00:00 UTC 4H candles from 1H
    # Quad (monthly) needs years of history, more than Hyperliquid has for the indices: Yahoo only
    d, src = fetch_cached(asset, n_bars * mult + 10, base, use_fast=ctf != 43200)
    if d is None:
        return None, src
    return (resample(d, kind) if kind else d), src


def chart_needs_fetch(c):
    """True when the analysis candles of the alert cannot be drawn as they are (other candle size or too few candles)"""
    return CHART_TF.get(c["cycle"], c["tf"]) != c["tf"] or len(c["bars"]) < CHART_BARS.get(c["cycle"], 80)


def chart_view(c, cache, need):
    """pick the candles to draw: the chart candle size of the cycle (fallback: the analysis candles of the alert)"""
    ctf = CHART_TF.get(c["cycle"], c["tf"])
    if not chart_needs_fetch(c):
        return c["bars"], c["ts"], c["tf"]
    key = (c["set"], ctf)
    if key not in cache:
        cache[key] = get_candles(SETS[c["set"]][0], ctf, need[key])
        log(f"   chart {c['set']} {CHART_TF_NAME.get(ctf, ctf)}: " + (f"{len(cache[key][0])} candles via {cache[key][1]}" if cache[key][0] else f"failed ({cache[key][1]})"))
    data = cache[key][0]
    if data:
        keys = [k for k in sorted(data) if k <= c["t_conf"]][-CHART_BARS.get(c["cycle"], 80):]
        if len(keys) >= 10:
            return [data[k] for k in keys], keys, ctf
    log("   chart: using the analysis candles instead (chart candles not available)")
    return c["bars"], c["ts"], c["tf"]


def render_chart(c):
    """candlestick PNG (bytes) of the reference asset: True Open, SMT extreme, TCISD level, swing + confirmation candle"""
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
        bars, ts, n = c["bars"], c["ts"], len(c["bars"])
        bull = c["bull"]

        def idx_at(t):                      # chart candle that contains time t
            return max(0, max((k for k in range(n) if ts[k] <= t), default=0))
        sw = idx_at(c["sw_ts"])
        bg, fg, grid, up, dn = "#131722", "#d1d4dc", "#2a2e39", "#26a69a", "#ef5350"
        fig, ax = plt.subplots(figsize=(11, 5.6), dpi=110)
        fig.patch.set_facecolor(bg)
        ax.set_facecolor(bg)

        ys = [b[1] for b in bars] + [b[2] for b in bars]
        for v in (c["lv"], c["tcisd"], c["true_open"]):
            if v is not None:
                ys.append(v)
        lo, hi = min(ys), max(ys)
        sd = []                              # (level, price); levels far outside the candles are left out
        if SHOW_SD and c["tcisd"] is not None and c["lv"] != c["tcisd"]:
            span = hi - lo
            for k in SD_LEVELS:
                y = c["tcisd"] + (c["lv"] - c["tcisd"]) * k
                if lo - span <= y <= hi + span:
                    sd.append((k, y))
            ys += [y for _, y in sd]
            lo, hi = min(ys), max(ys)
        pad = (hi - lo) * 0.08 or 1.0
        min_body = (hi - lo) * 0.002

        for k, (o, h, l, cl) in enumerate(bars):
            col = up if cl >= o else dn
            ax.vlines(k, l, h, color=col, linewidth=1)
            ax.add_patch(Rectangle((k - 0.32, min(o, cl)), 0.64, max(abs(cl - o), min_body), color=col, linewidth=0))

        def hline(y, color, label, x0=0, style="--"):
            if y is None:
                return
            ax.hlines(y, x0, n - 1, colors=color, linestyles=style, linewidth=1.2)
            ax.text(n - 0.4, y, f" {label} {y:g}", color=color, va="center", ha="left", fontsize=8)

        if c["q_start"] is not None and ts and c["q_start"] >= ts[0]:
            q_ix = idx_at(c["q_start"])
            ax.axvline(q_ix, color="#787b86", linestyle=":", linewidth=1)
            ax.text(q_ix, hi + pad * 0.85, " quarter start", color="#787b86", fontsize=8, va="top")
        hline(c["true_open"], "#f5c542", "True Open")
        hline(c["lv"], "#2ecc71" if bull else "#ff5252", "SMT low" if bull else "SMT high", sw)
        hline(c["tcisd"], "#ff9800", "TCISD", max(0, sw - 1), style="-")

        if sd:                               # SD column in the right margin
            x1 = n + 0.22 * n
            x2 = x1 + max(3.0, 0.05 * n)
            sy = [y for _, y in sd]
            ax.add_patch(Rectangle((x1, min(sy)), x2 - x1, max(sy) - min(sy), facecolor="#787b86", alpha=0.18, linewidth=0))
            for k, y in sd:
                ax.hlines(y, x1, x2, colors="#9598a1", linewidth=1)
                ax.text(x2 + 0.3, y, f"{k:g}  {y:g}", color="#9598a1", va="center", ha="left", fontsize=7)
            ax.text(x1, max(sy) + pad * 0.25, "SD from TCISD", color="#9598a1", fontsize=7, ha="left", va="bottom")

        if sw < n - 1:
            if bull:
                ax.plot(sw, bars[sw][2] - pad * 0.3, marker="^", color="#2ecc71", markersize=9)
            else:
                ax.plot(sw, bars[sw][1] + pad * 0.3, marker="v", color="#ff5252", markersize=9)
        ax.plot(n - 1, bars[-1][3], marker="o", markersize=9, markerfacecolor="none", markeredgecolor="#ffffff")

        ax.set_xlim(-1, n + (max(18, n * 0.6) if sd else max(8, n * 0.22)))
        ax.set_ylim(lo - pad, hi + pad)
        step = max(1, n // 8)
        idx = list(range(0, n, step))
        fmt = "%Y-%m" if c["tf"] >= 43200 else "%y-%m-%d" if c["tf"] >= 10080 else "%m-%d" if c["tf"] >= 1440 else "%m-%d %H:%M"
        ax.set_xticks(idx)
        ax.set_xticklabels([datetime.fromtimestamp(ts[k] / 1000, tz=NY).strftime(fmt) for k in idx], rotation=30, ha="right")
        ax.tick_params(colors=fg, labelsize=8)
        ax.grid(color=grid, linewidth=0.5)
        for sp in ax.spines.values():
            sp.set_color(grid)
        ax.set_title(f"{c['title']} · {CHART_TF_NAME.get(c['tf'], str(c['tf']) + 'm')} chart (NY time)", color=fg, fontsize=11, loc="left")
        buf = io.BytesIO()
        fig.savefig(buf, format="png", facecolor=bg, bbox_inches="tight")
        plt.close(fig)
        return buf.getvalue()
    except Exception as e:  # noqa: BLE001
        log("chart error:", type(e).__name__, e)
        return None


def demo_chart():
    """fake chart, only used by --test to check that the picture works"""
    rnd = random.Random(7)
    price, bars, ts = 100.0, [], []
    t0 = int(time.time() * 1000) // 300_000 * 300_000 - 60 * 300_000
    for k in range(60):
        o = price
        cl = o + rnd.uniform(-0.6, 0.6) + (0.08 if k < 35 else -0.3)
        h = max(o, cl) + rnd.uniform(0.05, 0.4)
        l = min(o, cl) - rnd.uniform(0.05, 0.4)
        bars.append((o, h, l, cl))
        ts.append(t0 + k * 300_000)
        price = cl
    sw = max(range(len(bars)), key=lambda k: bars[k][1])
    return {"bars": bars, "ts": ts, "tf": 5, "sw_ts": ts[sw], "t_conf": ts[-1], "lv": bars[sw][1], "tcisd": bars[sw][0],
            "true_open": bars[10][0], "q_start": ts[8], "bull": False, "cycle": "Session", "set": "Set 2",
            "title": "DEMO (not a real alert) · NDX"}


def mm_entry(m):
    """planned entry = first touch of the latest right-side FVG, invalidation = the reversal extreme.
    None when there is no gap, the model is complete, or the gap is not between invalidation and target."""
    if not m["fvg"] or m["phase"] == "repriced to O.C.":
        return None
    entry = m["fvg"][1] if m["bull"] else m["fvg"][0]
    sl, tp = m["terminus"], m["oc"]
    return entry if (sl < entry < tp if m["bull"] else tp < entry < sl) else None


def mm_plan(m):
    e = mm_entry(m)
    if e is None:
        return f"\nEntry — no valid zone · Invalidation {m['terminus']:g}"
    rr = abs(m["oc"] - e) / abs(e - m["terminus"])
    return (f"\nEntry (FVG limit) {e:g} · Invalidation: close {'below' if m['bull'] else 'above'} {m['terminus']:g}"
            f" · Target {m['oc']:g} · RR {rr:.1f}")


def mm_chart_data(data, names, bars, bar_ts, m, smt, tf, title):
    """everything render_mm_chart needs: the two SMT points of every asset + the candles around the model"""
    bull, q_start = m["bull"], smt["q_start"]

    def val(k):                                  # the number the divergence was measured on
        o, h, l, c = k
        if smt["wick"]:
            return l if bull else h
        return min(o, c) if bull else max(o, c)

    points = []
    for d, pv, cv in zip(data, smt["prv"], smt["cur"]):
        a_ = max((t for t, k in d.items() if t < q_start and val(k) == pv), default=None)
        b_ = max((t for t, k in d.items() if t >= q_start and val(k) == cv), default=None)
        points.append(((a_, pv), (b_, cv)))
    t_ix = bar_ts.index(m["t_ts"])
    first = min([t_ix - 50] + [bisect.bisect_left(bar_ts, a[0]) - 5 for a, _ in points if a[0] is not None])
    first = max(0, first, len(bars) - 220)
    return {"kind": "mm", "ts": bar_ts[first:], "bars": [[d.get(t) for t in bar_ts[first:]] for d in data],
            "names": names, "points": points, "m": m, "tf": tf, "title": title}


def render_mm_chart(c):
    """PNG: asset 1 with the MMXM levels, the other assets below; the yellow line on each one is the SMT"""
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
        ts, m, n = c["ts"], c["m"], len(c["ts"])
        rows = len(c["names"])
        bg, fg, grid, up, dn = "#131722", "#d1d4dc", "#2a2e39", "#26a69a", "#ef5350"
        fig, axes = plt.subplots(rows, 1, figsize=(11, 5.6 + 2.6 * (rows - 1)), dpi=110, sharex=True,
                                 gridspec_kw={"height_ratios": [2.3] + [1] * (rows - 1)})
        axes = [axes] if rows == 1 else list(axes)
        fig.patch.set_facecolor(bg)
        ix = {t: k for k, t in enumerate(ts)}
        for a, (ax, name) in enumerate(zip(axes, c["names"])):
            ax.set_facecolor(bg)
            for k, b in enumerate(c["bars"][a]):
                if b is None:
                    continue
                o, h, l, cl = b
                col = up if cl >= o else dn
                ax.vlines(k, l, h, color=col, linewidth=0.9)
                ax.add_patch(Rectangle((k - 0.32, min(o, cl)), 0.64, abs(cl - o) or (h - l) * 0.03, color=col, linewidth=0))
            (ta, va), (tb, vb) = c["points"][a]
            if ta in ix and tb in ix:
                ax.plot([ix[ta], ix[tb]], [va, vb], color="#f5c542", linewidth=1.8, marker="o", markersize=4)
                swept = vb < va if m["bull"] else vb > va
                ax.annotate("swept" if swept else "held", (ix[tb], vb), color="#f5c542", fontsize=9,
                            xytext=(0, -13 if m["bull"] else 7), textcoords="offset points", ha="center")
            ax.set_title(f"{c['title']} · {tf_name(c['tf'])} (NY time)" if a == 0 else name, color=fg, fontsize=10, loc="left")
            ax.tick_params(colors=fg, labelsize=8)
            ax.grid(color=grid, linewidth=0.5)
            ax.margins(y=0.1)
            for sp in ax.spines.values():
                sp.set_color(grid)

        ax = axes[0]
        labels = c.get("labels") or ("Target (O.C.)", "MSS", "Invalidation")
        entry = m["entry"] if "labels" in c else mm_entry(m)
        levels = [(m["oc"], "#b388ff", labels[0], "--"), (m["mss_level"], "#ff9800", labels[1], ":"),
                  (m["terminus"], "#ff5252", labels[2], "-")]
        if "far" in m:
            levels.append((m["far"], "#b388ff", f"Target {SWEEP_SD_FAR:g}", ":"))
        if entry is not None:
            levels.append((entry, "#ffffff", "Entry", "-"))
        ys = [v for b in c["bars"][0] if b for v in (b[1], b[2])] + [lv[0] for lv in levels]
        gap, last = (max(ys) - min(ys)) * 0.035, None
        for y, col, label, style in sorted(levels, key=lambda lv: lv[0]):
            ax.axhline(y, color=col, linestyle=style, linewidth=1.1)
            last = y if last is None else max(y, last + gap)          # keep the labels from overlapping
            ax.text(n + max(6, n * 0.05) + 1, last, f"{label} {y:g}", color=col, fontsize=8, va="center",
                    bbox={"facecolor": bg, "edgecolor": "none", "pad": 1})
        if entry is not None:                                          # risk (red) and reward (green) boxes
            for y, col in ((m["terminus"], "#ff5252"), (m["oc"], "#26a69a")):
                ax.add_patch(Rectangle((n - 0.5, min(entry, y)), max(6, n * 0.05), abs(y - entry), color=col, alpha=0.25, linewidth=0))
        if m["fvg"]:
            lo, hi = m["fvg"]
            x0 = max(0, ix.get(m["t_ts"], 0))
            ax.add_patch(Rectangle((x0, lo), n - x0, hi - lo, color="#2962ff", alpha=0.22, linewidth=0))
            ax.text(x0 + 1, hi, "FVG", color="#82b1ff", fontsize=8, va="bottom")
        ax.set_xlim(-1, n + max(30, n * 0.3))
        step = max(1, n // 8)
        axes[-1].set_xticks(range(0, n, step))
        axes[-1].set_xticklabels([datetime.fromtimestamp(ts[k] / 1000, tz=NY).strftime("%m-%d %H:%M")
                                  for k in range(0, n, step)], rotation=30, ha="right")
        fig.tight_layout()
        buf = io.BytesIO()
        fig.savefig(buf, format="png", facecolor=bg, bbox_inches="tight")
        plt.close(fig)
        return buf.getvalue()
    except Exception as e:  # noqa: BLE001
        log("chart error:", type(e).__name__, e)
        return None


# ───────────────────────────── SIGNAL LOG ─────────────────────────────
CSV_FIELDS = ["id", "time_ny", "known_ms", "confirm_ms", "tf", "set", "asset", "cycle", "quarter", "side", "status", "reason",
              "late_candles", "tcisd", "entry", "stop", "target", "result", "result_ms", "mae", "max_sd", "mmxm", "mm_pd", "mm_fvg", "mm_target", "mm_why"]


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
        w = csv.DictWriter(f, fieldnames=CSV_FIELDS)
        w.writeheader()
        for r in sorted(rows.values(), key=lambda r: int(r["known_ms"])):
            r["time_ny"] = datetime.fromtimestamp(int(r["known_ms"]) / 1000, tz=NY).strftime("%Y-%m-%d %H:%M")
            w.writerow(r)


# ───────────────────────────── 6H SWEEP STRATEGY ─────────────────────────────
#   6H candles start at 18:00, 00:00, 06:00, 12:00 New York.
#   sweep   = at least one asset of the set (not all) trades beyond the previous 6H high (sell) / low (buy)
#   trigger = first 15m close through the TCISD level or the MSS level
#   stop    = extreme of the sweep on the traded (first) asset
#   target  = SD projection from the swing to the trigger level (-3.5, -4 also shown)
SWEEP_TRIGGER = "first"          # "first" (TCISD or MSS, whichever closes first), "tcisd" or "mss"
SWEEP_SD = -3.5                  # target used to score the result
SWEEP_SD_FAR = -4.0              # second target shown in the alert
SWEEP_CONFIRM_BARS = 10          # max 15m candles from the swing to the trigger
MSS_PIVOT = 2                    # candles on each side of the swing that the MSS has to break
MSS_SEARCH = 20                  # how far before the sweep swing to look for it


def block_key(ts):
    t = datetime.fromtimestamp(ts / 1000 + 21600, tz=NY)     # shifted so that 18:00 NY = 00:00
    return f"{t:%Y%m%d}-{t.hour // 6}"


def mss_level(bars, sw, bull):
    """last swing high (buy) / swing low (sell) before the sweep extreme"""
    col = 1 if bull else 2
    for j in range(sw - MSS_PIVOT, max(MSS_PIVOT, sw - MSS_SEARCH) - 1, -1):
        v = bars[j][col]
        side = [bars[k][col] for k in range(j - MSS_PIVOT, j + MSS_PIVOT + 1) if k != j]
        if j + MSS_PIVOT <= sw and (v > max(side) if bull else v < min(side)):
            return v
    return None


def sweep6h(names, data, now_ms, trigger=None, tf=15):
    """all signals in the candles of `data` (closed candles only), at most one per 6H block and side"""
    trigger = trigger or SWEEP_TRIGGER
    ref = data[0]
    ts = [t for t in sorted(ref) if bar_end(t, tf) <= now_ms]
    bars = [ref[t] for t in ts]
    keys = [block_key(t) for t in ts]
    hl, run = [], []                         # per asset: block -> [high, low] and the running (times, highs, lows)
    for d in data:
        m, rm = {}, {}
        for t in sorted(d):
            if bar_end(t, tf) > now_ms:
                continue
            c, k = d[t], block_key(t)
            x = m.setdefault(k, [c[1], c[2]])
            x[0], x[1] = max(x[0], c[1]), min(x[1], c[2])
            times, highs, lows = rm.setdefault(k, ([], [], []))
            times.append(t)
            highs.append(x[0])
            lows.append(x[1])
        hl.append(m)
        run.append(rm)
    blocks = {}
    for i, k in enumerate(keys):
        blocks.setdefault(k, []).append(i)
    order = list(blocks)
    out = []
    for n in range(2, len(order)):           # the very first block may be incomplete
        key, prev = order[n], order[n - 1]
        first, last = blocks[key][0], blocks[key][-1]
        if any(prev not in m for m in hl):
            continue
        for bull in (False, True):
            col = 2 if bull else 1
            beyond = (lambda v, lv: v < lv) if bull else (lambda v, lv: v > lv)
            sw = None
            for i in range(first, min(len(ts), last + 1 + SWEEP_CONFIRM_BARS)):
                v = bars[i][col]
                if i <= last:
                    if sw is None or beyond(v, bars[sw][col]):
                        sw = i
                elif beyond(v, bars[sw][col]):
                    break                    # the swing was taken out after its block ended
                if i - sw > SWEEP_CONFIRM_BARS:
                    continue
                upto = ts[min(i, last)]
                swept = []
                for name, m, rm in zip(names, hl, run):
                    times, highs, lows = rm.get(key, ([], [], []))
                    j = bisect.bisect_right(times, upto) - 1
                    if j >= 0 and beyond((lows if bull else highs)[j], m[prev][1 if bull else 0]):
                        swept.append(name)
                if not swept or len(swept) == len(names):
                    continue
                c = bars[i][3]
                hit = []
                if trigger in ("first", "tcisd"):
                    lv = tcisd_level(bars, sw, bull)
                    if lv is not None and (c > lv if bull else c < lv):
                        hit.append(("TCISD", lv))
                if trigger in ("first", "mss"):
                    lv = mss_level(bars, sw, bull)
                    if lv is not None and (c > lv if bull else c < lv):
                        hit.append(("MSS", lv))
                if not hit:
                    continue
                kind, level = hit[0]
                out.append({"block": key, "bull": bull, "i": i, "ts": ts[i], "kind": kind, "level": level,
                            "stop": bars[sw][col], "sw": sw, "sw_ts": ts[sw], "block_start": ts[first],
                            "swept": swept, "held": [x for x in names if x not in swept], "entry": c,
                            "bars": bars, "times": ts})
                break
    return sorted(out, key=lambda x: x["ts"])


def sweep_record(set_name, asset, x, sd, tf=15):
    """a signals.csv row, or None when the entry is already beyond the stop or the target"""
    stop, level, entry, bull = x["stop"], x["level"], x["entry"], x["bull"]
    target = level + (stop - level) * sd
    if not (stop < entry < target if bull else target < entry < stop):
        return None
    end = bar_end(x["ts"], tf)
    side = "bull" if bull else "bear"
    return {"id": f"{set_name}|6H|{side}|{x['block']}", "known_ms": end, "confirm_ms": end, "tf": tf, "set": set_name,
            "asset": asset, "cycle": "6H sweep", "quarter": int(x["block"][-1]) + 1, "side": side,
            "status": "signal", "reason": x["kind"], "late_candles": 0, "tcisd": f"{level:g}", "entry": f"{entry:g}",
            "stop": f"{stop:g}", "target": f"{target:g}", "result": "open", "result_ms": "", "mae": "", "max_sd": ""}


def sweep_chart_data(set_name, names, data, x, target, far):
    """three-panel chart: per asset the line from the previous 6H high/low to the current one (swept / held)"""
    times, bull, col = x["times"], x["bull"], 2 if x["bull"] else 1
    start = times.index(x["block_start"])
    prev = block_key(times[start - 1])
    pick = min if bull else max
    points = []
    for d in data:
        a = pick((t for t in d if block_key(t) == prev), key=lambda t: d[t][col])
        b = pick((t for t in d if block_key(t) == x["block"] and t <= x["ts"]), key=lambda t: d[t][col])
        points.append(((a, d[a][col]), (b, d[b][col])))
    first = max(0, x["i"] - 219, min([x["i"] - 79] + [bisect.bisect_left(times, p[0][0]) - 5 for p in points]))
    ts = times[first:x["i"] + 1]
    m = {"bull": bull, "oc": target, "mss_level": x["level"], "terminus": x["stop"], "fvg": None,
         "t_ts": x["sw_ts"], "entry": x["entry"], "far": far}
    return {"kind": "mm", "ts": ts, "bars": [[d.get(t) for t in ts] for d in data], "names": names, "points": points,
            "m": m, "tf": 15, "title": f"{set_name} · {names[0]} · {'BUY' if bull else 'SELL'} 6H sweep {x['kind']}",
            "labels": (f"Target {SWEEP_SD:g}", x["kind"], "Stop")}


def sweep_events(set_name, names, data, now_ms, lookback):
    events = []
    for x in sweep6h(names, data, now_ms):
        if bar_end(x["ts"], 15) < now_ms - lookback * 60_000:
            continue
        r = sweep_record(set_name, names[0], x, SWEEP_SD)
        if r is None:
            continue
        if LOG_SIGNALS:
            RECORDS.setdefault(r["id"], r)
        bull, i = x["bull"], x["i"]
        far = x["level"] + (x["stop"] - x["level"]) * SWEEP_SD_FAR
        risk = abs(x["entry"] - x["stop"])
        text = (f"{'🟩 BUY' if bull else '🟥 SELL'} {names[0]} · 6H {'low' if bull else 'high'} sweep + 15m {x['kind']}\n"
                f"Swept: {', '.join(x['swept'])}\nHeld: {', '.join(x['held'])}\n\n"
                f"Entry near {x['entry']:g}\nStop {x['stop']:g}\n"
                f"Target {SWEEP_SD:g} SD: {float(r['target']):g} (RR {abs(float(r['target']) - x['entry']) / risk:.2f})\n"
                f"Target {SWEEP_SD_FAR:g} SD: {far:g} (RR {abs(far - x['entry']) / risk:.2f})\n\n{set_name} (paper trade)")
        chart = sweep_chart_data(set_name, names, data, x, float(r["target"]), far) if SEND_CHART else None
        events.append({"ts": x["ts"], "key": f"{set_name}|6H|{'bull' if bull else 'bear'}|tc|{x['block']}",
                       "parent": None, "chart": chart, "text": text})
    return events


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
    groups = {15: ["Day"]}                        # the 6H sweep strategy only needs 15m candles
    errors = []
    for tf, cycles in groups.items():
        days = max(HIST_DAYS[c] for c in cycles) + 1
        n_bars = max(400, min(int(days * 1440 / tf), 20000))   # the MMXM model looks back 200 candles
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
            htf = None
            if htf:
                HTF_DATA[(set_name, tf)], src = get_candles(assets[0], htf, 210)
                if HTF_DATA[(set_name, tf)] is None:
                    log(f"   {set_name} {tf_name(htf)} PD array data failed: {src}")
            new_events += sweep_events(set_name, [a["name"] for a in assets], data, now_ms, lookback)

    # unsent events only, oldest first
    fresh = sorted([e for e in new_events if e["key"] not in state["sent"]], key=lambda e: e["ts"])
    # alert only on TCISD confirmation; skip one whose SMT died on that very candle
    died = {(e["parent"], e["ts"]) for e in fresh if e["parent"]}
    fresh = [e for e in fresh if e["parent"] is None and "|tc|" in e["key"] and (e["key"], e["ts"]) not in died]
    stages = {e["key"]: e for e in new_events if "|mm|" in e["key"] and e["key"] not in state["sent"]}
    fresh += sorted(stages.values(), key=lambda e: e["ts"])
    log(f"events in window: {len(new_events)} | new: {len(fresh)}")

    if fresh:
        stamp = datetime.fromtimestamp(now_ms / 1000, tz=NY).strftime("%Y-%m-%d %H:%M")
        # how many chart candles each (set, candle size) needs, including the age of the alert
        need, cache = {}, {}
        for e in fresh:
            c = e.get("chart")
            ctf = CHART_TF.get(c["cycle"], c["tf"]) if c and c.get("kind") != "mm" else None
            if SEND_CHART and c and c.get("kind") != "mm" and chart_needs_fetch(c):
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
                       else f"stale: confirmed {delay:.1f} candles ago" if delay > MAX_ALERT_DELAY_CANDLES else "")
                if why:
                    log(f"   not sent {r['set']} {r['asset']} {r['cycle']} {r['side']}: {why}")
                    r.update(status="stale", reason=why, result="skipped")
                    alerted[rid] = r
                    if not dry:
                        state["sent"][e["key"]] = now_ms         # do not retry it every run
                    continue
            text = e["text"] + f"\n\n{stamp} NY"
            png = None
            if SEND_CHART and e.get("chart") and e["chart"].get("kind") == "mm":
                png = render_mm_chart(e["chart"])
            elif SEND_CHART and e.get("chart"):
                b_, t_, tf_ = chart_view(e["chart"], cache, need)
                png = render_chart({**e["chart"], "bars": b_, "ts": t_, "tf": tf_})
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











































































































































