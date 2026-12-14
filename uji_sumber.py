#!/usr/bin/env python3
"""Uji sumber data perpetual: bisa diakses atau tidak, dan seberapa baru candle 5m-nya.
Tidak butuh API key, tidak mengirim apa pun ke Telegram."""
import json, time, urllib.request

TF = 300  # detik

def get(url, body=None):
    req = urllib.request.Request(url, data=json.dumps(body).encode() if body else None,
                                 headers={"User-Agent": "Mozilla/5.0", "Content-Type": "application/json"})
    with urllib.request.urlopen(req, timeout=20) as r:
        return json.load(r)

# setiap fungsi mengembalikan [(waktu_buka_detik, high, low, close), ...]
def hyperliquid(sym):
    now = int(time.time())
    d = get("https://api.hyperliquid.xyz/info", {"type": "candleSnapshot", "req": {
        "coin": sym, "interval": "5m", "startTime": (now - 24 * TF) * 1000, "endTime": now * 1000}})
    return [(x["t"] // 1000, float(x["h"]), float(x["l"]), float(x["c"])) for x in d]

def gate(sym):
    d = get(f"https://api.gateio.ws/api/v4/futures/usdt/candlesticks?contract={sym}&interval=5m&limit=24")
    return [(int(x["t"]), float(x["h"]), float(x["l"]), float(x["c"])) for x in d]

def mexc(sym):
    now = int(time.time())
    d = get(f"https://contract.mexc.com/api/v1/contract/kline/{sym}?interval=Min5&start={now - 24 * TF}&end={now}")["data"]
    return [(int(t), float(h), float(l), float(c)) for t, h, l, c in zip(d["time"], d["high"], d["low"], d["close"])]

TESTS = [
    ("NDX", hyperliquid, "xyz:XYZ100"), ("SPX", hyperliquid, "xyz:SP500"),
    ("XAU", hyperliquid, "xyz:GOLD"), ("XAG", hyperliquid, "xyz:SILVER"), ("XPT", hyperliquid, "xyz:PLATINUM"),
    ("DJI", gate, "US30_USDT"), ("DJI", mexc, "US30_USDT"),
    ("NDX", gate, "NAS100_USDT"), ("SPX", gate, "SPX500_USDT"),
    ("XAU", gate, "XAU_USDT"), ("XAG", gate, "XAG_USDT"), ("XPT", gate, "XPT_USDT"),
]

print("aset | sumber | simbol | hasil")
for asset, fn, sym in TESTS:
    try:
        now = time.time()
        rows = sorted(r for r in fn(sym) if r[0] + TF <= now)   # hanya candle yang sudah close
        if not rows:
            raise ValueError("tidak ada candle")
        age = (now - (rows[-1][0] + TF)) / 60
        flat = sum(1 for r in rows if r[1] == r[2])
        res = f"OK · {len(rows)} candle · close terakhir {age:.1f} menit lalu · harga {rows[-1][3]:g} · candle datar {flat}"
    except Exception as e:
        res = f"GAGAL · {type(e).__name__}: {e}"[:150]
    print(f"{asset} | {fn.__name__} | {sym} | {res}", flush=True)
