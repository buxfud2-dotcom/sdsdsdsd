#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
OKX Global SWAP public-market-data panel · Supply & Demand PAPER research.

Two independent PAPER engines are active: Supply/Demand and Liquidity Sweep + MSS + IFVG retest.
Main signal timeframes: 1H, 4H and 1D. 30m may add an auxiliary confirmation
marker to a candidate but cannot create or block a signal. Nothing below 30m
is fetched or analysed by the strategy.

Entry priority:
1) Supply & Demand engine: volume-confirmed BOS, primary S/D retest, then fresh post-break FVG/OB fallback.
2) Separate Liquidity IFVG engine: sweep -> MSS/displacement -> inverted opposing FVG -> first retest.
FVG/OB/IFVG presence alone never creates a trade; a retest and directional confirmation are required.

Paper only. Public OKX SWAP market data only. No private API or order submission.
The profile is experimental; no profitability claim is made.

Run: python PRO_BOT_SUPPLY_DEMAND_IFVG_1H_4H_1D_v3.py
Requirements: Python 3.10+ standard library; Lightweight Charts is loaded by CDN.
"""

PRO_BOT_BUILD = "PRO-BOT-SUPPLY-DEMAND-PLUS-LIQUIDITY-IFVG-PAPER-V3.2-IFVG-ACIK-BURST3"

import base64
import bisect
import hashlib
import json
import logging
import math
import os
import random
import socket
import ssl
import shutil
import struct
import threading
import sys
import types
import zlib
import time
import urllib.error
import urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlparse

PORT = 8767
BASE_DIR = os.path.dirname(os.path.abspath(__file__))
HISTORY_FILE = os.path.join(BASE_DIR, "supply_demand_paper_gecmisi_v3.json")
LEARN_FILE = os.path.join(BASE_DIR, "supply_demand_ogrenme_ozeti_v3.json")
UI_STATE_FILE = os.path.join(BASE_DIR, "supply_demand_panel_durumu_v3.json")
CANDIDATE_LOG_FILE = os.path.join(BASE_DIR, "supply_demand_candidate_log_v3.jsonl")
CANDIDATE_LOG_LOCK = threading.Lock()

# Original V5.2 host/path retained. Port 8443 was retired by OKX on 2026-10-31;
# wss:// therefore uses the supported default TLS port 443 (do not restore :8443).
OKX_WS_URL = "wss://ws.okx.com/ws/v5/public"
OKX_WS_BIZ_URL = "wss://ws.okx.com/ws/v5/business"   # mum (candle) kanallari burada
SCAN_INTERVAL_SEC = 30
PRICE_POLL_SEC = 2.0
MAX_WORKERS = 16
CANDLE_LIMIT = 500  # Restored from original V5.2 live candle depth.
CI_BOOTSTRAP_SAMPLES = 500
CI_MIN_SAMPLE = 30
LAST_DISCOVERY_STATS = {"total": 0, "eligible": 0, "excluded": 0, "invalid": 0, "stale": 0,
                        "instrument_metadata_ok": False, "using_fallback": False, "error": None}
SOFT_STALE_CRYPTO_SEC = 30.0
PRICE_FRESHNESS_SEC = 45.0       # İşlem girişinde LAST fiyatı daha sıkı tazelik kontrolü
MAX_TICKER_AGE_SEC = 180.0      # Evren keşfi; bayat ticker yüzünden aktif sözleşmeyi hemen silme
STABLE_BASES = set()

# ------------------- PRO BOT SUPPLY & DEMAND · ACTIVE PAPER -------------------
STRATEGY_MODE = "PRO_SUPPLY_DEMAND_AND_LIQUIDITY_IFVG_ACTIVE_PAPER_V3"
ALL_SCAN_TFS = ("1H", "4H", "1D")
AUX_CONFIRM_TF = "30m"  # Yalnızca yardımcı teyit/grafik; bağımsız sinyal üretmez.
ACTIVE_STRATEGY_IDS = ("SUPPLY_DEMAND", "LIQUIDITY_IFVG")
STRATEGY_LABELS = {"SUPPLY_DEMAND": "Supply & Demand · Market Structure",
                    "LIQUIDITY_IFVG": "Liquidity Sweep · MSS · IFVG Retest"}
TRACKED_IDS = ACTIVE_STRATEGY_IDS
MAIN_CONCEPTS = ACTIVE_STRATEGY_IDS
GROUP_LABELS = dict(STRATEGY_LABELS)
GROUP_CODES = ACTIVE_STRATEGY_IDS
GROUP_SIGNAL_CODES = ACTIVE_STRATEGY_IDS
GROUP_LAYER_CODES = ()
GROUP_SHORT = {"SUPPLY_DEMAND": "S&D", "LIQUIDITY_IFVG": "SWEEP/IFVG"}
GROUP_DEFS = {"SUPPLY_DEMAND": ("volume-confirmed body-close BOS", "Supply/Demand zone", "first retest", "FVG/OB fallback", "liquidity stop/target"),
              "LIQUIDITY_IFVG": ("liquidity sweep", "MSS + displacement", "inverted FVG", "first IFVG retest", "sweep-extreme stop / opposing liquidity target")}
GROUP_TREND_ONLY = ()
GROUP_REVERSAL_ONLY = ()
GROUP_LAYER_ONLY = ()
MAX_ACTIVE_SIGNALS = None
MAX_SAME_SIDE_ACTIVE = None
MAX_NEW_PER_SCAN = None
MAX_SIGNALS_PER_DAY = None
COOLDOWN_CANDLES = 0
COOLDOWN_CANDLES_V3 = {"30m": 0, "1H": 0, "4H": 0, "1D": 0}
EXPIRE_CANDLES_BY_TF = {"30m": 48, "1H": 48, "4H": 30, "1D": 20}
EXPIRE_CANDLES = 36
HISTORY_LIMIT = 500

# Existing staged PAPER ledger and exits are retained for this new, isolated profile.
TP_R = (1.2, 2.2, 3.6)
PARTIAL_AT_TP1 = 0.5
PARTIAL_AT_TP2 = 0.3
FUNDING_PCT_PER_8H = 0.01
ROUNDTRIP_COST_PCT = 0.18
SIGNAL_CARD_LIMIT = 300  # Supply & Demand aktif PAPER kartları.

# ------------------- HESAP BAZLI TP / STOP PLANI -------------------
# Strateji motorunun ham stop/hedefi cok dar ve maliyetin altinda kaliyordu (%0.8-1 hedef, %0.2-0.3 maliyet).
# Artik her sinyal su kurallarla yeniden planlanir:
#   * Pozisyon, stop'ta TAM olarak ACCOUNT_RISK_USD kaybettirecek buyuklukte acilir (hesap $100 -> stop ~ -$5).
#   * Stop: motorun yapisal stop'u, ama en az MIN_STOP_ATR x ATR, en az MIN_STOP_PCT ve
#           maliyet stop'un en fazla MAX_COST_R kadarini yiyecek kadar uzakta. Cok genisse sinyal ATLANIR.
#   * Engel: yakin destek/direnc (motorun olctugu) stop mesafesinin MIN_ROOM_R kati icinde ise sinyal ATLANIR.
#   * Hedef: motorun yapisal hedefi, ama MALIYET DUSULDUKTEN SONRA en az MIN_NET_RR x risk
#            (ve en az MIN_TARGET_USD net kar) ve en fazla MAX_TARGET_R x risk.
ACCOUNT_USD = 100.0          # Hesap buyuklugu (USD)
ACCOUNT_RISK_USD = 5.0       # Stop'ta hedeflenen kayip (USD). Sert tavan: MAX_LOSS_USD
MAX_LOSS_USD = 10.0          # Maliyet dahil kayip bunu asarsa sinyal alinmaz
MIN_TARGET_USD = 4.0         # Maliyet dusulmus asgari net kar hedefi (USD) ~ hesabin %4'u
MIN_ROOM_R = 1.5             # En yakın karşı yapı hedefi stop riskinin en az 1.5R uzağında olmalı.
MIN_NET_RR = 1.5             # TP1 icin maliyet dusulmus asgari kar/zarar orani
MAX_TARGET_R = 3.0           # TP1 en fazla bu kadar R (yapisal hedef cok uzaksa TP1'i yakinlastir)
TP2_STEP_R, TP2_MIN_R = 1.5, 3.5   # TP2 = max(TP1+1.5R, 3.5R)
TP3_STEP_R, TP3_MIN_R = 2.5, 6.0   # TP3 = max(TP2+2.5R, 6R)
TP3_CLOSE_ALL = True   # True: fiyat TP3'e ILK kez degince kalan %20 de kapanir. False: kalan %20 sinirsiz iz suren stopla tasinir (eski davranis).
TRAIL_ATR = 2.0              # TP2 sonrasi kalan pozisyon: zirveden 2 ATR geride iz suren stop
TRAIL_ATR_AFTER_TP3 = 1.2    # TP3 seviyesine ulasilinca iz 1.2 ATR'ye sikilasir
MIN_STOP_ATR = 0.60           # Yapısal stop aşırı dar kalırsa ATR tabanlı asgari mesafe.
MAX_STOP_ATR = 3.0           # Stop 3 ATR'den uzaksa kurulum mantiksiz -> atla
MIN_STOP_PCT = 0.10           # Yapısal stop için küçük bir alt sınır; ana referans swing/zone'dur.
MAX_STOP_PCT = 3.0           # Yapısal stop %3 fiyat mesafesini aşarsa işlem atlanır; stop yapay biçimde daraltılmaz.
MAX_COST_R = 0.20            # Maliyet, risk'in en fazla %20'si olabilir
MAX_PLAN_LEVERAGE = 10.0     # Plan kaldiraci bundan buyukse atla

# ------------------- VARLIK SINIFI · SEANS · TEKILLESTIRME · RISK SINIRI -------------------
# Tarama evreni OKX'teki tum aktif SWAP'lardir. Yalnizca kabul edilen Supply & Demand kurulumlari
# normal PAPER kaydina girer; ayri bir golge motor/defteri bulunmaz.
ONE_POSITION_PER_BASE = True      # Her motor kendi içinde aynı temel coinde tek açık PAPER pozisyonu tutar; iki motor bağımsız ölçülür.
MAX_OPEN_POSITIONS = None         # KAPALI (sinirsiz). Sayi yazilirsa: stop'u BE'ye cekilmemis en fazla o kadar acik pozisyon
MAX_DAILY_LOSS_USD = None         # KAPALI (sinirsiz). Sayi yazilirsa: bugunku net zarar o tutari asinca yeni pozisyon acilmaz
EQUITY_TRADE_SESSIONS = ("REGULAR",)   # Hisse sinyali sadece bu ABD seansinda gercek takibe alinir: REGULAR / EXTENDED / CLOSED
EQUITY_BASES_EXTRA = set()        # OKX kategori alani bir hisseyi gostermezse buraya taban adini yaz, ornek {"NVDA", "TSLA"}

ASSET_CLASS_BY_CAT = {"1": "CRYPTO", "3": "EQUITY", "4": "COMMODITY", "5": "FX", "6": "BOND"}
ASSET_CLASS_LABEL = {"CRYPTO": "KRİPTO", "EQUITY": "HİSSE", "COMMODITY": "EMTİA", "FX": "DÖVİZ",
                     "BOND": "TAHVİL", "UNKNOWN": "?"}
INST_CATEGORY = {}                # instId -> OKX instCategory ("1" kripto, "3" hisse, ...); kesif sirasinda dolar
_LAST_CLASS_LOG = {"sig": None}


def base_asset(inst_id):
    """XRP-USDT-SWAP / XRP-USD-SWAP / XRP/USDT -> XRP (ayni coin = ayni taban)."""
    clean = str(inst_id or "").strip().upper().replace("/", "-")
    return clean.split("-")[0] if clean else ""


def asset_class_of(inst_id):
    inst = pair_to_swap(inst_id) if "/" in str(inst_id or "") else str(inst_id or "").strip().upper()
    if base_asset(inst) in EQUITY_BASES_EXTRA:
        return "EQUITY"
    cat = INST_CATEGORY.get(inst)
    if cat is None:
        return "UNKNOWN"
    return ASSET_CLASS_BY_CAT.get(cat, "UNKNOWN")


def _update_inst_categories(rows):
    """Kesif yanitindaki instCategory alanini okur; sinif sayilarini bir kez (degisince) loglar."""
    global INST_CATEGORY
    new_map = {}
    for row in rows or []:
        if str(row.get("state", "")).lower() != "live":
            continue
        inst = str(row.get("instId") or "")
        if inst.endswith("-SWAP"):
            new_map[inst] = str(row.get("instCategory") or "")
    if not new_map:
        return
    INST_CATEGORY = new_map
    counts, eq_samples = {}, []
    for inst in new_map:
        c = asset_class_of(inst)
        counts[c] = counts.get(c, 0) + 1
        if c == "EQUITY" and len(eq_samples) < 8:
            eq_samples.append(base_asset(inst))
    sig = tuple(sorted(counts.items()))
    if sig != _LAST_CLASS_LOG["sig"]:
        _LAST_CLASS_LOG["sig"] = sig
        log.info("Varlik siniflari: %s | ornek hisseler: %s", dict(sorted(counts.items())), ", ".join(eq_samples) or "-")
        if counts.get("EQUITY", 0) == 0:
            log.warning("OKX yanitinda hisse kategorisi bulunamadi; hisseler KRIPTO gibi islenir. "
                        "Gerekirse EQUITY_BASES_EXTRA listesine hisse adlarini ekle.")


def _class_counts(inst_ids):
    out = {}
    for inst in inst_ids:
        c = asset_class_of(inst)
        out[c] = out.get(c, 0) + 1
    return out


# --- ABD hisse seansi (bagimsiz: yaz/kis saati ve resmi tatiller dahil, zoneinfo/tzdata gerekmez) ---
def _nth_weekday(year, month, weekday, n):
    """Ayin n'inci (n=-1: sonuncu) haftasi gunu. weekday: Pzt=0."""
    from datetime import date, timedelta
    if n > 0:
        d = date(year, month, 1)
        d += timedelta(days=(weekday - d.weekday()) % 7 + 7 * (n - 1))
        return d
    nxt = date(year + (month == 12), month % 12 + 1, 1)
    d = nxt - timedelta(days=1)
    return d - timedelta(days=(d.weekday() - weekday) % 7)


def _easter(year):
    from datetime import date
    a, b, c = year % 19, year // 100, year % 100
    d, e = b // 4, b % 4
    f = (b + 8) // 25
    g = (b - f + 1) // 3
    h = (19 * a + b - d - g + 15) % 30
    i, k = c // 4, c % 4
    l = (32 + 2 * e + 2 * i - h - k) % 7
    m = (a + 11 * h + 22 * l) // 451
    month = (h + l - 7 * m + 114) // 31
    day = (h + l - 7 * m + 114) % 31 + 1
    return date(year, month, day)


_NYSE_HOLIDAY_CACHE = {}


def nyse_holidays(year):
    """NYSE tam gun tatilleri (hafta sonuna denk gelirse Cumartesi->Cuma, Pazar->Pazartesi)."""
    from datetime import date, timedelta
    if year in _NYSE_HOLIDAY_CACHE:
        return _NYSE_HOLIDAY_CACHE[year]

    def observed(d, new_year=False):
        if d.weekday() == 5:
            return None if new_year else d - timedelta(days=1)   # 1 Ocak Cumartesi ise onceki yil kapanmaz
        if d.weekday() == 6:
            return d + timedelta(days=1)
        return d

    days = {
        observed(date(year, 1, 1), new_year=True),
        _nth_weekday(year, 1, 0, 3),                 # MLK
        _nth_weekday(year, 2, 0, 3),                 # Baskanlar Gunu
        _easter(year) - timedelta(days=2),           # Kutsal Cuma
        _nth_weekday(year, 5, 0, -1),                # Anma Gunu
        observed(date(year, 6, 19)),                 # Juneteenth
        observed(date(year, 7, 4)),                  # Bagimsizlik Gunu
        _nth_weekday(year, 9, 0, 1),                 # Isci Bayrami
        _nth_weekday(year, 11, 3, 4),                # Sukran Gunu
        observed(date(year, 12, 25)),                # Noel
    }
    days.discard(None)
    _NYSE_HOLIDAY_CACHE[year] = days
    return days


def _us_eastern_offset_hours(dt_utc):
    """ABD Dogu saati ofseti: yaz saati 2. Pazar Mart 07:00 UTC -> 1. Pazar Kasim 06:00 UTC."""
    from datetime import datetime as _dt
    y = dt_utc.year
    start = _nth_weekday(y, 3, 6, 2)
    end = _nth_weekday(y, 11, 6, 1)
    dst_start = _dt(start.year, start.month, start.day, 7, tzinfo=timezone.utc)
    dst_end = _dt(end.year, end.month, end.day, 6, tzinfo=timezone.utc)
    return -4 if dst_start <= dt_utc < dst_end else -5


def equity_session_state(dt_utc=None):
    """'REGULAR' (09:30-16:00 ET, erken kapanista 13:00), 'EXTENDED' (04:00-09:30 / kapanis-20:00), 'CLOSED'."""
    from datetime import timedelta
    dt_utc = dt_utc or datetime.now(timezone.utc)
    et = dt_utc + timedelta(hours=_us_eastern_offset_hours(dt_utc))
    d = et.date()
    if et.weekday() >= 5 or d in nyse_holidays(d.year):
        return "CLOSED"
    thanks = _nth_weekday(d.year, 11, 3, 4)
    early = (d == thanks + timedelta(days=1)) or (d.month == 12 and d.day == 24) \
        or (d.month == 7 and d.day == 3 and (d + timedelta(days=1)) not in nyse_holidays(d.year))
    close_min = 13 * 60 if early else 16 * 60
    m = et.hour * 60 + et.minute
    if 9 * 60 + 30 <= m < close_min:
        return "REGULAR"
    if 4 * 60 <= m < 9 * 60 + 30 or close_min <= m < 20 * 60:
        return "EXTENDED"
    return "CLOSED"


def _hist_asset_class(h):
    return h.get("asset_class") or asset_class_of(pair_to_swap(h.get("symbol", "") or h.get("pair", "")))


def _class_stats(trades):
    """Kapanan islemleri varlik sinifina gore ozetler (WIN/LOSS, net R)."""
    out = {}
    for t in trades:
        g = out.setdefault(_hist_asset_class(t), {"n": 0, "win": 0, "loss": 0, "net_r": 0.0})
        g["n"] += 1
        g["win" if t.get("status") == "WIN" else "loss"] += 1
        g["net_r"] += float(t.get("pnl_r") or 0.0)
    for g in out.values():
        g["net_r"] = round(g["net_r"], 2)
        g["wr"] = round(100.0 * g["win"] / g["n"], 1) if g["n"] else 0.0
    return out


def expire_candles_for_tf(tf):
    return EXPIRE_CANDLES_BY_TF.get(tf, EXPIRE_CANDLES)


def roundtrip_cost_pct(tf):
    """Komisyon+slipaj + tahmini funding (islemin ortalama tutma suresi ~ zaman asiminin yarisi)."""
    hold_h = expire_candles_for_tf(tf) * TF_SEC.get(tf, 14400) / 3600.0 * 0.5
    return ROUNDTRIP_COST_PCT + FUNDING_PCT_PER_8H * hold_h / 8.0


def plan_trade_levels(side, entry, struct_stop, struct_target, atr, tf, struct_known=False,
                      max_stop_atr=None, max_stop_pct=None):
    """Hesap bazli stop/hedef plani. Uygun degilse None (sinyal atlanir).

    Fiyat cinsinden calisir; dondurulen sozluk sl/target ve USD plan alanlarini icerir.
    """
    try:
        entry = float(entry)
        struct_stop = float(struct_stop)
        struct_target = float(struct_target or 0.0)
        atr = float(atr)
    except (TypeError, ValueError):
        return None
    if entry <= 0 or atr <= 0 or struct_stop <= 0:
        return None
    is_long = side == "LONG"
    cost_pct = roundtrip_cost_pct(tf)
    cost_dist = entry * cost_pct / 100.0

    # 1) STOP: yapisal stop + ATR/yuzde/maliyet tabanlari
    risk = max(abs(entry - struct_stop),
               MIN_STOP_ATR * atr,
               entry * MIN_STOP_PCT / 100.0,
               cost_dist / MAX_COST_R)
    risk_pct = risk / entry * 100.0
    if risk > (max_stop_atr or MAX_STOP_ATR) * atr or risk_pct > (max_stop_pct or MAX_STOP_PCT):
        return None
    stop = entry - risk if is_long else entry + risk
    if stop <= 0:
        return None

    # 2) HEDEFLER (3 kademe): TP1 %50, TP2 %30 kapatir, kalan %20 TP3 ve otesine iz suren stopla gider.
    #    TP1'de kapanan yarim pozisyon + stop BE => en kotu durumda bile maliyet sonrasi >= MIN_TARGET_USD kalir.
    cost_r = cost_dist / risk
    f1 = PARTIAL_AT_TP1
    tp1_needed = max(MIN_NET_RR + cost_r, (MIN_TARGET_USD / ACCOUNT_RISK_USD + cost_r) / f1)
    struct_dist = 0.0
    if struct_target > 0:
        d = (struct_target - entry) if is_long else (entry - struct_target)
        struct_dist = d if d > 0 else 0.0
    # En yakin karsi likidite hem asgari R mesafesini hem de maliyet-sonrasi hedefi karsilamali.
    # TP1'i bilinen likiditenin ilerisine tasiyip orada temiz yol varmis gibi davranmak yerine kurulumu atla.
    if struct_known and (struct_dist / risk < MIN_ROOM_R or struct_dist / risk + 1e-9 < tp1_needed):
        return None
    tp1_r = max(struct_dist / risk, tp1_needed)
    tp1_r = min(tp1_r, max(MAX_TARGET_R, tp1_needed))
    tp2_r = max(tp1_r + TP2_STEP_R, TP2_MIN_R)
    tp3_r = max(tp2_r + TP3_STEP_R, TP3_MIN_R)
    sgn = 1.0 if is_long else -1.0
    tp1, tp2, tp3 = (entry + sgn * r * risk for r in (tp1_r, tp2_r, tp3_r))
    if min(tp1, tp2, tp3) <= 0:
        return None
    target, target_r = tp1, tp1_r

    # 3) POZISYON: stop'ta ACCOUNT_RISK_USD kaybettirecek buyukluk
    position_usd = ACCOUNT_RISK_USD / (risk_pct / 100.0)
    plan_leverage = position_usd / ACCOUNT_USD
    f2 = PARTIAL_AT_TP2
    loss_usd = ACCOUNT_RISK_USD * (1.0 + cost_r)
    win_usd = ACCOUNT_RISK_USD * (f1 * tp1_r - cost_r)                      # TP1 + BE senaryosu (net)
    win_tp2_usd = ACCOUNT_RISK_USD * (f1 * tp1_r + f2 * tp2_r + (1 - f1 - f2) * tp1_r - cost_r)  # TP2 + runner en az TP1'de
    if loss_usd > MAX_LOSS_USD or plan_leverage > MAX_PLAN_LEVERAGE or win_usd < MIN_TARGET_USD - 1e-9:
        return None
    return {
        "stop": stop, "target": target, "risk": risk, "risk_pct": risk_pct,
        "target_r": target_r, "target_pct": abs(target - entry) / entry * 100.0,
        "cost_pct": cost_pct, "cost_r": cost_r,
        "position_usd": position_usd, "plan_leverage": plan_leverage,
        "loss_usd": loss_usd, "win_usd": win_usd, "win_tp2_usd": win_tp2_usd,
        "tp1": tp1, "tp2": tp2, "tp3": tp3, "tp1_r": tp1_r, "tp2_r": tp2_r, "tp3_r": tp3_r,
        "tp1_pct": abs(tp1 - entry) / entry * 100.0, "tp2_pct": abs(tp2 - entry) / entry * 100.0,
        "tp3_pct": abs(tp3 - entry) / entry * 100.0,
    }


def _has_valid_tp_sl(signal):
    """Validate a PAPER candidate's entry, structural stop and three staged targets.

    This guard is intentionally defensive: malformed prices, NaN/Inf values,
    wrong-side stops/targets, unordered TP stages, or a stop beyond the configured
    price-distance cap are rejected instead of crashing the scanner.
    """
    if not isinstance(signal, dict):
        return False

    side = str(signal.get("side") or "").upper()
    if side not in ("LONG", "SHORT"):
        return False

    def finite_positive(value):
        try:
            number = float(value)
        except (TypeError, ValueError, OverflowError):
            return None
        return number if math.isfinite(number) and number > 0 else None

    entry = finite_positive(signal.get("entry"))
    stop = finite_positive(signal.get("sl") or signal.get("stop"))
    tp1 = finite_positive(signal.get("tp1") or signal.get("target_price"))
    tp2 = finite_positive(signal.get("tp2"))
    tp3 = finite_positive(signal.get("tp3"))

    if None in (entry, stop, tp1, tp2, tp3):
        return False

    if side == "LONG":
        if not (stop < entry < tp1 < tp2 < tp3):
            return False
    else:
        if not (tp3 < tp2 < tp1 < entry < stop):
            return False

    # Recheck the hard price-distance cap at the final candidate gate.
    stop_pct = abs(entry - stop) / entry * 100.0
    if not math.isfinite(stop_pct) or stop_pct > MAX_STOP_PCT + 1e-9:
        return False

    return True


def cooldown_candles(tf, mode=None):
    # Per-pair duplicate guard for the Supply & Demand PAPER motor.
    return COOLDOWN_CANDLES_V3.get(tf, 0)


CONTEXT_TFS = {"30m": (), "1H": (), "4H": (), "1D": ()}

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("okx_swap_scanner")

FALLBACK_CRYPTO_PAIRS = [
    "BTC-USDT-SWAP", "ETH-USDT-SWAP", "SOL-USDT-SWAP", "XRP-USDT-SWAP", "DOGE-USDT-SWAP",
    "ADA-USDT-SWAP", "AVAX-USDT-SWAP", "LINK-USDT-SWAP", "SUI-USDT-SWAP", "NEAR-USDT-SWAP",
    "DOT-USDT-SWAP", "LTC-USDT-SWAP", "UNI-USDT-SWAP", "APT-USDT-SWAP", "ARB-USDT-SWAP",
    "OP-USDT-SWAP", "PEPE-USDT-SWAP", "WIF-USDT-SWAP", "TIA-USDT-SWAP", "INJ-USDT-SWAP",
    "RENDER-USDT-SWAP", "FIL-USDT-SWAP", "ETC-USDT-SWAP", "ATOM-USDT-SWAP", "ALGO-USDT-SWAP",
    "AAVE-USDT-SWAP", "ENA-USDT-SWAP", "SEI-USDT-SWAP", "TON-USDT-SWAP", "SAGA-USDT-SWAP",
    "ORDI-USDT-SWAP", "JUP-USDT-SWAP", "STX-USDT-SWAP", "PYTH-USDT-SWAP", "ONDO-USDT-SWAP",
    "TURBO-USDT-SWAP", "NOT-USDT-SWAP", "KAS-USDT-SWAP", "BONK-USDT-SWAP", "VIRTUAL-USDT-SWAP",
]

TF_SEC = {"30m": 1800, "1H": 3600, "4H": 14400, "1D": 86400}
OKX_WS_BAR = {"30m": "candle30m", "1H": "candle1H", "4H": "candle4H", "1D": "candle1D"}
CACHE_TTL = {"30m": 55, "1H": 120, "4H": 420, "1D": 1500}  # Restored from original V5.2 cache cadence.
HIGH_IMPACT_WINDOWS_UTC = [
    (12, 25, 13, 45),
    (18, 55, 19, 45),
]


def now_ms():
    return int(time.time() * 1000)


def rp(x):
    return float(f"{x:.8g}")


def swap_to_pair(inst_id):
    """BTC-USDT-SWAP -> BTC/USDT"""
    base = inst_id[:-5] if inst_id.endswith("-SWAP") else inst_id
    return base.replace("-", "/")


def pair_to_swap(pair_str):
    """BTC/USDT, BTC/USD veya BTC-USDC -> doğru OKX SWAP enstrüman kimliği."""
    clean = (pair_str or "").strip().upper().replace(" ", "")
    if clean.endswith("-SWAP"):
        return clean
    clean = clean.replace("/", "-")
    parts = [p for p in clean.split("-") if p]
    if len(parts) >= 2 and parts[-1] in {"USDT", "USDC", "USD"}:
        return f"{'-'.join(parts)}-SWAP"
    if len(parts) == 1:
        return f"{parts[0]}-USDT-SWAP"
    # Bilinmeyen quote kodunu koru; sembolü sessizce USDT'ye çevirmeyiz.
    return f"{'-'.join(parts)}-SWAP"


def check_news_window():
    now_u = datetime.now(timezone.utc)
    if now_u.weekday() >= 5:
        return False, "Hafta sonu (veri takvimi yok)"
    cur = now_u.hour * 60 + now_u.minute
    for sh, sm, eh, em in HIGH_IMPACT_WINDOWS_UTC:
        if (sh * 60 + sm) <= cur <= (eh * 60 + em):
            return True, f"Yüksek Etkili Haber ({sh:02d}:{sm:02d}-{eh:02d}:{em:02d} UTC)"
    return False, "Normal Haber Akışı"


def load_json_file(path, default):
    if os.path.exists(path):
        try:
            with open(path, "r", encoding="utf-8") as f:
                d = json.load(f)
            if type(d) is type(default):
                return d
        except Exception:
            log.exception("Dosya okunamadı: %s", path)
    return default


_HIST_BAK_TS = [0.0]


def save_json_file(path, data):
    tmp = path + ".tmp"
    try:
        if path == HISTORY_FILE:
            # v1.9.9 guvenlik agi: dolu gecmisi bos listeyle ezmeden once kopyala; calisirken 30 dk'da bir .yedek al.
            try:
                if os.path.isfile(path) and os.path.getsize(path) > 20:
                    if not data:
                        shutil.copy2(path, path + ".bos_yazilmadan_once_" + datetime.now().strftime("%Y%m%d_%H%M%S"))
                    elif time.time() - _HIST_BAK_TS[0] > 1800:
                        shutil.copy2(path, path + ".yedek")
                        _HIST_BAK_TS[0] = time.time()
            except OSError:
                pass
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=1)
        os.replace(tmp, path)
    except Exception:
        log.exception("Dosya kaydedilemedi: %s", path)


# =====================================================================
#  OKX WEBSOCKET
# =====================================================================
class SimpleOKXWebSocket:
    def __init__(self, url, on_message, on_status):
        self.url = url
        self.on_message = on_message
        self.on_status = on_status
        self._sock = None
        self._lock = threading.Lock()
        self._sub_lock = threading.Lock()
        self._apply_lock = threading.Lock()
        self._stop = threading.Event()
        self._desired = {}
        self._active = set()
        self._ready = False

    def _recv_exact(self, n):
        buf = bytearray()
        while len(buf) < n:
            chunk = self._sock.recv(n - len(buf))
            if not chunk:
                raise ConnectionError("WS bağlantısı kapandı")
            buf.extend(chunk)
        return bytes(buf)

    def _send_frame(self, opcode, payload_bytes):
        mask_key = os.urandom(4)
        masked = bytes(b ^ mask_key[i % 4] for i, b in enumerate(payload_bytes))
        header = bytearray()
        header.append(0x80 | (opcode & 0x0F))
        length = len(masked)
        if length < 126:
            header.append(0x80 | length)
        elif length < 65536:
            header.append(0x80 | 126)
            header.extend(struct.pack("!H", length))
        else:
            header.append(0x80 | 127)
            header.extend(struct.pack("!Q", length))
        header.extend(mask_key)
        with self._lock:
            if not self._sock:
                raise ConnectionError("WS soketi açık değil")
            self._sock.sendall(bytes(header) + masked)

    def send_text(self, text):
        self._send_frame(0x1, text.encode("utf-8"))

    def send_pong(self, data=b""):
        self._send_frame(0xA, data)

    def set_desired(self, args):
        with self._sub_lock:
            self._desired = {(a["channel"], a["instId"]): a for a in args}
        threading.Thread(target=self._apply_diff, daemon=True).start()

    def subscribe(self, args):
        self.set_desired(args)

    def _apply_diff(self):
        with self._apply_lock:
            with self._sub_lock:
                if not self._ready:
                    return
                desired = dict(self._desired)
                active = set(self._active)
            to_add = [desired[k] for k in desired if k not in active]
            to_del = [{"channel": k[0], "instId": k[1]} for k in active if k not in desired]
            for op, items in (("unsubscribe", to_del), ("subscribe", to_add)):
                for i in range(0, len(items), 10):
                    chunk = items[i:i + 10]
                    try:
                        self.send_text(json.dumps({"op": op, "args": chunk}))
                    except Exception:
                        return
                    with self._sub_lock:
                        for a in chunk:
                            k = (a["channel"], a["instId"])
                            if op == "subscribe":
                                self._active.add(k)
                            else:
                                self._active.discard(k)
                    time.sleep(0.35)

    def _connect_and_handshake(self):
        parsed = urlparse(self.url)
        host = parsed.hostname
        port = parsed.port or 443
        path = parsed.path or "/"
        key = base64.b64encode(os.urandom(16)).decode("ascii")

        raw_sock = socket.create_connection((host, port), timeout=12)
        ctx = ssl.create_default_context()
        tls_sock = ctx.wrap_socket(raw_sock, server_hostname=host)
        tls_sock.settimeout(18.0)

        req = (
            f"GET {path} HTTP/1.1\r\n"
            f"Host: {host}:{port}\r\n"
            "Upgrade: websocket\r\n"
            "Connection: Upgrade\r\n"
            f"Sec-WebSocket-Key: {key}\r\n"
            "Sec-WebSocket-Version: 13\r\n\r\n"
        )
        tls_sock.sendall(req.encode("utf-8"))

        resp = b""
        while b"\r\n\r\n" not in resp:
            part = tls_sock.recv(1024)
            if not part:
                raise ConnectionError("WS handshake başarısız")
            resp += part
            if len(resp) > 16384:
                raise ConnectionError("WS handshake başlığı çok büyük")

        status_line = resp.split(b"\r\n", 1)[0].decode("latin1")
        if "101" not in status_line:
            raise ConnectionError(f"WS 101 bekleniyordu, gelen: {status_line}")

        expected_accept = base64.b64encode(
            hashlib.sha1((key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").encode("ascii")).digest()
        ).decode("ascii")
        if expected_accept.encode("ascii") not in resp:
            raise ConnectionError("WS Sec-WebSocket-Accept doğrulanamadı")

        with self._lock:
            self._sock = tls_sock

    def _read_frame(self):
        b1, b2 = self._recv_exact(2)
        opcode = b1 & 0x0F
        masked = bool(b2 & 0x80)
        length = b2 & 0x7F
        if length == 126:
            length = struct.unpack("!H", self._recv_exact(2))[0]
        elif length == 127:
            length = struct.unpack("!Q", self._recv_exact(8))[0]
        mask = self._recv_exact(4) if masked else b""
        payload = self._recv_exact(length) if length > 0 else b""
        if masked:
            payload = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
        return opcode, payload

    def run_forever(self):
        attempt = 0
        while not self._stop.is_set():
            try:
                attempt += 1
                self.on_status("BAĞLANIYOR", attempt)
                self._connect_and_handshake()
                with self._sub_lock:
                    self._active = set()
                    self._ready = True
                self.on_status("BAĞLI (WS)", 0)
                attempt = 0
                threading.Thread(target=self._apply_diff, daemon=True).start()

                last_ping = time.time()
                while not self._stop.is_set():
                    if time.time() - last_ping > 14:
                        try:
                            self.send_text("ping")
                        except Exception:
                            break
                        last_ping = time.time()

                    try:
                        opcode, payload = self._read_frame()
                    except socket.timeout:
                        continue

                    if opcode == 0x8:
                        break
                    elif opcode == 0x9:
                        self.send_pong(payload)
                    elif opcode == 0x1:
                        txt = payload.decode("utf-8", errors="ignore").strip()
                        if txt == "pong":
                            continue
                        try:
                            data = json.loads(txt)
                            self.on_message(data)
                        except Exception:
                            continue
            except Exception as e:
                log.warning("OKX WS koptu: %s", e)
            finally:
                with self._sub_lock:
                    self._ready = False
                    self._active = set()
                with self._lock:
                    if self._sock:
                        try:
                            self._sock.close()
                        except Exception:
                            pass
                        self._sock = None
            if not self._stop.is_set():
                self.on_status("YENİDEN BAĞLANIYOR (CANLI KORUNUYOR)", attempt)
                time.sleep(min(3.0, 0.5 * max(1, attempt)))

    def stop(self):
        self._stop.set()
        with self._lock:
            if self._sock:
                try:
                    self._sock.close()
                except Exception:
                    pass


# =====================================================================
#  REST YARDIMCILARI (OKX SWAP / KALDIRACLI)
# =====================================================================
class Throttle:
    def __init__(self, per_sec):
        self.gap = 1.0 / per_sec
        self.lock = threading.Lock()
        self.next_t = 0.0

    def wait(self):
        with self.lock:
            now = time.time()
            t = max(now, self.next_t)
            self.next_t = t + self.gap
        d = t - now
        if d > 0:
            time.sleep(d)


CANDLE_THROTTLE = Throttle(16)  # canlı mum/son mum istekleri
HISTORY_THROTTLE = Throttle(8)  # geçmiş mum API'sinde daha temkinli hız
CANDLE_CACHE = {}
CACHE_LOCK = threading.Lock()


def fetch_json(url, retries=2, timeout=8):
    last_err = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(
                url,
                headers={"User-Agent": "Mozilla/5.0", "Accept": "application/json,text/plain,*/*"},
            )
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            last_err = e
            if e.code == 429:
                time.sleep(1.0 * (attempt + 1))
            elif 400 <= e.code < 500:
                raise
            else:
                time.sleep(0.35 * (attempt + 1))
        except Exception as e:
            last_err = e
            time.sleep(0.35 * (attempt + 1))
    raise last_err


def discover_live_swap_pairs():
    """OKX'teki tüm aktif SWAP sözleşmelerini hacim/spread sıralama filtresi olmadan keşfeder."""
    global LAST_DISCOVERY_STATS
    stats = {"total": 0, "eligible": 0, "excluded": 0, "invalid": 0,
             "stale": 0, "instrument_metadata_ok": False,
             "using_fallback": False, "error": None}
    active_ids = None
    try:
        inst_resp = fetch_json("https://www.okx.com/api/v5/public/instruments?instType=SWAP", retries=2, timeout=12)
        if str(inst_resp.get("code", "0")) == "0":
            active_ids = {str(row.get("instId")) for row in (inst_resp.get("data") or [])
                          if str(row.get("state", "")).lower() == "live" and str(row.get("instId", "")).endswith("-SWAP")}
            stats["instrument_metadata_ok"] = True
            _update_inst_categories(inst_resp.get("data") or [])
    except Exception as e:
        stats["error"] = f"Sözleşme metadata alınamadı: {e}"
        log.warning("OKX SWAP aktif sözleşme metadata alınamadı: %s", e)

    try:
        tick = fetch_json("https://www.okx.com/api/v5/market/tickers?instType=SWAP", retries=2, timeout=12)
        if str(tick.get("code", "0")) != "0":
            raise RuntimeError(tick.get("msg") or "Ticker API başarısız")
        now_m = now_ms()
        rows = tick.get("data") or []
        stats["total"] = len(rows)
        pairs, snap = [], {}
        for row in rows:
            inst = str(row.get("instId") or "").strip()
            if not inst.endswith("-SWAP"):
                stats["invalid"] += 1
                continue
            if active_ids is not None and inst not in active_ids:
                stats["excluded"] += 1
                continue
            try:
                px = float(row.get("last") or 0.0)
                ts_v = int(row.get("ts") or 0)
                o24 = float(row.get("open24h") or 0.0)
            except (TypeError, ValueError):
                stats["invalid"] += 1
                continue
            if px <= 0 or ts_v <= 0 or ts_v > now_m + 5000:
                stats["invalid"] += 1
                continue
            if now_m - ts_v > MAX_TICKER_AGE_SEC * 1000.0:
                stats["stale"] += 1
                continue
            # Hacim, spread, bid/ask ve kontrat büyüklüğü sinyal evreni filtresi değildir.
            pairs.append(inst)
            snap[inst] = {"price": px, "ts_ms": ts_v, "open24h": o24}
        pairs = sorted(set(pairs))
        stats["eligible"] = len(pairs)
        stats["asset_classes"] = _class_counts(pairs)
        stats["excluded"] += max(0, stats["total"] - stats["eligible"] - stats["invalid"] - stats["stale"] - stats["excluded"])
        LAST_DISCOVERY_STATS = dict(stats)
        return pairs, snap
    except Exception as e:
        stats["error"] = (stats.get("error") + " | " if stats.get("error") else "") + str(e)
        stats["using_fallback"] = True
        LAST_DISCOVERY_STATS = dict(stats)
        log.warning("OKX SWAP listesi alınamadı; sınırlı yedek liste geçici olarak kullanılıyor: %s", e)
        # Ağ/API hatasında panel tamamen boş kalmasın; bu listenin tam evren olmadığı UI'de işaretlenir.
        fallback = list(FALLBACK_CRYPTO_PAIRS)
        return fallback, {}

def _parse_candle_rows(rows):
    out = []
    for r in rows:
        try:
            out.append({
                "ts": int(r[0]),
                "open": float(r[1]), "high": float(r[2]), "low": float(r[3]),
                "close": float(r[4]), "vol": float(r[5]),
                "closed": (r[8] == "1") if len(r) > 8 else True,
            })
        except Exception:
            continue
    return out


def get_okx_candles(inst_id, tf, limit=CANDLE_LIMIT):
    """Canlı analiz için son N mumu alır; OKX'in 300 mum/istek sınırını sayfalar."""
    target = max(1, min(int(limit or CANDLE_LIMIT), 1200))
    rows = []
    first_take = min(300, target)
    CANDLE_THROTTLE.wait()
    url = f"https://www.okx.com/api/v5/market/candles?instId={inst_id}&bar={tf}&limit={first_take}"
    raw = fetch_json(url)
    if str(raw.get("code", "0")) != "0":
        raise RuntimeError(f"OKX mum hatası: {raw.get('msg')}")
    page = raw.get("data") or []
    rows.extend(page)
    cursor = page[-1][0] if page else None  # API sıralaması: en yeni -> en eski
    while len(rows) < target and cursor:
        HISTORY_THROTTLE.wait()
        take = min(100, target - len(rows))
        hurl = (f"https://www.okx.com/api/v5/market/history-candles?instId={inst_id}"
                f"&bar={tf}&limit={take}&after={cursor}")
        hist = fetch_json(hurl)
        if str(hist.get("code", "0")) != "0":
            raise RuntimeError(f"OKX geçmiş mum hatası: {hist.get('msg')}")
        older = hist.get("data") or []
        if not older:
            break
        rows.extend(older)
        new_cursor = older[-1][0]
        if new_cursor == cursor:
            break
        cursor = new_cursor
        if len(older) < take:
            break
    uniq = {}
    for c in _parse_candle_rows(rows):
        uniq[c["ts"]] = c
    return [uniq[k] for k in sorted(uniq)][-target:]


BAR_CLOSE_GRACE_SEC = 3.0   # bar kapandiktan sonra OKX'in kapanmis mumu yayinlamasi icin kisa bekleme


def _cache_crossed_bar_close(ent, tf, now):
    """Onbellek, kendi son mumunun kapanisindan ONCE alindiysa ve kapanis (+grace) gectiyse True.
    Mumun kendi zaman damgasi kullanilir (1D mumlari UTC+8'e hizali oldugu icin epoch'tan hesap yanlis olurdu)."""
    try:
        iv_ms = int(TF_SEC.get(tf, 0)) * 1000
        last_ts = int(ent[1][-1]["ts"])
        if iv_ms <= 0:
            return False
        close_ms = last_ts + iv_ms + int(BAR_CLOSE_GRACE_SEC * 1000)
        return ent[0] * 1000.0 < close_ms <= now * 1000.0
    except (IndexError, KeyError, TypeError, ValueError):
        return False


def get_candles_cached(inst_id, tf):
    key = (inst_id, tf)
    now = time.time()
    with CACHE_LOCK:
        ent = CANDLE_CACHE.get(key)
    if ent and now - ent[0] < CACHE_TTL.get(tf, 60) and not _cache_crossed_bar_close(ent, tf, now):
        return [dict(c) for c in ent[1]]
    try:
        cs = get_okx_candles(inst_id, tf)
    except Exception:
        if ent and now - ent[0] < CACHE_TTL.get(tf, 60) * 6:
            return [dict(c) for c in ent[1]]
        raise
    with CACHE_LOCK:
        CANDLE_CACHE[key] = (now, cs)
        if len(CANDLE_CACHE) > 5000:
            stale_keys = [k for k, v in CANDLE_CACHE.items() if now - v[0] > 3600]
            for k in stale_keys:
                CANDLE_CACHE.pop(k, None)
    return [dict(c) for c in cs]


def get_okx_history(inst_id, tf, total=900):
    out = []
    after = None
    while len(out) < total:
        HISTORY_THROTTLE.wait()
        url = f"https://www.okx.com/api/v5/market/history-candles?instId={inst_id}&bar={tf}&limit=100"
        if after:
            url += f"&after={after}"
        raw = fetch_json(url)
        if str(raw.get("code", "0")) != "0":
            raise RuntimeError(f"OKX geçmiş hatası: {raw.get('msg')}")
        rows = raw.get("data") or []
        if not rows:
            break
        out.extend(_parse_candle_rows(rows))
        after = rows[-1][0]
        if len(rows) < 100:
            break
    uniq = {c["ts"]: c for c in out}
    res = [uniq[k] for k in sorted(uniq)]
    return res[-total:]


def fetch_okx_rest_snapshot(need_set, with_mark_idx=True):
    """OKX SWAP LAST/BBO fiyatlarini ve istenirse MARK/INDEX fiyatlarini ceker."""
    last_map, mark_map, idx_map, bid_ask_map = {}, {}, {}, {}
    now_m = now_ms()
    max_age_ms = MAX_TICKER_AGE_SEC * 1000.0
    try:
        r = fetch_json("https://www.okx.com/api/v5/market/tickers?instType=SWAP", retries=1, timeout=8)
        if str(r.get("code", "0")) == "0":
            for row in (r.get("data") or []):
                inst = row.get("instId")
                if inst in need_set and row.get("last") not in (None, ""):
                    ts_v = int(row.get("ts") or 0)
                    if ts_v > 0 and (now_m - ts_v) > max_age_ms:
                        continue
                    last_map[inst] = {"price": float(row["last"]), "ts_ms": ts_v if ts_v > 0 else now_m}
                    try:
                        bid, ask = float(row.get("bidPx") or 0.0), float(row.get("askPx") or 0.0)
                        if bid > 0 and ask >= bid:
                            bid_ask_map[inst] = {"bid": bid, "ask": ask,
                                                 "ts_ms": ts_v if ts_v > 0 else now_m, "src": "rest"}
                    except (TypeError, ValueError):
                        pass
    except Exception:
        pass
    if with_mark_idx:
        try:
            r = fetch_json("https://www.okx.com/api/v5/public/mark-price?instType=SWAP", retries=1, timeout=6)
            if str(r.get("code", "0")) == "0":
                for row in (r.get("data") or []):
                    inst = row.get("instId") or ""
                    if inst in need_set and row.get("markPx") not in (None, ""):
                        mark_map[inst] = {"price": float(row["markPx"]), "ts_ms": now_m}
        except Exception:
            pass
        try:
            r = fetch_json("https://www.okx.com/api/v5/market/index-tickers?quoteCcy=USDT", retries=1, timeout=6)
            if str(r.get("code", "0")) == "0":
                by_base = {}
                for row in (r.get("data") or []):
                    idx_id = row.get("instId") or ""
                    if idx_id.endswith("-USDT") and row.get("idxPx") not in (None, ""):
                        by_base[idx_id[:-5]] = float(row["idxPx"])
                for inst in need_set:
                    base = inst[:-10] if inst.endswith("-USDT-SWAP") else (inst[:-5].split("-")[0] if inst.endswith("-SWAP") else "")
                    if base and base in by_base:
                        idx_map[inst] = {"price": by_base[base], "ts_ms": now_m}
        except Exception:
            pass
    return last_map, mark_map, idx_map, bid_ask_map


# =====================================================================
#  SUPPLY & DEMAND · MARKET STRUCTURE PAPER ENGINE
#  Main signal timeframes: 1H / 4H / 1D. 30m is auxiliary confirmation only.
#  Entry priority: first confirmed Supply/Demand retest; if missed, first
#  confirmed tap of a fresh FVG / Order Block created after the BOS.
#  Wick-only first contact is NOT accepted as a structure break.
# =====================================================================
PRO_STRATEGY_PROFILE_STATUS = "SUPPLY_DEMAND_AND_LIQUIDITY_IFVG_ACTIVE_PAPER_UNVALIDATED"
PRO_STRATEGY_PROFILE_ID = "PRO-BOT-SUPPLY-DEMAND-LIQUIDITY-IFVG-1H-4H-1D-30M-AUX-v3"
PRO_STRATEGY_PROFILE = {
    "profile_id": PRO_STRATEGY_PROFILE_ID,
    "status": PRO_STRATEGY_PROFILE_STATUS,
    "strategy_engines": {
        "SUPPLY_DEMAND": "Volume-confirmed body-close market-structure break; broad Supply/Demand pullback zone; primary first retest; fresh post-break FVG/Order Block first-tap fallback; nearest opposing liquidity target.",
        "LIQUIDITY_IFVG": "Buy-side/sell-side liquidity sweep; post-sweep market structure shift with volume-confirmed displacement; an opposing FVG is inverted by a body close; first IFVG retest with directional confirmation."
    },
    "signal_timeframes": {"SUPPLY_DEMAND": ["1H", "4H", "1D"], "LIQUIDITY_IFVG": ["1H", "4H", "1D"]},
    "auxiliary_timeframes": ["30m"],
    "independent_engines": True,
    "entry_policy": "Supply/Demand engine: retest is primary; a fresh post-BOS FVG or Order Block can be used if the main retest did not trigger. Liquidity/IFVG engine is separate: sweep -> MSS/displacement -> IFVG inversion -> first retest and directional confirmation. Zone presence alone never creates a signal.",
    "breakout_policy": "Supply/Demand BOS requires a directional body close, strong close location, minimum body size and volume at least 1.15x the prior 20-candle median. Wick-only first touch consumes that level and is not a BOS. Direct breakout chasing is not an entry trigger.",
    "exit_policy": "Structural stop beyond invalidation swing/zone with ATR buffer; nearby opposing liquidity/swing is the target reference; existing staged PAPER exits and trailing are retained.",
    "chart_policy": "Signal-time snapshot of Supply/Demand, FVG/IFVG, Order Block, BOS/MSS, liquidity sweep/levels, entry, stop and targets is stored with every PAPER signal.",
    "limitations": [
        "Forward PAPER research only; profitability is not established.",
        "30m is auxiliary confirmation / PAPER path replay only; no signal timeframe below 1H and no 15m/5m/1m analysis.",
        "No exchange order submission or private API access.",
        "Zones and structure are algorithmic approximations of the educational concepts, not ground truth about institutional orders."
    ],
}
PRO_STRATEGY_PROFILE_SHA256 = hashlib.sha256(
    json.dumps(PRO_STRATEGY_PROFILE, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
).hexdigest()
SCANNER_ACTIVATION_TS_MS = 0

SD_SWING_LEFT = 3
SD_SWING_RIGHT = 3
SD_BOS_MAX_AGE = {"1H": 48, "4H": 30, "1D": 20}
SD_ZONE_LOOKBACK = 90
SD_FVG_LOOKBACK = 100
SD_OB_LOOKBACK = 45
SD_ZONE_BUFFER_ATR = 0.22
SD_BOS_BODY_ATR = 0.22
SD_BOS_VOL_RATIO = 1.15
SD_REACTION_BODY_ATR = 0.24
SD_ONE_POSITION_PER_BASE = True
# Both engines use only closed 1H/4H/1D candles. 30m is optional confirmation only.
# Supply/Demand breakout gate is volume-confirmed (not body-only).
# Separate liquidity sweep -> MSS -> IFVG retest engine.
IFVG_SWEEP_LOOKBACK = {"1H": 48, "4H": 30, "1D": 20}
IFVG_MSS_MAX_AGE = {"1H": 36, "4H": 18, "1D": 10}
IFVG_TAP_CONFIRM_BARS = {"1H": 3, "4H": 3, "1D": 3}
IFVG_SWEEP_ATR_BUFFER = 0.04
IFVG_MSS_BODY_ATR = 0.32
IFVG_MIN_GAP_ATR = 0.08
MAX_REACTION_CHASE_ATR = 0.75


def _sd_median(values):
    vals = sorted(float(v) for v in values if v is not None and float(v) > 0)
    if not vals:
        return 0.0
    n = len(vals)
    return vals[n // 2] if n % 2 else (vals[n // 2 - 1] + vals[n // 2]) / 2.0


def _sd_atr(rows, end_index=None, period=14):
    if not rows:
        return 0.0
    end = len(rows) - 1 if end_index is None else min(int(end_index), len(rows) - 1)
    start = max(1, end - period + 1)
    trs = []
    for i in range(start, end + 1):
        h, lo, pc = float(rows[i]["high"]), float(rows[i]["low"]), float(rows[i - 1]["close"])
        trs.append(max(h - lo, abs(h - pc), abs(lo - pc)))
    return sum(trs) / len(trs) if trs else max(0.0, float(rows[end]["high"]) - float(rows[end]["low"]))


def _sd_pivots(rows, left=SD_SWING_LEFT, right=SD_SWING_RIGHT):
    highs, lows = [], []
    n = len(rows)
    for i in range(left, n - right):
        h = float(rows[i]["high"])
        lo = float(rows[i]["low"])
        win = rows[i-left:i+right+1]
        if all(h > float(c["high"]) for j, c in enumerate(win) if j != left):
            highs.append({"kind": "HIGH", "i": i, "confirm_i": i + right,
                          "price": h, "ts": int(rows[i]["ts"])})
        if all(lo < float(c["low"]) for j, c in enumerate(win) if j != left):
            lows.append({"kind": "LOW", "i": i, "confirm_i": i + right,
                         "price": lo, "ts": int(rows[i]["ts"])})
    return highs, lows


def _sd_volume_ratio(rows, index, lookback=20):
    prior = [float(r.get("vol") or 0.0) for r in rows[max(0, index-lookback):index]]
    med = _sd_median(prior)
    cur = float(rows[index].get("vol") or 0.0)
    return cur / med if med > 0 and cur > 0 else None


def _sd_breakout_strength(rows, index, side):
    c = rows[index]
    atr = _sd_atr(rows, index)
    if atr <= 0:
        return False, 0.0, None
    o, h, lo, close = (float(c[k]) for k in ("open", "high", "low", "close"))
    rng = max(h - lo, 1e-12)
    body = abs(close - o)
    body_atr = body / atr
    close_loc = (close - lo) / rng
    vol_ratio = _sd_volume_ratio(rows, index)
    # User's requested high-volume breakout: body-only displacement is not enough.
    # Volume is compared with the median of the previous 20 closed candles (current candle excluded).
    volume_confirmed = (vol_ratio is not None and vol_ratio >= SD_BOS_VOL_RATIO
                         and body_atr >= SD_BOS_BODY_ATR)
    if side == "LONG":
        ok = close > o and close_loc >= 0.60 and volume_confirmed
    else:
        ok = close < o and close_loc <= 0.40 and volume_confirmed
    return ok, body_atr, vol_ratio


def _sd_structure_events(rows, pivot_highs, pivot_lows):
    """Find breakouts on the first candle that touches a confirmed swing level.
    A wick-only first contact consumes that breakout attempt and is not a BOS.
    """
    events = []
    n = len(rows)
    for p in pivot_highs[-45:]:
        start = max(p["confirm_i"] + 1, p["i"] + 1)
        for j in range(start, n):
            r = rows[j]
            if float(r["high"]) >= p["price"]:
                close = float(r["close"]); op = float(r["open"])
                # The first contact must be a directional body close above the level.
                if close > p["price"] and close > op:
                    strong, body_atr, vol_ratio = _sd_breakout_strength(rows, j, "LONG")
                    if strong:
                        prior_lows = [x for x in pivot_lows if x["confirm_i"] <= j and p["i"] < x["i"] < j]
                        origin = prior_lows[-1] if prior_lows else next(
                            (x for x in reversed(pivot_lows) if x["confirm_i"] <= j and x["i"] < p["i"]), None
                        )
                        if origin:
                            events.append({"side": "LONG", "index": j, "level": p["price"],
                                           "pivot": p, "origin": origin, "body_atr": body_atr,
                                           "volume_ratio": vol_ratio})
                # First contact consumes the level, even when it was wick-only or weak.
                break
    for p in pivot_lows[-45:]:
        start = max(p["confirm_i"] + 1, p["i"] + 1)
        for j in range(start, n):
            r = rows[j]
            if float(r["low"]) <= p["price"]:
                close = float(r["close"]); op = float(r["open"])
                if close < p["price"] and close < op:
                    strong, body_atr, vol_ratio = _sd_breakout_strength(rows, j, "SHORT")
                    if strong:
                        prior_highs = [x for x in pivot_highs if x["confirm_i"] <= j and p["i"] < x["i"] < j]
                        origin = prior_highs[-1] if prior_highs else next(
                            (x for x in reversed(pivot_highs) if x["confirm_i"] <= j and x["i"] < p["i"]), None
                        )
                        if origin:
                            events.append({"side": "SHORT", "index": j, "level": p["price"],
                                           "pivot": p, "origin": origin, "body_atr": body_atr,
                                           "volume_ratio": vol_ratio})
                break
    return sorted(events, key=lambda e: e["index"])


def _sd_reaction_confirm(rows, index, side, atr=None):
    if index <= 0:
        return False
    c, prev = rows[index], rows[index - 1]
    o, h, lo, close = (float(c[k]) for k in ("open", "high", "low", "close"))
    rng = max(h - lo, 1e-12)
    body_atr = abs(close - o) / max(float(atr or _sd_atr(rows, index)), 1e-12)
    close_loc = (close - lo) / rng
    if side == "LONG":
        return close > o and close_loc >= 0.58 and (
            body_atr >= SD_REACTION_BODY_ATR or close > float(prev["high"])
        )
    return close < o and close_loc <= 0.42 and (
        body_atr >= SD_REACTION_BODY_ATR or close < float(prev["low"])
    )


def _sd_overlaps(row, lo, hi):
    return float(row["low"]) <= float(hi) and float(row["high"]) >= float(lo)


def _sd_build_fvg_zones(rows, start_index=0, max_zones=5):
    zones = []
    start = max(2, int(start_index), len(rows) - SD_FVG_LOOKBACK)
    n = len(rows)
    for i in range(start, n):
        a, c = rows[i-2], rows[i]
        # Bullish three-candle imbalance.
        if float(c["low"]) > float(a["high"]):
            lo, hi = float(a["high"]), float(c["low"])
            touch_indices = [j for j in range(i + 1, n - 1) if _sd_overlaps(rows[j], lo, hi)]
            touched_too_early = bool(touch_indices and touch_indices[0] < n - 2)
            if not touched_too_early:
                zones.append({"type": "FVG_BULL", "lo": lo, "hi": hi,
                              "start_ts": int(a["ts"]), "created_ts": int(c["ts"]),
                              "label": "BULLISH FVG", "side": "LONG", "created_i": i})
        # Bearish three-candle imbalance.
        if float(c["high"]) < float(a["low"]):
            lo, hi = float(c["high"]), float(a["low"])
            touch_indices = [j for j in range(i + 1, n - 1) if _sd_overlaps(rows[j], lo, hi)]
            touched_too_early = bool(touch_indices and touch_indices[0] < n - 2)
            if not touched_too_early:
                zones.append({"type": "FVG_BEAR", "lo": lo, "hi": hi,
                              "start_ts": int(a["ts"]), "created_ts": int(c["ts"]),
                              "label": "BEARISH FVG", "side": "SHORT", "created_i": i})
    return zones[-max_zones:]


def _sd_build_ob_zones(rows, start_index=0, max_zones=5):
    zones = []
    n = len(rows)
    start = max(0, int(start_index), n - SD_OB_LOOKBACK - 4)
    for k in range(start, n - 4):
        candle = rows[k]
        o, h, lo, close = (float(candle[x]) for x in ("open", "high", "low", "close"))
        atr = _sd_atr(rows, k)
        if atr <= 0:
            continue
        nxt = rows[k+1:k+4]
        # Bullish OB: last bearish candle before a confirmed impulsive move through its high.
        if close < o:
            max_h = max(float(x["high"]) for x in nxt)
            confirmed = any(float(x["close"]) > h for x in nxt) and (max_h - lo) >= 1.35 * atr
            if confirmed:
                invalid = any(float(x["close"]) < lo for x in rows[k+4:n-1])
                if not invalid:
                    zones.append({"type": "OB_BULL", "lo": lo, "hi": h,
                                  "start_ts": int(candle["ts"]), "created_ts": int(nxt[-1]["ts"]),
                                  "label": "BULLISH ORDER BLOCK", "side": "LONG", "created_i": k+3})
        # Bearish OB: last bullish candle before an impulsive move through its low.
        if close > o:
            min_l = min(float(x["low"]) for x in nxt)
            confirmed = any(float(x["close"]) < lo for x in nxt) and (h - min_l) >= 1.35 * atr
            if confirmed:
                invalid = any(float(x["close"]) > h for x in rows[k+4:n-1])
                if not invalid:
                    zones.append({"type": "OB_BEAR", "lo": lo, "hi": h,
                                  "start_ts": int(candle["ts"]), "created_ts": int(nxt[-1]["ts"]),
                                  "label": "BEARISH ORDER BLOCK", "side": "SHORT", "created_i": k+3})
    return zones[-max_zones:]


SD_TARGET_MIN_R = 1.5   # En yakın karşı swing en az 1.5R mesafede değilse kurulum reddedilir; yakın engel atlanmaz.
SD_NEAR_BLOCK_R = 1.0   # v2: en yakın karşı swing stop mesafesinin bu katından yakınsa kurulum yine ATLANIR (v1: ~2R idi).


IFVG_NEAR_BLOCK_R = 0.2   # v3.2: IFVG motoru icin yakin-engel esigi (S&D 1.0R kalir). Sweep donusunde karsi swing dogal olarak yakindir.
IFVG_TARGET_MIN_R = 2.0   # v3.2: IFVG motoru, stop mesafesinin en az bu kati uzaktaki ilk karsi swing'i hedefler; yakin swing'leri atlar.


def _sd_recent_liquidity(pivot_highs, pivot_lows, entry, side, atr, risk_est=None, engine_id=None):
    """S&D: en yakin karsi swing hedeftir, yakinsa kurulum reddedilir. IFVG (v3.2): cok yakin (<0.7R) ise red,
    degilse >=1.5R uzaktaki ilk swing hedeftir; yoksa ATR yedegi."""
    if engine_id == "LIQUIDITY_IFVG":
        rk = max(float(risk_est or 0.0), 0.0)
        if side == "LONG":
            cands = sorted(p["price"] for p in pivot_highs if p["price"] > entry * 1.0005)
            if cands and rk and cands[0] - entry < IFVG_NEAR_BLOCK_R * rk:
                return None, "YAKIN KARŞI LİKİDİTE / DİRENÇ ENGELİ"
            far = [x for x in cands if x - entry >= IFVG_TARGET_MIN_R * rk]
            if far:
                return far[0], "ÜST LİKİDİTE / SWING HIGH (yeterince uzak ilk)"
            return entry + 2.8 * atr, "ATR YEDEK HEDEFİ (UZAK SWING YOK)"
        cands = sorted((p["price"] for p in pivot_lows if p["price"] < entry * 0.9995), reverse=True)
        if cands and rk and entry - cands[0] < IFVG_NEAR_BLOCK_R * rk:
            return None, "YAKIN KARŞI LİKİDİTE / DESTEK ENGELİ"
        far = [x for x in cands if entry - x >= IFVG_TARGET_MIN_R * rk]
        if far:
            return far[0], "ALT LİKİDİTE / SWING LOW (yeterince uzak ilk)"
        return entry - 2.8 * atr, "ATR YEDEK HEDEFİ (UZAK SWING YOK)"
    min_dist = max(float(risk_est or 0.0) * SD_TARGET_MIN_R, 0.0)
    near_block = max(float(risk_est or 0.0) * SD_NEAR_BLOCK_R, 0.0)
    if side == "LONG":
        candidates = sorted(p["price"] for p in pivot_highs if p["price"] > entry * 1.0005)
        if candidates:
            nearest = candidates[0]
            distance = nearest - entry
            if near_block and distance < near_block:
                return None, "YAKIN KARŞI LİKİDİTE / DİRENÇ ENGELİ"
            if min_dist and distance < min_dist:
                return None, "EN YAKIN KARŞI LİKİDİTE 1.5R ALTINDA"
            return nearest, "EN YAKIN ÜST LİKİDİTE / SWING HIGH"
        return entry + 2.8 * atr, "ATR YEDEK HEDEFİ (YAKIN SWING BULUNAMADI)"
    candidates = sorted((p["price"] for p in pivot_lows if p["price"] < entry * 0.9995), reverse=True)
    if candidates:
        nearest = candidates[0]
        distance = entry - nearest
        if near_block and distance < near_block:
            return None, "YAKIN KARŞI LİKİDİTE / DESTEK ENGELİ"
        if min_dist and distance < min_dist:
            return None, "EN YAKIN KARŞI LİKİDİTE 1.5R ALTINDA"
        return nearest, "EN YAKIN ALT LİKİDİTE / SWING LOW"
    return entry - 2.8 * atr, "ATR YEDEK HEDEFİ (YAKIN SWING BULUNAMADI)"


def _sd_equal_liquidity(pivots, kind, atr):
    if len(pivots) < 2 or atr <= 0:
        return []
    recent = pivots[-12:]
    out = []
    for i in range(len(recent)):
        cluster = [p for p in recent if abs(p["price"] - recent[i]["price"]) <= 0.20 * atr]
        uniq = {p["i"] for p in cluster}
        if len(uniq) >= 2:
            price = sum(p["price"] for p in cluster) / len(cluster)
            if not any(abs(x["price"] - price) <= 0.12 * atr for x in out):
                out.append({"type": "EQUAL_HIGH" if kind == "HIGH" else "EQUAL_LOW",
                            "price": price, "label": "EQH LIQUIDITY" if kind == "HIGH" else "EQL LIQUIDITY",
                            "ts": cluster[0]["ts"]})
    return out[:2]


def _sd_make_candidate(meta, tf, rows, setup, annotations, atr, engine_id="SUPPLY_DEMAND"):
    side = setup["side"]
    entry = float(rows[-1]["close"])
    main_zone = setup["entry_zone"]
    event = setup["event"]
    current_index = len(rows) - 1
    touch_index = max(0, min(current_index, int(setup.get("touch_index", current_index))))
    buffer = max(atr * SD_ZONE_BUFFER_ATR, entry * 0.0005)
    # Stop is anchored to the actual rejection wick and post-BOS swing structure, not an
    # unrelated pre-break swing from far behind the entry. For FVG/OB fallback, also
    # respect the outer edge of the selected zone.
    if side == "LONG":
        reaction_extreme = min(float(r["low"]) for r in rows[touch_index:current_index + 1])
        post_break_swings = [p["price"] for p in setup["pivot_lows"]
                             if p["i"] >= event["index"] and p["confirm_i"] <= current_index]
        anchors = [reaction_extreme] + post_break_swings
        if str(main_zone.get("type", "")).startswith(("FVG_", "OB_", "IFVG_")):
            anchors.append(float(main_zone["lo"]))
        if setup.get("liquidity_sweep_extreme") is not None:
            anchors.append(float(setup["liquidity_sweep_extreme"]))
        structural = min(anchors) - buffer
        stop_basis = "Retest tepki fitilinin dibi ve BOS sonrası swing low"
        if str(main_zone.get("type", "")).startswith(("FVG_", "OB_")):
            stop_basis = "Seçilen FVG/Order Block alt sınırı ve retest fitilinin dibi"
        if str(main_zone.get("type", "")).startswith("IFVG_"):
            stop_basis = "Likidite süpürmesi dibi, IFVG alt sınırı ve retest fitili"
    else:
        reaction_extreme = max(float(r["high"]) for r in rows[touch_index:current_index + 1])
        post_break_swings = [p["price"] for p in setup["pivot_highs"]
                             if p["i"] >= event["index"] and p["confirm_i"] <= current_index]
        anchors = [reaction_extreme] + post_break_swings
        if str(main_zone.get("type", "")).startswith(("FVG_", "OB_", "IFVG_")):
            anchors.append(float(main_zone["hi"]))
        if setup.get("liquidity_sweep_extreme") is not None:
            anchors.append(float(setup["liquidity_sweep_extreme"]))
        structural = max(anchors) + buffer
        stop_basis = "Retest tepki fitilinin tepesi ve BOS sonrası swing high"
        if str(main_zone.get("type", "")).startswith(("FVG_", "OB_")):
            stop_basis = "Seçilen FVG/Order Block üst sınırı ve retest fitilinin tepesi"
        if str(main_zone.get("type", "")).startswith("IFVG_"):
            stop_basis = "Likidite süpürmesi tepesi, IFVG üst sınırı ve retest fitili"
    risk_est = max(abs(entry - structural), MIN_STOP_ATR * atr)
    struct_target, target_reason = _sd_recent_liquidity(
        setup["pivot_highs"], setup["pivot_lows"], entry, side, atr, risk_est=risk_est,
        engine_id=engine_id,
    )
    if struct_target is None:
        annotations["status"] = "KURULUM TEYİDİ VAR · KARŞI YÖNDE ÇOK YAKIN SWING ENGELİ · PAPER SİNYALİ YOK"
        annotations["entry_reason"] = setup.get("entry_reason", "")
        return None
    room_unknown = target_reason.startswith("ATR YEDEK")
    plan = plan_trade_levels(side, entry, structural, struct_target, atr, tf,
                             struct_known=not room_unknown)
    if plan is None:
        annotations["status"] = "KURULUM TEYİDİ VAR · STOP / LİKİDİTE / MALİYET-SONRASI RİSK-GETİRİ PLANI UYGUN DEĞİL · PAPER SİNYALİ YOK"
        annotations["entry_reason"] = setup.get("entry_reason", "")
        annotations["stop_reason"] = "Yapısal retest seviyesi, ATR/stop sınırı, karşı likidite mesafesi veya maliyet sonrası risk-getiri koşullarından en az biri uygun değil."
        annotations["target_reason"] = "Karşı likidite veya hedef mesafesi yeterli olmadığı için işlem planı kabul edilmedi."
        return None
    stop = float(plan["stop"])
    target = float(plan["target"])
    last = rows[-1]
    signal_ts = int(last["ts"]) + int(TF_SEC[tf] * 1000)
    signal_kind = setup["entry_type"]
    entry_reason = setup["entry_reason"]
    fvg_state = "VAR" if setup["fvg_zones"] else "YOK"
    ob_state = "VAR" if setup["ob_zones"] else "YOK"
    is_ifvg_engine = engine_id == "LIQUIDITY_IFVG"
    structural_distance = abs(entry - structural)
    final_distance = float(plan["risk"])
    sl_adjust_note = (" Nihai PAPER stop, minimum ATR/yüzde ve maliyet-risk kuralları nedeniyle yapısal referanstan daha uzağa genişletildi."
                      if final_distance > structural_distance + max(1e-9, atr * 0.01) else "")
    sl_reason = (f"{stop_basis}; yapısal referans {rp(structural)}; nihai PAPER stop {rp(stop)} "
                 f"({plan['risk_pct']:.2f}% / {final_distance / max(atr, 1e-9):.2f} ATR); "
                 f"{SD_ZONE_BUFFER_ATR:.2f} ATR tampon.{sl_adjust_note} Bu seviye aşılırsa giriş yapısı geçersiz sayılır.")
    target_reason_full = f"{target_reason}; PAPER planı maliyet sonrası hedef/riske göre ölçeklendi."
    zone_name = "DEMAND" if side == "LONG" else "SUPPLY"
    entry_zone_type = str(main_zone.get("type") or zone_name)
    entry_zone_info = {
        "type": entry_zone_type, "lo": rp(float(main_zone["lo"])), "hi": rp(float(main_zone["hi"])),
        "label": str(main_zone.get("label") or f"{entry_zone_type} · ENTRY ZONE"),
        "start_ts": int(main_zone["start_ts"]), "end_ts": int(signal_ts),
    }
    structure_zone = setup.get("structure_zone") or main_zone
    sd_zone_info = {
        "type": zone_name, "lo": rp(float(structure_zone["lo"])), "hi": rp(float(structure_zone["hi"])),
        "label": f"{zone_name} · MARKET STRUCTURE BOX",
        "start_ts": int(structure_zone["start_ts"]), "end_ts": int(signal_ts),
    }
    annotations = dict(annotations or {})
    annotations.setdefault("zones", [])
    annotations.setdefault("levels", [])
    annotations.setdefault("markers", [])
    # Keep the actual entry zone visible even if it is not among the newest generic zone boxes.
    if not any(z.get("type") == zone_name and z.get("lo") == sd_zone_info["lo"] for z in annotations["zones"]):
        annotations["zones"].append(sd_zone_info)
    if not any(z.get("type") == entry_zone_type and z.get("lo") == entry_zone_info["lo"] for z in annotations["zones"]):
        annotations["zones"].append(entry_zone_info)
    annotations["markers"].extend([
        {"type": "ENTRY", "ts": int(last["ts"]), "price": rp(entry), "label": f"ENTRY · {signal_kind}", "side": side},
        {"type": "STOP", "ts": int(last["ts"]), "price": rp(stop), "label": "STOP LOSS", "side": side},
        {"type": "TP1", "ts": int(last["ts"]), "price": rp(plan["tp1"]), "label": "TP1", "side": side},
        {"type": "TP2", "ts": int(last["ts"]), "price": rp(plan["tp2"]), "label": "TP2", "side": side},
        {"type": "TP3", "ts": int(last["ts"]), "price": rp(plan["tp3"]), "label": "TP3", "side": side},
        {"type": signal_kind, "ts": int(last["ts"]), "price": rp(entry), "label": signal_kind, "side": side},
    ])
    # IFVG analysis already stored its exact MSS candle marker; S&D adds its BOS marker here.
    if not is_ifvg_engine:
        annotations["markers"].append({"type": "BOS", "ts": int(rows[event["index"]]["ts"]),
                                        "price": rp(event["level"]), "label": "BOS", "side": side})
    annotations["status"] = f"SİNYAL: {signal_kind} · {side}"
    annotations["fvg_status"] = f"{'IFVG' if is_ifvg_engine else 'FVG'}: {fvg_state}"
    annotations["ob_status"] = f"ORDER BLOCK: {ob_state}"
    if is_ifvg_engine:
        annotations["ifvg_status"] = f"IFVG: {fvg_state}"
        annotations["sweep_status"] = "LIKİDİTE SÜPÜRMESİ: DOĞRULANDI"
    annotations["supply_demand_status"] = f"{zone_name}: {rp(structure_zone['lo'])} – {rp(structure_zone['hi'])}"
    annotations["entry_zone_status"] = f"GİRİŞ BÖLGESİ {entry_zone_type}: {rp(main_zone['lo'])} – {rp(main_zone['hi'])}"
    annotations["levels"].append({"type": "LIQUIDITY_TARGET", "price": rp(struct_target),
                                  "ts": int(last["ts"]), "label": f"OLASI LİKİDİTE HEDEFİ · {target_reason}"})
    if is_ifvg_engine:
        annotations["levels"].append({"type": "SWEPT_LIQUIDITY", "price": rp(float(event.get("sweep_level", entry))),
                                      "ts": int(rows[int(event.get("sweep_index", event["index"]))]["ts"]),
                                      "label": "SÜPÜRÜLEN LİKİDİTE SEVİYESİ"})
    annotations["entry_reason"] = entry_reason
    annotations["stop_reason"] = sl_reason
    annotations["target_reason"] = target_reason_full
    annotations["signal_ts"] = signal_ts

    identity_text = f"{engine_id}|{meta['id']}|{tf}|{side}|{signal_kind}|{event['index']}|{event['pivot']['ts']}|{signal_ts}"
    candidate_id = ("IFVG-" if is_ifvg_engine else "SD-") + hashlib.sha256(identity_text.encode("utf-8")).hexdigest()[:30]
    local_time = datetime.fromtimestamp(signal_ts / 1000.0)
    concepts = (["LIQUIDITY SWEEP", "MARKET STRUCTURE SHIFT", "MSS", "IFVG RETEST", signal_kind,
                 f"IFVG {fvg_state}", "LIKIDITE HEDEFİ"] if is_ifvg_engine else
                ["SUPPLY & DEMAND", "MARKET STRUCTURE", "BOS", signal_kind,
                 f"FVG {fvg_state}", f"ORDER BLOCK {ob_state}", "LIKIDITE ANALİZİ"])
    if setup.get("aux_30m"):
        concepts.append("30M YARDIMCI TEYİT")
    fvg_note = ", ".join(z["label"] for z in setup["fvg_zones"][:2]) if setup["fvg_zones"] else "bulunamadı"
    ob_note = ", ".join(z["label"] for z in setup["ob_zones"][:2]) if setup["ob_zones"] else "bulunamadı"
    reason = (
        f"{STRATEGY_LABELS.get(engine_id, engine_id)} / {tf}: {signal_kind} girişi. {entry_reason} "
        f"{('MSS' if is_ifvg_engine else 'BOS')} seviyesi {rp(event['level'])}; mum gövdesiyle kapanış ve hacim/displacement kontrolünü geçti. "
        f"Ana bölge {rp(main_zone['lo'])}–{rp(main_zone['hi'])}. FVG: {fvg_note}. Order Block: {ob_note}. "
        f"Likidite hedefi {rp(struct_target)} ({target_reason}). Stop gerekçesi: {sl_reason} "
        f"PAPER planı: stop %{plan['risk_pct']:.2f} / yaklaşık -${plan['loss_usd']:.2f}; "
        f"TP1 {rp(plan['tp1'])}, TP2 {rp(plan['tp2'])}, TP3 {rp(plan['tp3'])}. "
        "Bu deneysel PAPER motorudur; kârlılık doğrulanmış değildir."
    )
    return {
        "id": candidate_id, "candidate_id": candidate_id,
        "binding_id": f"PRO-BOT-{engine_id}-{tf}-{signal_kind}",
        "experiment_id": f"{engine_id}-{tf}-{signal_kind}",
        "run_id": f"PRO-BOT-{engine_id}-PAPER-V3-UNVALIDATED",
        "symbol": meta["id"], "pair": meta.get("pair") or swap_to_pair(meta["id"]),
        "provider": "OKX GLOBAL SWAP", "tf": tf,
        "tf_chain": f"{STRATEGY_LABELS[engine_id]} · {tf} · {signal_kind}",
        "side": side, "entry": rp(entry), "sl": rp(stop), "sl_orig": rp(stop),
        "tp1": rp(plan["tp1"]), "tp2": rp(plan["tp2"]), "tp3": rp(plan["tp3"]),
        "staged": True, "target_price": rp(target), "target_source": target_reason,
        "target_r": round(float(plan["target_r"]), 4), "rr": round(float(plan["target_r"]), 3),
        "rr1": round(float(plan["tp1_r"]), 4), "rr2": round(float(plan["tp2_r"]), 4),
        "rr_levels": {"tp1": round(float(plan["tp1_r"]), 4), "tp2": round(float(plan["tp2_r"]), 4), "tp3": round(float(plan["tp3_r"]), 4)},
        "sl_struct": rp(structural), "target_struct": rp(struct_target),
        "account_usd": ACCOUNT_USD, "risk_usd": ACCOUNT_RISK_USD,
        "position_usd": round(plan["position_usd"], 2), "plan_leverage": round(plan["plan_leverage"], 2),
        "plan_loss_usd": round(plan["loss_usd"], 2), "plan_win_usd": round(plan["win_usd"], 2),
        "risk_pct": round(plan["risk_pct"], 4), "risk_multiplier": 1.0,
        "risk_pct_suggested": round(plan["risk_pct"], 4),
        "cost_r": round(plan["cost_r"], 4), "cost_pct_est": round(plan["cost_pct"], 4),
        "cost_source": "Panelin tahmini round-trip maliyet + funding varsayımı; gerçek ücret/funding değildir.",
        "room_r": round(plan["target_r"], 3), "room_unknown": bool(room_unknown),
        "pot_pct": round(plan["target_pct"], 3), "room_price": rp(target),
        "atr_value": rp(atr), "breakout_body_atr": round(float(event.get("body_atr") or 0.0), 3),
        "breakout_volume_ratio": round(float(event.get("volume_ratio") or 0.0), 3),
        "score": round(event["body_atr"] * 10 + (event.get("volume_ratio") or 1.0), 2),
        "confirmations": 1 + int(bool(setup.get("fvg_zones"))) + int(bool(setup.get("ob_zones"))) + int(bool(setup.get("aux_30m"))),
        "grp_matched": [engine_id], "grp_ver": 1,
        "abcd_groups": {engine_id: [STRATEGY_LABELS[engine_id], signal_kind]}, "abcd_code": engine_id,
        "missing_by_group": {}, "concepts": concepts,
        "regime": STRATEGY_LABELS[engine_id], "ai_reason": reason,
        "entry_reason": entry_reason, "stop_reason": sl_reason, "target_reason": target_reason_full,
        "invalidation": sl_reason, "validity_status": "GEÇERLİ · DENEYSEL PAPER",
        "fvg_align": bool(setup.get("fvg_zones")), "ob_align": bool(setup.get("ob_zones")),
        "fvg_status": fvg_state, "ob_status": ob_state,
        "supply_demand_zone": sd_zone_info,
        "entry_zone": entry_zone_info,
        "liquidity_target": rp(struct_target), "liquidity_target_reason": target_reason,
        "chart_annotations": annotations,
        "time": local_time.strftime("%H:%M:%S"), "date_time": local_time.strftime("%d.%m.%Y %H:%M:%S"),
        "created_ts_ms": now_ms(), "candle_ts": int(last["ts"]),
        "last_processed_candle_ts": int(last["ts"]), "status": "BEKLIYOR", "stage": 0, "pnl_r": 0.0,
        "mode": f"{engine_id}_ACTIVE_PAPER", "expected_net_r_est": None,
        "expected_net_r_sample": 0, "expected_net_r_is_calibrated": False,
        "strategy_engine": engine_id, "strategy_id": engine_id,
        "strategy_label": STRATEGY_LABELS[engine_id], "entry_variant": signal_kind,
        "strategy_setup_id": f"{event['pivot']['ts']}-{event['index']}",
        "signal_ts_ms": signal_ts, "source_event_ts_ms": int(rows[event["index"]]["ts"]),
        "profile_id": PRO_STRATEGY_PROFILE_ID, "profile_status": PRO_STRATEGY_PROFILE_STATUS,
        "profile_sha256": PRO_STRATEGY_PROFILE_SHA256, "forward_preview": False,
        "max_hold_bars": expire_candles_for_tf(tf), "entry_timeout_bars": 2,
        "engine_state": ("SWEEP_MSS_IFVG_RETEST_ENTRY" if is_ifvg_engine else "VOLUME_BOS_RETEST_OR_FVG_OB_ENTRY"), "plan_kwargs": {},
    }


def _sd_first_touch_index(rows, start_index, end_index, zone_lo, zone_hi):
    start = max(0, int(start_index))
    end = min(len(rows) - 1, int(end_index))
    for idx in range(start, end + 1):
        if _sd_overlaps(rows[idx], zone_lo, zone_hi):
            return idx
    return None


def _sd_zone_not_invalidated(rows, touch_index, side, zone_lo, zone_hi):
    for row in rows[max(0, int(touch_index)):]:
        close = float(row["close"])
        if side == "LONG" and close < float(zone_lo):
            return False
        if side == "SHORT" and close > float(zone_hi):
            return False
    return True


SD_FUNNEL = {"analiz": 0, "taze_BOS": 0, "bolge_temasi": 0, "teyit_retest": 0, "teyit_fvg_ob": 0, "plan_reddi": 0, "sinyal": 0}
_SD_FUNNEL_LAST = [0.0]


def _sd_funnel(key):
    SD_FUNNEL[key] = SD_FUNNEL.get(key, 0) + 1
    if time.time() - _SD_FUNNEL_LAST[0] > 900:
        _SD_FUNNEL_LAST[0] = time.time()
        log.info("S&D HUNI (baslangictan beri): %s", SD_FUNNEL)


def _sd_analyze_tf(meta, tf, rows, allow_signal=True):
    rows = [r for r in (rows or []) if r.get("closed", True)][-500:]
    empty = {"zones": [], "levels": [], "markers": [], "status": "YETERLİ YAPI VERİSİ BEKLENİYOR",
             "fvg_status": "FVG: YOK", "ob_status": "ORDER BLOCK: YOK",
             "supply_demand_status": "AKTİF SUPPLY/DEMAND KUTUSU YOK"}
    if len(rows) < 80:
        return None, empty
    pivot_highs, pivot_lows = _sd_pivots(rows)
    atr = _sd_atr(rows)
    if atr <= 0:
        return None, empty
    events = _sd_structure_events(rows, pivot_highs, pivot_lows)
    max_age = SD_BOS_MAX_AGE.get(tf, 30)
    events = [e for e in events if 0 <= len(rows) - 1 - e["index"] <= max_age]
    event = events[-1] if events else None
    _sd_funnel("analiz")
    if event:
        _sd_funnel("taze_BOS")
    fvg_start = max(0, event["index"] - 2) if event else max(0, len(rows) - SD_FVG_LOOKBACK)
    ob_start = max(0, event["index"] - 2) if event else max(0, len(rows) - SD_OB_LOOKBACK)
    fvg_zones = _sd_build_fvg_zones(rows, fvg_start, 4)
    ob_zones = _sd_build_ob_zones(rows, ob_start, 4)
    levels = []
    for p in pivot_highs[-5:]:
        levels.append({"type": "LIQUIDITY_HIGH", "price": rp(p["price"]), "ts": p["ts"],
                       "label": "SWING HIGH / DİRENÇ / BUY-SIDE LIQUIDITY"})
    for p in pivot_lows[-5:]:
        levels.append({"type": "LIQUIDITY_LOW", "price": rp(p["price"]), "ts": p["ts"],
                       "label": "SWING LOW / DESTEK / SELL-SIDE LIQUIDITY"})
    levels.extend(_sd_equal_liquidity(pivot_highs, "HIGH", atr))
    levels.extend(_sd_equal_liquidity(pivot_lows, "LOW", atr))
    zones = []
    end_ts = int(rows[-1]["ts"]) + int(TF_SEC.get(tf, 3600) * 1000)
    for z in fvg_zones:
        zones.append({"type": z["type"], "lo": rp(z["lo"]), "hi": rp(z["hi"]),
                      "start_ts": z["start_ts"], "end_ts": end_ts, "label": z["label"]})
    for z in ob_zones:
        zones.append({"type": z["type"], "lo": rp(z["lo"]), "hi": rp(z["hi"]),
                      "start_ts": z["start_ts"], "end_ts": end_ts, "label": z["label"]})
    markers = []
    if event:
        origin = event["origin"]
        if event["side"] == "LONG":
            zone_lo, zone_hi = float(origin["price"]), float(event["level"])
            zone_type, zone_label = "DEMAND", "DEMAND · BOS SONRASI GERİ ÇEKİLME KUTUSU"
        else:
            zone_lo, zone_hi = float(event["level"]), float(origin["price"])
            zone_type, zone_label = "SUPPLY", "SUPPLY · BOS SONRASI GERİ ÇEKİLME KUTUSU"
        if zone_hi > zone_lo:
            setup_zone = {"type": zone_type, "lo": zone_lo, "hi": zone_hi,
                          "start_ts": int(origin["ts"]), "end_ts": end_ts, "label": zone_label}
            zones.insert(0, {**setup_zone, "lo": rp(zone_lo), "hi": rp(zone_hi)})
            markers.append({"type": "BOS", "ts": int(rows[event["index"]]["ts"]),
                            "price": rp(event["level"]), "label": f"BOS {event['side']}", "side": event["side"]})
            age = len(rows) - 1 - event["index"]
            status = f"{event['side']} BOS doğrulandı · {age} mum önce · geri çekilme / alternatif bölge bekleniyor"
            annotations = {"zones": zones[:14], "levels": levels[-14:], "markers": markers,
                           "status": status, "fvg_status": f"FVG: {'VAR' if fvg_zones else 'YOK'}",
                           "ob_status": f"ORDER BLOCK: {'VAR' if ob_zones else 'YOK'}",
                           "supply_demand_status": f"{zone_type}: {rp(zone_lo)} – {rp(zone_hi)}"}
            candidate = None
            setup = None
            current_index = len(rows) - 1
            current = rows[current_index]
            main_touch_index = _sd_first_touch_index(rows, event["index"] + 1, current_index, zone_lo, zone_hi)
            main_touch_recent = main_touch_index is not None and current_index - main_touch_index <= 3
            main_zone_valid = (main_touch_index is not None and
                               _sd_zone_not_invalidated(rows, main_touch_index, event["side"], zone_lo, zone_hi))
            if (allow_signal and tf in ALL_SCAN_TFS and main_touch_recent and main_zone_valid
                    and _sd_reaction_confirm(rows, current_index, event["side"], atr)):
                setup = {"side": event["side"], "entry_type": "RETEST", "entry_zone": setup_zone,
                         "structure_zone": setup_zone, "touch_index": main_touch_index,
                         "entry_reason": f"Fiyat {zone_type} kutusuna ilk kez geri çekildi (son 3 kapanmış mum içinde) ve yönlü rejection/displacement teyidi verdi.",
                         "event": event, "pivot_highs": pivot_highs, "pivot_lows": pivot_lows,
                         "fvg_zones": [z for z in fvg_zones if z["side"] == event["side"]],
                         "ob_zones": [z for z in ob_zones if z["side"] == event["side"]]}
            # Main S/D retest is preferred. If it did not confirm, use only a fresh post-BOS FVG/OB
            # whose first touch was recent, and require a directional confirmation candle.
            if allow_signal and tf in ALL_SCAN_TFS and setup is None:
                side = event["side"]
                touching_fvg = []
                touching_ob = []
                for z in fvg_zones:
                    if z["side"] != side or z["created_i"] <= event["index"] or z["created_i"] >= current_index:
                        continue
                    first_touch = _sd_first_touch_index(rows, z["created_i"] + 1, current_index, z["lo"], z["hi"])
                    recent = first_touch is not None and current_index - first_touch <= 3
                    valid = first_touch is not None and _sd_zone_not_invalidated(rows, first_touch, side, z["lo"], z["hi"])
                    if recent and valid and _sd_reaction_confirm(rows, current_index, side, atr):
                        touching_fvg.append({**z, "touch_index": first_touch})
                for z in ob_zones:
                    if z["side"] != side or z["created_i"] <= event["index"] or z["created_i"] >= current_index:
                        continue
                    first_touch = _sd_first_touch_index(rows, z["created_i"] + 1, current_index, z["lo"], z["hi"])
                    recent = first_touch is not None and current_index - first_touch <= 3
                    valid = first_touch is not None and _sd_zone_not_invalidated(rows, first_touch, side, z["lo"], z["hi"])
                    if recent and valid and _sd_reaction_confirm(rows, current_index, side, atr):
                        touching_ob.append({**z, "touch_index": first_touch})
                if touching_fvg or touching_ob:
                    chosen = touching_fvg[0] if touching_fvg else touching_ob[0]
                    both = bool(touching_fvg and touching_ob)
                    etype = "FVG+OB" if both else ("FVG" if touching_fvg else "ORDER_BLOCK")
                    label = "FVG ve Order Block bölgesine ilk temas sonrası teyit" if both else (
                        "FVG bölgesine ilk temas sonrası yönlü rejection/displacement teyidi" if touching_fvg else
                        "Order Block bölgesine ilk temas sonrası yönlü rejection/displacement teyidi"
                    )
                    chosen_zone = {"type": chosen["type"],
                                   "lo": float(chosen["lo"]), "hi": float(chosen["hi"]),
                                   "start_ts": int(chosen["start_ts"]), "end_ts": end_ts,
                                   "label": f"{etype} ALTERNATİF GİRİŞ BÖLGESİ"}
                    setup = {"side": side, "entry_type": etype, "entry_zone": chosen_zone,
                             "structure_zone": setup_zone, "touch_index": chosen["touch_index"],
                             "entry_reason": f"Ana Supply/Demand retesti giriş teyidi vermedi; fiyat yeni oluşmuş {label}.",
                             "event": event, "pivot_highs": pivot_highs, "pivot_lows": pivot_lows,
                             "fvg_zones": [z for z in fvg_zones if z["side"] == side],
                             "ob_zones": [z for z in ob_zones if z["side"] == side]}
                    markers.append({"type": etype, "ts": int(current["ts"]), "price": rp(float(current["close"])),
                                    "label": etype, "side": side})
            if main_touch_index is not None and main_touch_recent:
                _sd_funnel("bolge_temasi")
            if setup is not None:
                _sd_funnel("teyit_retest" if setup["entry_type"] == "RETEST" else "teyit_fvg_ob")
                candidate = _sd_make_candidate(meta, tf, rows, setup, annotations, atr)
                _sd_funnel("sinyal" if candidate else "plan_reddi")
                if candidate:
                    annotations = candidate["chart_annotations"]
                    annotations["entry_reason"] = setup["entry_reason"]
                    candidate["chart_annotations"] = annotations
                    candidate["entry_reason"] = setup["entry_reason"]
            elif main_touch_recent and main_zone_valid:
                touch_row = rows[main_touch_index]
                annotations["status"] = "SUPPLY/DEMAND TEMASI VAR · YÖNLÜ ONAY BEKLENİYOR"
                annotations["markers"].append({"type": "ZONE_TOUCH", "ts": int(touch_row["ts"]),
                                                "price": rp(float(touch_row["close"])), "label": "BÖLGE TEMASI", "side": event["side"]})
            return candidate, annotations
    # No recent BOS: still draw current structure levels and valid FVG/OB zones, but do not manufacture a setup.
    annotations = {"zones": zones[:14], "levels": levels[-14:], "markers": markers,
                   "status": "YENİ ONAYLI MARKET STRUCTURE KIRILIMI BEKLENİYOR",
                   "fvg_status": f"FVG: {'VAR' if fvg_zones else 'YOK'}",
                   "ob_status": f"ORDER BLOCK: {'VAR' if ob_zones else 'YOK'}",
                   "supply_demand_status": "AKTİF BOS KAYNAKLI SUPPLY/DEMAND KUTUSU YOK"}
    return None, annotations



# =====================================================================
#  LIQUIDITY SWEEP -> MSS -> INVERSE FVG RETEST ENGINE (SEPARATE PAPER MODEL)
# =====================================================================
def _sd_sweep_events(rows, pivot_highs, pivot_lows, tf):
    """Confirmed swing liquidity raid: wick beyond a known level, close back inside."""
    n = len(rows)
    lookback = IFVG_SWEEP_LOOKBACK.get(tf, 24)
    atr = _sd_atr(rows)
    if atr <= 0:
        return []
    events = []
    min_penetration = IFVG_SWEEP_ATR_BUFFER * atr
    for p in pivot_highs[-35:]:
        first = None
        for j in range(max(p["confirm_i"] + 1, n - lookback), n):
            r = rows[j]
            if float(r["high"]) >= float(p["price"]) + min_penetration:
                if float(r["close"]) < float(p["price"]):
                    first = {"side": "SHORT", "sweep_index": j, "sweep_level": float(p["price"]),
                             "sweep_extreme": float(r["high"]), "sweep_pivot": p}
                break
        if first:
            events.append(first)
    for p in pivot_lows[-35:]:
        first = None
        for j in range(max(p["confirm_i"] + 1, n - lookback), n):
            r = rows[j]
            if float(r["low"]) <= float(p["price"]) - min_penetration:
                if float(r["close"]) > float(p["price"]):
                    first = {"side": "LONG", "sweep_index": j, "sweep_level": float(p["price"]),
                             "sweep_extreme": float(r["low"]), "sweep_pivot": p}
                break
        if first:
            events.append(first)
    return sorted(events, key=lambda e: e["sweep_index"])


def _sd_find_mss_after_sweep(rows, sweep, pivot_highs, pivot_lows):
    """Require a later body-close structure shift with volume-confirmed displacement."""
    side = sweep["side"]
    si = int(sweep["sweep_index"])
    if side == "SHORT":
        prior = [p for p in pivot_lows if p["i"] < si and p["confirm_i"] <= si]
        if not prior:
            return None
        broken = prior[-1]
        for j in range(si + 1, len(rows) - 0):
            r = rows[j]
            if float(r["low"]) <= float(broken["price"]):
                if float(r["close"]) < float(broken["price"]) and float(r["close"]) < float(r["open"]):
                    strong, body_atr, vol_ratio = _sd_breakout_strength(rows, j, "SHORT")
                    if strong and body_atr >= IFVG_MSS_BODY_ATR:
                        return {**sweep, "index": j, "level": float(broken["price"]),
                                "pivot": sweep["sweep_pivot"], "origin": broken,
                                "body_atr": body_atr, "volume_ratio": vol_ratio}
                # First tag of the MSS swing is decisive: a wick-only/weak close is not an MSS.
                break
    else:
        prior = [p for p in pivot_highs if p["i"] < si and p["confirm_i"] <= si]
        if not prior:
            return None
        broken = prior[-1]
        for j in range(si + 1, len(rows)):
            r = rows[j]
            if float(r["high"]) >= float(broken["price"]):
                if float(r["close"]) > float(broken["price"]) and float(r["close"]) > float(r["open"]):
                    strong, body_atr, vol_ratio = _sd_breakout_strength(rows, j, "LONG")
                    if strong and body_atr >= IFVG_MSS_BODY_ATR:
                        return {**sweep, "index": j, "level": float(broken["price"]),
                                "pivot": sweep["sweep_pivot"], "origin": broken,
                                "body_atr": body_atr, "volume_ratio": vol_ratio}
                break
    return None


def _sd_build_inverse_fvgs(rows, sweep_index, mss_index, side):
    """Find an opposing FVG created after the sweep and body-close inverted by the MSS."""
    out = []
    start = max(2, int(sweep_index) - SD_FVG_LOOKBACK)
    end = min(len(rows) - 1, int(mss_index))
    atr = _sd_atr(rows, end)
    if atr <= 0:
        return out
    for i in range(start, end):
        a, c = rows[i - 2], rows[i]
        if side == "SHORT":
            # A bullish FVG (gap up) is turned into resistance by a later close below its lower edge.
            if float(c["low"]) <= float(a["high"]):
                continue
            lo, hi = float(a["high"]), float(c["low"])
            if hi - lo < IFVG_MIN_GAP_ATR * atr:
                continue
            invert_i = next((j for j in range(max(i + 1, sweep_index), end + 1)
                             if float(rows[j]["close"]) < lo and float(rows[j]["close"]) < float(rows[j]["open"])), None)
            if invert_i is None:
                continue
            if any(float(rows[j]["close"]) > hi for j in range(invert_i + 1, len(rows))):
                continue
            out.append({"type": "IFVG_BEAR", "lo": lo, "hi": hi, "side": "SHORT",
                        "start_ts": int(a["ts"]), "created_ts": int(rows[invert_i]["ts"]),
                        "created_i": invert_i, "original_fvg_i": i,
                        "label": "BEARISH IFVG · BULLISH FVG AŞAĞI TERSİNE DÖNDÜ"})
        else:
            # A bearish FVG (gap down) is turned into support by a later close above its upper edge.
            if float(c["high"]) >= float(a["low"]):
                continue
            lo, hi = float(c["high"]), float(a["low"])
            if hi - lo < IFVG_MIN_GAP_ATR * atr:
                continue
            invert_i = next((j for j in range(max(i + 1, sweep_index), end + 1)
                             if float(rows[j]["close"]) > hi and float(rows[j]["close"]) > float(rows[j]["open"])), None)
            if invert_i is None:
                continue
            if any(float(rows[j]["close"]) < lo for j in range(invert_i + 1, len(rows))):
                continue
            out.append({"type": "IFVG_BULL", "lo": lo, "hi": hi, "side": "LONG",
                        "start_ts": int(a["ts"]), "created_ts": int(rows[invert_i]["ts"]),
                        "created_i": invert_i, "original_fvg_i": i,
                        "label": "BULLISH IFVG · BEARISH FVG YUKARI TERSİNE DÖNDÜ"})
    return sorted(out, key=lambda z: (z["created_i"], z["hi"] - z["lo"]))[-6:]


def _ifvg_analyze_tf(meta, tf, rows, allow_signal=True):
    rows = [r for r in (rows or []) if r.get("closed", True)][-500:]
    empty = {"zones": [], "levels": [], "markers": [], "status": "IFVG İÇİN YETERLİ VERİ BEKLENİYOR",
             "ifvg_status": "IFVG: YOK", "sweep_status": "LİKİDİTE SÜPÜRMESİ: YOK"}
    if tf not in ALL_SCAN_TFS or len(rows) < 100:
        return None, empty
    pivot_highs, pivot_lows = _sd_pivots(rows)
    atr = _sd_atr(rows)
    if atr <= 0:
        return None, empty
    sweeps = _sd_sweep_events(rows, pivot_highs, pivot_lows, tf)
    max_age = IFVG_MSS_MAX_AGE.get(tf, 18)
    setups = []
    detected_ifvgs = []  # Draw formed IFVGs even before their first retest / entry confirmation.
    for sweep in sweeps:
        mss = _sd_find_mss_after_sweep(rows, sweep, pivot_highs, pivot_lows)
        if not mss:
            continue
        if len(rows) - 1 - int(mss["index"]) > max_age:
            continue
        ifvg_zones = _sd_build_inverse_fvgs(rows, sweep["sweep_index"], mss["index"], sweep["side"])
        for z in ifvg_zones:
            # IFVG must be created/inverted by the post-sweep reversal. Keep it visible
            # on the chart while waiting for the first retest, even before an entry exists.
            if int(z["created_i"]) < int(sweep["sweep_index"]):
                continue
            detected_ifvgs.append({"zone": z, "sweep": sweep, "event": mss})
            touch = _sd_first_touch_index(rows, int(z["created_i"]) + 1, len(rows) - 1, z["lo"], z["hi"])
            if touch is None:
                continue
            tap_window = IFVG_TAP_CONFIRM_BARS.get(tf, 3)
            if len(rows) - 1 - touch > tap_window:
                continue
            if not _sd_zone_not_invalidated(rows, touch, sweep["side"], z["lo"], z["hi"]):
                continue
            if not _sd_reaction_confirm(rows, len(rows) - 1, sweep["side"], atr):
                continue
            last_close = float(rows[-1]["close"])
            outside_distance = max(float(z["lo"]) - last_close, last_close - float(z["hi"]), 0.0)
            if outside_distance > MAX_REACTION_CHASE_ATR * atr:
                continue
            setups.append({"side": sweep["side"], "zone": z, "touch_index": touch, "event": mss,
                           "ifvg_inversion_index": int(z["created_i"]), "sweep": sweep})
    levels = []
    for p in pivot_highs[-6:]:
        levels.append({"type": "LIQUIDITY_HIGH", "price": rp(p["price"]), "ts": p["ts"],
                       "label": "BUY-SIDE LIQUIDITY / SWING HIGH"})
    for p in pivot_lows[-6:]:
        levels.append({"type": "LIQUIDITY_LOW", "price": rp(p["price"]), "ts": p["ts"],
                       "label": "SELL-SIDE LIQUIDITY / SWING LOW"})
    zones = []
    markers = []
    chart_end_ts = int(rows[-1]["ts"]) + TF_SEC[tf] * 1000
    for item in detected_ifvgs[-6:]:
        z = item["zone"]
        zones.append({"type": z["type"], "lo": rp(z["lo"]), "hi": rp(z["hi"]),
                      "start_ts": z["start_ts"], "end_ts": chart_end_ts, "label": z["label"]})
        markers.append({"type": "IFVG_INVERSION", "ts": int(z["created_ts"]),
                        "price": rp(z["lo"] if z["side"] == "SHORT" else z["hi"]),
                        "label": "IFVG OLUŞTU", "side": z["side"]})
    last_sweep = sweeps[-1] if sweeps else None
    if last_sweep:
        sweep_row = rows[int(last_sweep["sweep_index"])]
        markers.append({"type": "LIQUIDITY_SWEEP", "ts": int(sweep_row["ts"]),
                        "price": rp(last_sweep["sweep_extreme"]), "label": "LİKİDİTE SÜPÜRMESİ", "side": last_sweep["side"]})
    latest_mss = None
    if last_sweep:
        latest_mss = _sd_find_mss_after_sweep(rows, last_sweep, pivot_highs, pivot_lows)
    if latest_mss:
        markers.append({"type": "MSS", "ts": int(rows[latest_mss["index"]]["ts"]),
                        "price": rp(latest_mss["level"]), "label": f"MSS {latest_mss['side']}", "side": latest_mss["side"]})
    if setups:
        selected = setups[-1]
        z, event, sweep = selected["zone"], selected["event"], selected["sweep"]
        side = selected["side"]
        if side == "SHORT":
            struct_zone = {"type": "SUPPLY", "lo": float(event["level"]), "hi": float(sweep["sweep_extreme"]),
                           "start_ts": int(rows[sweep["sweep_index"]]["ts"]),
                           "label": "SUPPLY · SWEEP SONRASI MSS ARALIĞI"}
        else:
            struct_zone = {"type": "DEMAND", "lo": float(sweep["sweep_extreme"]), "hi": float(event["level"]),
                           "start_ts": int(rows[sweep["sweep_index"]]["ts"]),
                           "label": "DEMAND · SWEEP SONRASI MSS ARALIĞI"}
        if struct_zone["hi"] <= struct_zone["lo"]:
            struct_zone = {"type": "SUPPLY" if side == "SHORT" else "DEMAND", "lo": z["lo"], "hi": z["hi"],
                           "start_ts": z["start_ts"], "label": "IFVG YAPISAL BÖLGE"}
        end_ts = int(rows[-1]["ts"]) + TF_SEC[tf] * 1000
        entry_zone = {"type": z["type"], "lo": z["lo"], "hi": z["hi"],
                      "start_ts": z["start_ts"], "end_ts": end_ts, "label": z["label"]}
        markers = [
            {"type": "LIQUIDITY_SWEEP", "ts": int(rows[sweep["sweep_index"]]["ts"]),
             "price": rp(sweep["sweep_extreme"]), "label": "LİKİDİTE SÜPÜRMESİ", "side": side},
            {"type": "MSS", "ts": int(rows[event["index"]]["ts"]),
             "price": rp(event["level"]), "label": f"MSS {side}", "side": side},
            {"type": "IFVG_INVERSION", "ts": int(rows[selected["ifvg_inversion_index"]]["ts"]),
             "price": rp(z["lo"] if side == "SHORT" else z["hi"]), "label": "IFVG TERSİNE DÖNDÜ", "side": side},
            {"type": "IFVG_TAP", "ts": int(rows[selected["touch_index"]]["ts"]),
             "price": rp(float(rows[selected["touch_index"]]["close"])), "label": "IFVG İLK RETEST", "side": side},
        ]
        annotations = {"zones": zones + [{**struct_zone, "lo": rp(struct_zone["lo"]), "hi": rp(struct_zone["hi"])}],
                       "levels": levels, "markers": markers,
                       "status": f"LİKİDİTE SÜPÜRMESİ + MSS + IFVG RETEST · {side}",
                       "ifvg_status": f"IFVG: VAR · {z['label']}",
                       "sweep_status": "LİKİDİTE SÜPÜRMESİ: DOĞRULANDI",
                       "fvg_status": f"IFVG: VAR · {z['label']}", "ob_status": "ORDER BLOCK: BİLGİ AMAÇLI / GEREKLİ DEĞİL",
                       "supply_demand_status": f"{struct_zone['type']}: {rp(struct_zone['lo'])} – {rp(struct_zone['hi'])}"}
        if allow_signal:
            setup = {"side": side, "entry_type": "SWEEP_IFVG", "entry_zone": entry_zone,
                     "structure_zone": struct_zone, "touch_index": selected["touch_index"],
                     "entry_reason": f"Önce {('buy-side' if side == 'SHORT' else 'sell-side')} likiditesi süpürüldü; ardından {('bearish' if side == 'SHORT' else 'bullish')} MSS hacimli displacement ile doğrulandı. Önceki karşı yönlü FVG tersine dönerek IFVG oldu; fiyat IFVG'ye ilk kez döndü ve yönlü tepki verdi.",
                     "event": event, "pivot_highs": pivot_highs, "pivot_lows": pivot_lows,
                     "fvg_zones": [z], "ob_zones": [],
                     "liquidity_sweep_extreme": float(sweep["sweep_extreme"]),
                     "ifvg_inversion_index": selected["ifvg_inversion_index"]}
            candidate = _sd_make_candidate(meta, tf, rows, setup, annotations, atr, engine_id="LIQUIDITY_IFVG")
            if candidate:
                candidate["chart_annotations"] = annotations = candidate["chart_annotations"]
                annotations["ifvg_status"] = f"IFVG: VAR · {z['label']}"
                annotations["sweep_status"] = "LİKİDİTE SÜPÜRMESİ: DOĞRULANDI"
                candidate["chart_annotations"] = annotations
                candidate["ifvg_status"] = annotations["ifvg_status"]
                candidate["sweep_status"] = annotations["sweep_status"]
            return candidate, annotations
        return None, annotations
    no_sweep = not sweeps
    latest_sweep_ifvgs = ([x for x in detected_ifvgs
                           if last_sweep and int(x["sweep"].get("sweep_index", -1)) == int(last_sweep.get("sweep_index", -2))])
    status = "ONAYLI LİKİDİTE SÜPÜRMESİ BEKLENİYOR" if no_sweep else (
        "LİKİDİTE SÜPÜRMESİ VAR · HACİMLİ MSS BEKLENİYOR" if not latest_mss else
        ("IFVG VAR · İLK RETEST / YÖNLÜ TEYİT BEKLENİYOR" if latest_sweep_ifvgs else
         "MSS VAR · IFVG OLUŞUMU BEKLENİYOR"))
    ifvg_status = (f"IFVG: VAR · {latest_sweep_ifvgs[-1]['zone']['label']}" if latest_sweep_ifvgs
                   else "IFVG: YOK / OLUŞUM BEKLENİYOR")
    annotations = {"zones": zones, "levels": levels, "markers": markers, "status": status,
                   "ifvg_status": ifvg_status,
                   "sweep_status": "LİKİDİTE SÜPÜRMESİ: YOK" if no_sweep else "LİKİDİTE SÜPÜRMESİ: VAR",
                   "fvg_status": ifvg_status, "ob_status": "ORDER BLOCK: BU MOTORDA GİRİŞ TETİĞİ DEĞİL",
                   "supply_demand_status": "IFVG motoru için sweep → MSS → IFVG sırası bekleniyor"}
    return None, annotations

def evaluate_signal_for_tf(meta, tf, closed_map, live_price=None, btc_bias=None, learn=None,
                           news=None, mode=None, diag=None):
    """Compatibility wrapper: return both independent PAPER engines for one main TF."""
    if tf not in ALL_SCAN_TFS:
        return []
    rows = closed_map.get(tf) or []
    out = []
    candidate, _ = _sd_analyze_tf(meta, tf, rows, allow_signal=True)
    if candidate:
        out.append(candidate)
    ifvg_candidate, _ = _ifvg_analyze_tf(meta, tf, rows, allow_signal=True)
    if ifvg_candidate:
        out.append(ifvg_candidate)
    return out


def evaluate_signal_all_tfs(meta, tf_closed_map, live_price=None, btc_bias_map=None, learn=None,
                            news=None, mode=None, diag=None):
    out = []
    for tf in ALL_SCAN_TFS:
        try:
            candidate, _ = _sd_analyze_tf(meta, tf, tf_closed_map.get(tf) or [], allow_signal=True)
            if candidate:
                out.append(candidate)
        except Exception as exc:
            log.debug("Supply & Demand analiz hatası (%s %s): %s", meta.get("id"), tf, exc)
        try:
            ifvg_candidate, _ = _ifvg_analyze_tf(meta, tf, tf_closed_map.get(tf) or [], allow_signal=True)
            if ifvg_candidate:
                out.append(ifvg_candidate)
        except Exception as exc:
            log.debug("Liquidity/IFVG analiz hatası (%s %s): %s", meta.get("id"), tf, exc)
    # A single base coin can produce more than one timeframe setup; sorting determines which
    # candidate is considered first by the one-open-position-per-base rule.
    tf_rank = {"1D": 3, "4H": 2, "1H": 1}
    out.sort(key=lambda x: (float(x.get("score") or 0), tf_rank.get(x.get("tf"), 0)), reverse=True)
    return out


def tf_bias(closed):
    return "INDEPENDENT"


def reanchor_signal(sig, px):
    """Accept a fresh LAST quote only when it remains close to the engine trigger."""
    if sig.get("strategy_engine") not in TRACKED_IDS:
        return None
    try:
        s = dict(sig)
        entry_old = float(s["entry"])
        live = float(px)
        atr = float(s.get("atr_value") or 0.0)
        is_long = s["side"] == "LONG"
        # Planlanmamis (ham motor) seviyeler varsa onlardan, yoksa mevcut seviyelerden yeniden planla.
        struct_stop = float(s.get("sl_struct") or s["sl"])
        struct_target = float(s.get("target_struct") or s.get("target_price") or 0.0)
        if live <= 0 or atr <= 0:
            return None
        # Execution-only quote guard: avoid turning a closed-candle trigger into a chase.
        # This is not a new strategy indicator or a direction filter.
        if abs(live - entry_old) > 0.50 * atr:
            return None
        # Yapisal stop canli fiyatin yanlis tarafindaysa kurulum bozulmustur.
        if (is_long and live <= struct_stop) or ((not is_long) and live >= struct_stop):
            return None
        plan = plan_trade_levels(s["side"], live, struct_stop, struct_target, atr, s.get("tf", "4H"),
                                 struct_known=not bool(s.get("room_unknown", True)), **(s.get("plan_kwargs") or {}))
        if plan is None:
            return None
        stop, target, risk_new = plan["stop"], plan["target"], plan["risk"]
        target_r = plan["target_r"]
        rr1, rr2, rr3 = plan["tp1_r"], plan["tp2_r"], plan["tp3_r"]
        cost_pct = plan["cost_pct"]
        risk_pct_new = plan["risk_pct"]
        now_local = datetime.now()
        annotations = dict(s.get("chart_annotations") or {})
        markers = list(annotations.get("markers") or [])
        marker_prices = {"ENTRY": live, "STOP": stop, "TP1": plan["tp1"], "TP2": plan["tp2"], "TP3": plan["tp3"]}
        for marker in markers:
            if marker.get("type") in marker_prices:
                marker["price"] = rp(marker_prices[marker["type"]])
        annotations["markers"] = markers
        s.update({
            "chart_annotations": annotations,
            "entry": rp(live), "sl": rp(stop), "sl_orig": rp(stop),
            "target_price": rp(target), "tp1": rp(plan["tp1"]), "tp2": rp(plan["tp2"]), "tp3": rp(plan["tp3"]),
            "staged": True,
            "target_r": round(target_r, 4), "rr": round(target_r, 3),
            "rr1": round(rr1, 4), "rr2": round(rr2, 4),
            "rr_levels": {"tp1": round(rr1, 4), "tp2": round(rr2, 4), "tp3": round(rr3, 4)},
            "risk_pct": round(risk_pct_new, 4),
            "risk_pct_suggested": round(risk_pct_new, 4),
            "cost_pct_est": round(cost_pct, 4),
            "cost_r": round(plan["cost_r"], 4),
            "position_usd": round(plan["position_usd"], 2), "plan_leverage": round(plan["plan_leverage"], 2),
            "plan_loss_usd": round(plan["loss_usd"], 2), "plan_win_usd": round(plan["win_usd"], 2),
            "invalidation": f"Stop seviyesi {rp(stop)} geçersiz kılar.",
            "ai_reason": (
                f"{s.get('ai_reason', '')}\n"
                f"Güncel LAST fiyatına göre PAPER planı: pozisyon ${plan['position_usd']:.0f} ({plan['plan_leverage']:.1f}x); "
                f"stop %{risk_pct_new:.2f} (~-${plan['loss_usd']:.1f}); TP1 %{plan['tp1_pct']:.2f} (%50), "
                f"TP2 %{plan['tp2_pct']:.2f} (%30), TP3 %{plan['tp3_pct']:.2f} (kalan %20). "
                "Bu deneysel PAPER kaydıdır; kârlılık doğrulanmamıştır."
            ),
            "room_r": round(target_r, 3), "room_price": rp(target),
            "pot_pct": round(plan["target_pct"], 3),
            "time": now_local.strftime("%H:%M:%S"),
            "date_time": now_local.strftime("%d.%m.%Y %H:%M:%S"),
            "created_ts_ms": now_ms(),
        })
        return s
    except (KeyError, TypeError, ValueError, ZeroDivisionError):
        return None



def _risk_abs(h):
    """Islemin ORIJINAL risk mesafesi (fiyat cinsinden). Stop BE'ye cekilse bile degismez."""
    try:
        entry = float(h["entry"])
        so = h.get("sl_orig")
        if so is not None:
            r = abs(entry - float(so))
            if r > 0:
                return r
        if int(h.get("stage", 0)) == 0:
            r = abs(entry - float(h["sl"]))
            if r > 0:
                return r
        rr1 = float(h.get("rr1", TP_R[0])) or TP_R[0]
        r = abs(float(h["tp1"]) - entry) / rr1
        if r > 0:
            return r
    except Exception:
        pass
    return 1e-12


def _move_r(h, px):
    entry = float(h["entry"])
    move = (px - entry) if h["side"] == "LONG" else (entry - px)
    return move / _risk_abs(h)


def _fracs():
    f1 = PARTIAL_AT_TP1
    f2 = PARTIAL_AT_TP2
    f3 = max(0.0, 1.0 - f1 - f2)
    return f1, f2, f3


def _calc_partial_pnl_r(h, leg_outcome, px=None):
    if h.get("staged"):
        # 3 kademe: TP1 %50 -> stop giris | TP2 %30 -> stop TP1 | kalan %20 iz suren stop. Maliyet (R) bir kez dusulur.
        cost = float(h.get("cost_r", 0.0))
        rr1, rr2 = float(h.get("rr1", 0.0)), float(h.get("rr2", 0.0))
        f1, f2, f3 = _fracs()
        stage = int(h.get("stage", 0))
        ref_px = px if px is not None else float(h.get("entry") or 0.0)
        if stage == 0:
            gross = -1.0 if leg_outcome == "SL" else _move_r(h, ref_px)
        elif stage == 1:
            gross = f1 * rr1 + (0.0 if leg_outcome == "BE" else (f2 + f3) * _move_r(h, ref_px))
        else:
            gross = f1 * rr1 + f2 * rr2 + f3 * _move_r(h, ref_px)
        return round(gross - cost, 3)
    if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS:
        cost = float(h.get("cost_r", 0.0))
        if leg_outcome == "SL":
            gross = -1.0
        elif leg_outcome in ("TP", "TP1", "TP2", "TP3"):
            gross = float(h.get("target_r", h.get("rr", 2.0)))
        elif leg_outcome == "BE":
            gross = 0.0
        else:
            ref_px = px if px is not None else float(h.get("entry") or 0.0)
            gross = _move_r(h, ref_px)
        return round(gross - cost, 3)
    """3 kademeli cikis: TP1 %50 -> stop BE | TP2 %30 -> stop TP1 | TP3 %20. Maliyet (R) bir kez dusulur."""
    rr1 = float(h.get("rr1", TP_R[0]))
    rr2 = float(h.get("rr2", TP_R[1]))
    rr3 = float((h.get("rr_levels") or {}).get("tp3", TP_R[2]))
    cost = float(h.get("cost_r", 0.2))
    stage = int(h.get("stage", 0))
    f1, f2, f3 = _fracs()
    ref_px = px if px is not None else float(h["entry"])

    if stage == 0:
        r = -1.0 if leg_outcome == "SL" else _move_r(h, ref_px)
        return round(r - cost, 3)

    if stage == 1:
        base = f1 * rr1
        rem = 0.0 if leg_outcome == "BE" else (f2 + f3) * _move_r(h, ref_px)
        return round(base + rem - cost, 3)

    base = f1 * rr1 + f2 * rr2
    if leg_outcome == "TP3":
        rem = f3 * rr3
    elif leg_outcome == "TRAIL":
        rem = f3 * rr1
    else:
        rem = f3 * _move_r(h, ref_px)
    return round(base + rem - cost, 3)


def trade_pnl_r(h, outcome, px=None):
    return _calc_partial_pnl_r(h, outcome, px)


def _infer_exit_price(h, outcome, px=None):
    if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS:
        if outcome == "SL":
            return rp(h.get("sl"))
        if h.get("staged") and outcome == "TP3" and h.get("tp3"):
            return rp(h.get("tp3"))
        if outcome in ("TP", "TP1", "TP2", "TP3"):
            return rp(h.get("target_price") or h.get("tp2") or h.get("tp1"))
        if px is not None and float(px) > 0:
            return rp(float(px))
        return rp(h.get("entry"))
    entry = float(h.get("entry") or 0.0)
    sl = float(h.get("sl") or entry)
    tp1 = float(h.get("tp1") or entry)
    tp2 = float(h.get("tp2") or entry)
    tp3 = float(h.get("tp3") or tp2 or entry)
    if outcome == "SL":
        return rp(sl)
    if outcome == "BE":
        return rp(entry)
    if outcome == "TRAIL":
        return rp(tp1)
    if outcome == "TP1":
        return rp(tp1)
    if outcome == "TP2":
        return rp(tp2)
    if outcome == "TP3":
        return rp(tp3)
    if px is not None and float(px) > 0:
        return rp(float(px))
    return rp(entry)


def _set_chart_exit_marker(h, ts_ms=None):
    """Gerceklesmis PAPER cikisini, sinyalin kendi grafik anlik goruntusune ekle."""
    annotations = h.get("chart_annotations")
    if not isinstance(annotations, dict):
        return
    markers = annotations.setdefault("markers", [])
    markers[:] = [m for m in markers if m.get("type") != "EXIT"]
    exit_px = h.get("exit_price")
    if exit_px is None:
        return
    markers.append({
        "type": "EXIT",
        "ts": int(ts_ms if ts_ms is not None else h.get("closed_ts_ms") or now_ms()),
        "price": rp(float(exit_px)),
        "label": f"ÇIKIŞ · {h.get('exit_reason') or 'KAPANIŞ'}",
        "reason": str(h.get("exit_reason") or "KAPANIŞ"),
    })


def finish_trade(h, outcome, px=None):
    h["pnl_r"] = trade_pnl_r(h, outcome, px)
    h["status"] = "WIN" if h["pnl_r"] > 0 else "LOSS"
    h["exit_reason"] = {
        "SL": "SL", "BE": "BE", "TRAIL": "TRAIL", "TP": "TP", "TP1": "TP1", "TP2": "TP2", "TP3": "TP3", "TIMEOUT": "TIMEOUT", "MANUAL": "MANUEL"
    }.get(outcome, outcome)
    h["exit_price"] = _infer_exit_price(h, outcome, px)
    now_local = datetime.now()
    h["closed_time"] = now_local.strftime("%d.%m.%Y %H:%M:%S")
    h["closed_ts_ms"] = now_ms()
    _set_chart_exit_marker(h, h["closed_ts_ms"])


def _advance_staged(h, hi, lo):
    """3 kademeli cikis: TP1 %50, TP2 %30, kalan %20 iz suren stopta; TP3 gorulunce (TP3_CLOSE_ALL) hepsi kapanir. Ayni mumda SL ve TP gorulurse SL (muhafazakar)."""
    is_long = h["side"] == "LONG"
    entry = float(h["entry"])
    tp1, tp2, tp3 = float(h["tp1"]), float(h["tp2"]), float(h["tp3"])
    rr1, rr2 = float(h.get("rr1", 0.0)), float(h.get("rr2", 0.0))
    atr = float(h.get("atr_value") or 0.0)
    f1, f2, _ = _fracs()
    hi, lo = float(hi), float(lo)

    def reached(level):
        return hi >= level if is_long else lo <= level

    def stopped(level):
        return lo <= level if is_long else hi >= level

    def trail():
        ext = max(float(h.get("trail_ext") or tp2), hi) if is_long else min(float(h.get("trail_ext") or tp2), lo)
        h["trail_ext"] = rp(ext)
        k = TRAIL_ATR_AFTER_TP3 if h.get("tp3_hit") else TRAIL_ATR
        cand = ext - k * atr if is_long else ext + k * atr
        cur = float(h["sl"])
        new_sl = max(cur, cand, tp1) if is_long else min(cur, cand, tp1)   # stop asla geri gitmez, en az TP1
        h["sl"] = rp(new_sl)

    stage = int(h.get("stage", 0))
    if stage == 0:
        if stopped(float(h["sl"])):
            finish_trade(h, "SL", float(h["sl"]))
            return h["status"]
        if not reached(tp1):
            return None
        h["stage"] = stage = 1
        h["partial_frac"] = f1
        h["realized_r"] = round(f1 * rr1, 3)
        h["sl"] = rp(entry)
        if stopped(entry):
            finish_trade(h, "BE", entry)
            return h["status"]
        if not reached(tp2):
            return "PARTIAL_TP1"
    elif stage == 1:
        if stopped(float(h["sl"])):
            finish_trade(h, "BE", float(h["sl"]))
            return h["status"]
        if not reached(tp2):
            return None
    if stage == 1:   # TP2 bu mumda goruldu
        h["stage"] = 2
        h["realized_r"] = round(f1 * rr1 + f2 * rr2, 3)
        h["sl"] = rp(tp1)
        h["trail_ext"] = rp(tp2)
        if stopped(tp1):
            finish_trade(h, "TRAIL", tp1)
            return h["status"]
        if reached(tp3):
            first_tp3 = not h.get("tp3_hit")
            h["tp3_hit"] = True
            if TP3_CLOSE_ALL and first_tp3:
                finish_trade(h, "TP3", tp3)
                return h["status"]
        trail()
        return "PARTIAL_TP2"
    # stage 2: kalan pozisyon iz suren stopta; stop once, sonra bu mumun zirvesiyle iz guncellenir
    if stopped(float(h["sl"])):
        finish_trade(h, "TRAIL", float(h["sl"]))
        return h["status"]
    if reached(tp3):
        first_tp3 = not h.get("tp3_hit")
        h["tp3_hit"] = True
        if TP3_CLOSE_ALL and first_tp3:
            finish_trade(h, "TP3", tp3)
            return h["status"]
    trail()
    return None


def advance_trade(h, hi, lo):
    if h.get("staged"):
        return _advance_staged(h, hi, lo)
    if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS:
        is_long = h["side"] == "LONG"
        target = float(h.get("target_price") or h.get("tp2") or h.get("tp1"))
        stop = float(h["sl"])
        hi, lo = float(hi), float(lo)
        stop_hit = lo <= stop if is_long else hi >= stop
        target_hit = hi >= target if is_long else lo <= target
        # If both are inside one OHLC bar, resolve conservatively as a stop.
        if stop_hit:
            finish_trade(h, "SL", stop)
            return h["status"]
        if target_hit:
            h["stage"] = 3
            finish_trade(h, "TP", target)
            return h["status"]
        return None
    """Kademeli TP/SL. Aynı OHLC mumunda yeni aktive olan stop da görülürse muhafazakâr sonuç uygulanır."""
    is_long = h["side"] == "LONG"
    entry = float(h["entry"])
    tp1 = float(h["tp1"])
    tp2 = float(h.get("tp2") or tp1)
    tp3 = float(h.get("tp3") or tp2)
    rr1 = float(h.get("rr1", TP_R[0]))
    rr2 = float(h.get("rr2", TP_R[1]))
    f1, f2, _ = _fracs()
    hi, lo = float(hi), float(lo)

    def reached(level):
        return hi >= level if is_long else lo <= level

    def stopped(level):
        return lo <= level if is_long else hi >= level

    stage = int(h.get("stage", 0))
    if stage == 0:
        # İlk stop ile TP1 aynı mumda görülürse en kötü senaryo olan SL kabul edilir.
        if stopped(float(h["sl"])):
            finish_trade(h, "SL", float(h["sl"]))
            return h["status"]
        if not reached(tp1):
            return None
        h["stage"] = 1
        h["partial_frac"] = f1
        h["realized_r"] = round(f1 * rr1, 3)
        h["sl"] = rp(entry)
        # TP1 sonrasında BE seviyesi de aynı OHLC aralığındaysa kalan yarı BE'den kapatılır.
        if stopped(entry):
            finish_trade(h, "BE", entry)
            return h["status"]
        # Mum TP2'ye de ulaştıysa, BE stop görülmediği için sıradaki kademe de gerçekleşmiştir.
        if reached(tp2):
            h["stage"] = 2
            h["realized_r"] = round(f1 * rr1 + f2 * rr2, 3)
            h["sl"] = rp(tp1)
            # TP2 sonrası yeni stop aynı mumda görülüyorsa hedef sırasını varsayma; trail ile bitir.
            if stopped(tp1):
                finish_trade(h, "TRAIL", tp1)
                return h["status"]
            if reached(tp3):
                finish_trade(h, "TP3", tp3)
                return h["status"]
            return "PARTIAL_TP2"
        return "PARTIAL_TP1"

    if stage == 1:
        if stopped(entry):
            finish_trade(h, "BE", entry)
            return h["status"]
        if not reached(tp2):
            return None
        h["stage"] = 2
        h["realized_r"] = round(f1 * rr1 + f2 * rr2, 3)
        h["sl"] = rp(tp1)
        if stopped(tp1):
            finish_trade(h, "TRAIL", tp1)
            return h["status"]
        if reached(tp3):
            finish_trade(h, "TP3", tp3)
            return h["status"]
        return "PARTIAL_TP2"

    if stopped(tp1):
        finish_trade(h, "TRAIL", tp1)
        return h["status"]
    if reached(tp3):
        finish_trade(h, "TP3", tp3)
        return h["status"]
    return None


def check_timeout(h, px, now_m):
    tf_key = h.get("tf", "4H")
    exp_candles = int(h.get("max_hold_bars") or expire_candles_for_tf(tf_key))
    exp_ms = exp_candles * TF_SEC.get(tf_key, 14400) * 1000
    if now_m - int(h.get("created_ts_ms", now_m)) >= exp_ms and px is not None:
        finish_trade(h, "TIMEOUT", px)
        return True
    return False


def catchup_resolve(h, candles):
    """Yalnızca bu işlem için daha önce işlenmemiş, sinyal sonrası kapanmış mumları oynatır."""
    tf = h.get("tf", "4H")
    tf_ms = TF_SEC.get(tf, 14400) * 1000
    candle_ts = int(h.get("candle_ts") or 0)
    created = int(h.get("created_ts_ms", 0) or 0)
    if not candle_ts:
        # Eski geçmiş kayıtları için en yakın tamamlanmış TF sınırından önceki mumu baz al.
        candle_ts = max(0, (created // max(tf_ms, 1)) * tf_ms - tf_ms)
    last_done = int(h.get("last_processed_candle_ts") or candle_ts)
    for c in sorted(candles, key=lambda x: int(x.get("ts", 0))):
        ts = int(c.get("ts", 0))
        if ts <= last_done or ts <= candle_ts or not c.get("closed", True):
            continue
        if h.get("status") != "BEKLIYOR":
            break
        entry_px = float(h.get("entry") or 0.0)
        risk_abs = _risk_abs(h)
        if entry_px > 0 and risk_abs > 0:
            is_long = h.get("side") == "LONG"
            fav_r = ((float(c["high"]) - entry_px) if is_long else (entry_px - float(c["low"]))) / risk_abs
            adv_r = ((entry_px - float(c["low"])) if is_long else (float(c["high"]) - entry_px)) / risk_abs
            h["post_entry_candles"] = int(h.get("post_entry_candles", 0)) + 1
            h["mfe_r"] = round(max(float(h.get("mfe_r", 0.0)), fav_r), 4)
            h["mae_r"] = round(max(float(h.get("mae_r", 0.0)), adv_r), 4)
            bars_n = int(h["post_entry_candles"])
            for horizon in (6, 12, 24):
                if bars_n == horizon:
                    h[f"mfe_{horizon}_r"] = h["mfe_r"]
                    h[f"mae_{horizon}_r"] = h["mae_r"]
        was_pending = h.get("status") == "BEKLIYOR"
        advance_trade(h, c["high"], c["low"])
        if was_pending and h.get("status") != "BEKLIYOR":
            h["closed_ts_ms"] = ts + tf_ms
            h["closed_time"] = datetime.fromtimestamp(h["closed_ts_ms"] / 1000).strftime("%d.%m.%Y %H:%M:%S")
            _set_chart_exit_marker(h, h["closed_ts_ms"])
        h["last_processed_candle_ts"] = ts
        last_done = ts
    return h



# ------------------- ACIK PAPER ISLEM TAKIBI: 30 DAKIKALIK MUMLAR -------------------
# 1m/5m/15m veri hicbir yerde kullanilmaz. Pozisyonun stop/TP asamalari en dusuk 30m mumlarla
# sirali oynatilir. 30m burada yalnizca PAPER sonuc takibidir; sinyal/FVG/OB analizi 1H/4H/1D'dir.
# Ayni 30m mumda SL ve TP sirasi bilinemez; muhafazakar SL-oncelikli kural kullanilir.
REPLAY_MS = 30 * 60 * 1000
REPLAY_PAGE = 100        # istek basina 30m mum
REPLAY_MAX_PAGES = 5     # tarama basina islem basina en fazla istek; uzun aradan sonra parca parca yetisir


def _replay_start_ms(h):
    ck = h.get("replay")
    if ck:
        return int(ck["cursor"]) + REPLAY_MS
    created = int(h.get("created_ts_ms") or 0)
    return -(-created // REPLAY_MS) * REPLAY_MS   # giristen sonraki ilk TAM 30m mum


def fetch_replay_30m(inst_id, start_ms, now_m):
    """Kapanmis 30m mumlar + islenen son 30m mum. (mumlar, cursor|None)"""
    out, cursor, start = [], None, start_ms
    for _ in range(REPLAY_MAX_PAGES):
        if start + REPLAY_MS > now_m:
            break
        end = start + REPLAY_PAGE * REPLAY_MS
        recent = (now_m - start) < 1400 * REPLAY_MS
        (CANDLE_THROTTLE if recent else HISTORY_THROTTLE).wait()
        raw = fetch_json(f"https://www.okx.com/api/v5/market/{'candles' if recent else 'history-candles'}"
                         f"?instId={inst_id}&bar=30m&limit={REPLAY_PAGE}&before={start - 1}&after={end}")
        if str(raw.get("code", "0")) != "0":
            raise RuntimeError(f"OKX 30dk mum hatasi: {raw.get('msg')}")
        rows = sorted((c for c in _parse_candle_rows(raw.get("data") or [])
                       if c.get("closed", True) and start <= c["ts"] < end), key=lambda c: c["ts"])
        if rows:
            out.extend(rows)
            cursor = rows[-1]["ts"]
        elif end < now_m - 3600000:
            cursor = end - REPLAY_MS      # borsada veri olmayan eski aralik
        else:
            break
        if end > now_m:
            break
        start = end
    return out, cursor


WHATIF_R = (1.0, 1.5, 2.0)


def _whatif_step(h, sim, fav, adv):
    """SADECE OLCUM (islem sonucunu ASLA degistirmez). Her 30m mumda:
    t<k>: fiyat X R lehe gitti (ayni mumda stop da goruldu ise SAYILMAZ: muhafazakar kural).
    b<k>: X R goruldukten SONRA, TP1'den ONCE, fiyat girise geri dondu -> 'X R'da stopu girise cek' kurali stop olurdu.
    Ayni 30m mum icindeki sira bilinemez; bu yuzden BE what-if hafif iyimserdir."""
    wi = h.setdefault("wi", {})
    stage0 = int(sim.get("stage", 0)) == 0
    for x in WHATIF_R:
        k = str(int(round(x * 10)))
        if wi.get("t" + k):
            if stage0 and not wi.get("b" + k) and adv >= 0.0:
                wi["b" + k] = 1
        elif fav >= x and adv < 1.0:
            wi["t" + k] = 1


def replay_30m_candles(h, candles, cursor):
    """30m kapanmis mumlari h uzerine uygular. Cagiran LOCK tutar."""
    if cursor is None or h.get("status") != "BEKLIYOR":
        return
    ck = h.get("replay") or {"stage": 0, "sl": h.get("sl_orig") or h.get("sl"), "trail_ext": None,
                             "tp3_hit": False, "cursor": _replay_start_ms(h) - REPLAY_MS}
    sim = dict(h)
    sim.update(stage=int(ck["stage"]), sl=ck["sl"], tp3_hit=bool(ck["tp3_hit"]), status="BEKLIYOR")
    sim["trail_ext"] = ck["trail_ext"]
    tf_ms = TF_SEC.get(h.get("tf", "4H"), 14400) * 1000
    created = int(h.get("created_ts_ms") or 0)
    hold_ms = int(h.get("max_hold_bars") or expire_candles_for_tf(h.get("tf", "4H"))) * tf_ms
    entry, risk, is_long = float(h["entry"]), _risk_abs(h), h.get("side") == "LONG"
    for c in candles:
        ts = int(c["ts"])
        if ts <= int(ck["cursor"]):
            continue
        if ts - created >= hold_ms:
            finish_trade(sim, "TIMEOUT", float(c["open"]))
        else:
            fav = ((c["high"] - entry) if is_long else (entry - c["low"])) / risk
            adv = ((entry - c["low"]) if is_long else (c["high"] - entry)) / risk
            h["mfe_r"] = round(max(float(h.get("mfe_r") or 0.0), fav), 4)
            h["mae_r"] = round(max(float(h.get("mae_r") or 0.0), adv), 4)
            bars = int((ts - created) // tf_ms)
            h["post_entry_candles"] = bars
            for horizon in (6, 12, 24):
                if bars >= horizon and f"mfe_{horizon}_r" not in h:
                    h[f"mfe_{horizon}_r"], h[f"mae_{horizon}_r"] = h["mfe_r"], h["mae_r"]
            try:
                _whatif_step(h, sim, fav, adv)
            except Exception as exc:
                log.debug("what-if olcumu atlandi: %s", exc)
            advance_trade(sim, c["high"], c["low"])
        h["last_processed_candle_ts"] = (ts + REPLAY_MS) // tf_ms * tf_ms - tf_ms
        if sim["status"] != "BEKLIYOR":
            for key in ("status", "stage", "sl", "trail_ext", "tp3_hit", "partial_frac", "realized_r",
                        "pnl_r", "exit_reason", "exit_price"):
                if sim.get(key) is not None:
                    h[key] = sim[key]
            h["closed_ts_ms"] = ts + REPLAY_MS
            h["closed_time"] = datetime.fromtimestamp((ts + REPLAY_MS) / 1000).strftime("%d.%m.%Y %H:%M:%S")
            _set_chart_exit_marker(h, h["closed_ts_ms"])
            return
    h["replay"] = {"stage": int(sim.get("stage", 0)), "sl": sim["sl"], "trail_ext": sim.get("trail_ext"),
                   "tp3_hit": bool(sim.get("tp3_hit")), "cursor": int(cursor)}
    # Canli durumla birlestir: asama ve stop asla geri gitmez.
    live_stage, sim_stage = int(h.get("stage", 0)), int(sim.get("stage", 0))
    if sim_stage > live_stage:
        for key in ("stage", "sl", "trail_ext", "partial_frac", "realized_r"):
            if sim.get(key) is not None:
                h[key] = sim[key]
    elif sim_stage == live_stage == 2:
        pick = max if is_long else min
        h["sl"] = pick(float(h["sl"]), float(sim["sl"]))
        if sim.get("trail_ext"):
            h["trail_ext"] = pick(float(h.get("trail_ext") or sim["trail_ext"]), float(sim["trail_ext"]))
    h["tp3_hit"] = bool(h.get("tp3_hit") or sim.get("tp3_hit"))


def catchup_pending_unlocked():
    """Acik PAPER islemlerin 30m mumlarini ceker (ag cagrisi KILIT DISINDA). {id: (mumlar, cursor)} dondurur."""
    with LOCK:
        snaps = [dict(h) for h in STATE["history"]
                 if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") == "BEKLIYOR"]
    out = {}
    for hc in snaps:
        sym = pair_to_swap(hc.get("symbol", ""))
        try:
            out[hc["id"]] = fetch_replay_30m(sym, _replay_start_ms(hc), now_ms())
        except Exception as e:
            log.warning("Takip mumu alinamadi (%s): %s", sym, e)
    return out


# =====================================================================
#  STOP SONRASI TAKIP (sadece OLCUM: islem sonucunu ASLA degistirmez)
#  Soru: stop olduktan sonra fiyat geri donuyor mu? Stop olan islemden sonraki ilk POST_STOP_BARS mumda
#  girise geri donus (best_r >= 0), TP1'e ulasma ve stop'tan sonra aleyhe devam (worst_r) kaydedilir.
# =====================================================================
POST_STOP_BARS = 6
POST_STOP_MAX_AGE_MS = 7 * 86400 * 1000


def post_stop_unlocked():
    """Ag cagrisi KILIT DISINDA. {islem_id: yeni_alanlar} dondurur."""
    cutoff = now_ms() - POST_STOP_MAX_AGE_MS
    with LOCK:
        snaps = [dict(h) for h in STATE["history"]
                 if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") == "LOSS"
                 and (h.get("exit_reason") or "SL") == "SL" and not h.get("post_sl_done")
                 and int(h.get("closed_ts_ms") or 0) >= cutoff][:30]
    out, cache = {}, {}
    for hc in snaps:
        try:
            tf = hc.get("tf", "4H")
            tf_ms = TF_SEC.get(tf, 14400) * 1000
            entry = float(hc.get("entry") or 0.0)
            risk = _risk_abs(hc)
            if entry <= 0 or risk <= 0:
                continue
            is_long = hc.get("side") == "LONG"
            closed_ts = int(hc.get("closed_ts_ms") or 0)
            # Stopun oldugu mumun KENDISI haric: sonraki ilk mumdan basla (muhafazakar)
            start_ts = max((closed_ts // tf_ms) * tf_ms + tf_ms,
                           int(hc.get("last_processed_candle_ts") or 0) + tf_ms)
            key = (pair_to_swap(hc.get("symbol", "")), tf)
            if key not in cache:
                try:
                    cache[key] = [c for c in get_candles_cached(key[0], tf) if c.get("closed")]
                except Exception as e:
                    log.debug("Stop sonrasi mum alinamadi (%s %s): %s", key[0], tf, e)
                    cache[key] = []
            n = int(hc.get("post_sl_n") or 0)
            cursor = int(hc.get("post_sl_cursor") or 0)
            best = float(hc["post_sl_best_r"]) if hc.get("post_sl_best_r") is not None else None
            worst = float(hc["post_sl_worst_r"]) if hc.get("post_sl_worst_r") is not None else None
            changed = False
            for c in sorted(cache[key], key=lambda x: int(x.get("ts", 0))):
                ts = int(c.get("ts", 0))
                if ts < start_ts or ts <= cursor:
                    continue
                if n >= POST_STOP_BARS:
                    break
                hi, lo = float(c["high"]), float(c["low"])
                fav = ((hi - entry) if is_long else (entry - lo)) / risk
                adv = ((entry - lo) if is_long else (hi - entry)) / risk
                best = fav if best is None else max(best, fav)
                worst = adv if worst is None else max(worst, adv)
                n += 1
                cursor = ts
                changed = True
            if changed:
                out[hc["id"]] = {"post_sl_n": n, "post_sl_cursor": cursor,
                                 "post_sl_best_r": round(best, 3), "post_sl_worst_r": round(worst, 3),
                                 "post_sl_done": n >= POST_STOP_BARS}
        except Exception as e:
            log.debug("Stop sonrasi takip hatasi: %s", e)
    return out


def _post_sl_tp1_r(h):
    try:
        v = float(h.get("rr1") or (h.get("rr_levels") or {}).get("tp1") or 1.5)
    except (TypeError, ValueError):
        v = 1.5
    return v if v > 0 else 1.5


def _post_sl_view(h):
    n = int(h.get("post_sl_n") or 0)
    if n < 1 or h.get("post_sl_best_r") is None:
        return None
    best = float(h["post_sl_best_r"])
    worst = float(h.get("post_sl_worst_r") or 0.0)
    return {"n": n, "bars": POST_STOP_BARS, "done": bool(h.get("post_sl_done")),
            "best_r": round(best, 2), "cont_r": round(max(0.0, worst - 1.0), 2),
            "back": best >= 0, "tp1": best >= _post_sl_tp1_r(h)}


def _post_stop_stats(history):
    sl = [h for h in history if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") == "LOSS"
          and (h.get("exit_reason") or "SL") == "SL" and h.get("post_sl_best_r") is not None]
    done = [h for h in sl if h.get("post_sl_done")]
    back = sum(1 for h in done if float(h["post_sl_best_r"]) >= 0)
    tp1 = sum(1 for h in done if float(h["post_sl_best_r"]) >= _post_sl_tp1_r(h))
    cont = sum(1 for h in done if float(h.get("post_sl_worst_r") or 0.0) >= 2.0)
    n = len(done)
    return {"bars": POST_STOP_BARS, "done": n, "back_entry": back,
            "back_pct": round(back / n * 100.0, 1) if n else 0.0,
            "reached_tp1": tp1, "continued": cont, "tracking": len(sl) - n}


def _result_summary(history):
    """SADECE GOSTERIM. Cikis kurallarini degistirmez.
    (1) 'TP1'de tamamen cikilsaydi' senaryosu: TP1'e ulasan = kazanc, stop = kayip (fiyat hareketi %, maliyet dahil, kaldiracsiz).
    (2) Mevcut kademeli sistem: kapanan islemler + acik islemlerde alinmis kismi kar."""
    def blank(tf):
        return {"tf": tf, "decided": 0, "tp1_hit": 0, "stopped": 0, "simple_total_pct": 0.0,
                "sum_stop_pct": 0.0, "sum_tp1_pct": 0.0, "sum_cost_pct": 0.0,
                "closed": 0, "closed_win": 0, "closed_total_pct": 0.0,
                "open_partial": 0, "open_partial_pct": 0.0, "open_undecided": 0}
    rows = {tf: blank(tf) for tf in ("1H", "4H", "1D")}
    rows["ALL"] = blank("ALL")
    for h in history:
        if h.get("strategy_engine") not in ACTIVE_STRATEGY_IDS:
            continue
        tf = h.get("tf")
        if tf not in rows:
            continue
        try:
            entry = float(h["entry"])
            sl0 = float(h.get("sl_orig") or h["sl"])
            tp1 = float(h["tp1"])
        except (KeyError, TypeError, ValueError):
            continue
        if entry <= 0:
            continue
        stop_pct = abs(entry - sl0) / entry * 100.0
        tp1_pct = abs(tp1 - entry) / entry * 100.0
        cost = float(h.get("cost_pct_est") or 0.0)
        stage = int(h.get("stage") or 0)
        status = h.get("status")
        reason = h.get("exit_reason")
        for key in (tf, "ALL"):
            r = rows[key]
            if stage >= 1:
                r["decided"] += 1
                r["tp1_hit"] += 1
                r["simple_total_pct"] += tp1_pct - cost
                r["sum_stop_pct"] += stop_pct
                r["sum_tp1_pct"] += tp1_pct
                r["sum_cost_pct"] += cost
            elif status in ("WIN", "LOSS") and reason == "SL":
                r["decided"] += 1
                r["stopped"] += 1
                r["simple_total_pct"] -= stop_pct + cost
                r["sum_stop_pct"] += stop_pct
                r["sum_tp1_pct"] += tp1_pct
                r["sum_cost_pct"] += cost
            elif status == "BEKLIYOR":
                r["open_undecided"] += 1
            if status in ("WIN", "LOSS"):
                r["closed"] += 1
                r["closed_win"] += 1 if status == "WIN" else 0
                r["closed_total_pct"] += float(h.get("pnl_r") or 0.0) * stop_pct
            elif status == "BEKLIYOR" and stage >= 1:
                r["open_partial"] += 1
                r["open_partial_pct"] += float(h.get("realized_r") or 0.0) * stop_pct
    out = []
    for key in ("1H", "4H", "1D", "ALL"):
        r = rows[key]
        d = r["decided"]
        be = None
        if d:
            a_stop, a_tp1, a_cost = r["sum_stop_pct"] / d, r["sum_tp1_pct"] / d, r["sum_cost_pct"] / d
            loss_u, win_u = a_stop + a_cost, a_tp1 - a_cost
            if loss_u > 0 and win_u > 0:
                be = round(loss_u / (loss_u + win_u) * 100.0, 1)
        out.append({
            "tf": key, "decided": d, "tp1_hit": r["tp1_hit"], "stopped": r["stopped"],
            "tp1_wr": round(r["tp1_hit"] / d * 100.0, 1) if d else 0.0,
            "simple_total_pct": round(r["simple_total_pct"], 2),
            "simple_avg_pct": round(r["simple_total_pct"] / d, 3) if d else 0.0,
            "breakeven_wr": be,
            "closed": r["closed"], "closed_win": r["closed_win"],
            "closed_wr": round(r["closed_win"] / r["closed"] * 100.0, 1) if r["closed"] else 0.0,
            "closed_total_pct": round(r["closed_total_pct"], 2),
            "open_partial": r["open_partial"], "open_partial_pct": round(r["open_partial_pct"], 2),
            "open_undecided": r["open_undecided"],
        })
    return out


def post_exit_unlocked():
    """Kar alinan cikislardan (TRAIL / BE / TP3) SONRAKI ilk POST_STOP_BARS mumda fiyatin ayni yonde ne kadar
    daha gittigini ve ne kadar geri dondugunu olcer. Sadece OLCUM. Ag cagrisi KILIT DISINDA."""
    cutoff = now_ms() - POST_STOP_MAX_AGE_MS
    with LOCK:
        snaps = [dict(h) for h in STATE["history"]
                 if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") in ("WIN", "LOSS")
                 and h.get("exit_reason") in ("TRAIL", "BE", "TP3", "MANUEL") and not h.get("post_ex_done")
                 and h.get("id") and int(h.get("closed_ts_ms") or 0) >= cutoff][:30]
    out, cache = {}, {}
    for hc in snaps:
        try:
            tf = hc.get("tf", "4H")
            tf_ms = TF_SEC.get(tf, 14400) * 1000
            exit_px = float(hc.get("exit_price") or 0.0)
            if exit_px <= 0:
                continue
            is_long = hc.get("side") == "LONG"
            closed_ts = int(hc.get("closed_ts_ms") or 0)
            start_ts = max((closed_ts // tf_ms) * tf_ms + tf_ms,
                           int(hc.get("last_processed_candle_ts") or 0) + tf_ms)
            key = (pair_to_swap(hc.get("symbol", "")), tf)
            if key not in cache:
                try:
                    cache[key] = [c for c in get_candles_cached(key[0], tf) if c.get("closed")]
                except Exception as e:
                    log.debug("Cikis sonrasi mum alinamadi (%s %s): %s", key[0], tf, e)
                    cache[key] = []
            n = int(hc.get("post_ex_n") or 0)
            cursor = int(hc.get("post_ex_cursor") or 0)
            fav = float(hc["post_ex_fav_pct"]) if hc.get("post_ex_fav_pct") is not None else None
            adv = float(hc["post_ex_adv_pct"]) if hc.get("post_ex_adv_pct") is not None else None
            changed = False
            for c in sorted(cache[key], key=lambda x: int(x.get("ts", 0))):
                ts = int(c.get("ts", 0))
                if ts < start_ts or ts <= cursor:
                    continue
                if n >= POST_STOP_BARS:
                    break
                hi, lo = float(c["high"]), float(c["low"])
                f = ((hi - exit_px) if is_long else (exit_px - lo)) / exit_px * 100.0
                a = ((exit_px - lo) if is_long else (hi - exit_px)) / exit_px * 100.0
                fav = max(f, 0.0) if fav is None else max(fav, f, 0.0)
                adv = max(a, 0.0) if adv is None else max(adv, a, 0.0)
                n += 1
                cursor = ts
                changed = True
            if changed:
                out[hc["id"]] = {"post_ex_n": n, "post_ex_cursor": cursor,
                                 "post_ex_fav_pct": round(fav, 2), "post_ex_adv_pct": round(adv, 2),
                                 "post_ex_done": n >= POST_STOP_BARS}
        except Exception as e:
            log.debug("Cikis sonrasi takip hatasi: %s", e)
    return out


def _post_ex_view(h):
    n = int(h.get("post_ex_n") or 0)
    if n < 1 or h.get("post_ex_fav_pct") is None:
        return None
    return {"n": n, "bars": POST_STOP_BARS, "done": bool(h.get("post_ex_done")),
            "fav_pct": round(float(h["post_ex_fav_pct"]), 2), "adv_pct": round(float(h.get("post_ex_adv_pct") or 0.0), 2)}


def _stop_pct_of(h):
    try:
        entry = float(h["entry"])
        sl0 = float(h.get("sl_orig") or h["sl"])
    except (KeyError, TypeError, ValueError):
        return None
    return abs(entry - sl0) / entry * 100.0 if entry > 0 else None


def _post_exit_stats(history):
    ex = [h for h in history if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") in ("WIN", "LOSS")
          and h.get("exit_reason") in ("TRAIL", "BE", "TP3", "MANUEL") and h.get("post_ex_fav_pct") is not None]
    done = [h for h in ex if h.get("post_ex_done")]
    n = len(done)
    over = 0
    for h in done:
        sp = _stop_pct_of(h)
        if sp and float(h["post_ex_fav_pct"]) >= sp:
            over += 1
    return {"bars": POST_STOP_BARS, "done": n,
            "avg_fav_pct": round(sum(float(h["post_ex_fav_pct"]) for h in done) / n, 2) if n else 0.0,
            "avg_adv_pct": round(sum(float(h.get("post_ex_adv_pct") or 0.0) for h in done) / n, 2) if n else 0.0,
            "over_1r": over, "tracking": len(ex) - n}


def _peak_pct(h):
    """Islem boyunca fiyatin LEHINE gittigi en uzak nokta (giristen %, kaldiracsiz). Yaklasik: kapali mumlar + canli iz ucu."""
    sp = _stop_pct_of(h)
    if sp is None:
        return None
    try:
        entry = float(h["entry"])
    except (KeyError, TypeError, ValueError):
        return None
    cands = []
    if h.get("mfe_r") is not None:
        cands.append(float(h["mfe_r"]) * sp)
    if h.get("trail_ext"):
        te = float(h["trail_ext"])
        cands.append(((te - entry) if h.get("side") == "LONG" else (entry - te)) / entry * 100.0)
    cands = [c for c in cands if c > 0]
    return round(max(cands), 2) if cands else None


def _confluence_stats(history):
    closed = [h for h in history if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") in ("WIN", "LOSS")]
    tagged = [h for h in closed if h.get("fvg_align") is not None or h.get("ob_align") is not None]

    def agg(items):
        n = len(items)
        if not n:
            return {"n": 0, "wr": 0.0, "avg_r": 0.0, "net_r": 0.0}
        net = sum(float(h.get("pnl_r") or 0.0) for h in items)
        wins = sum(1 for h in items if h.get("status") == "WIN")
        return {"n": n, "wr": round(wins / n * 100.0, 1), "avg_r": round(net / n, 3), "net_r": round(net, 2)}

    def pick(key, val):
        return agg([h for h in tagged if h.get(key) is val])

    return {
        "untagged": len(closed) - len(tagged),
        "fvg_align": {"yes": pick("fvg_align", True), "no": pick("fvg_align", False)},
        "ob_align": {"yes": pick("ob_align", True), "no": pick("ob_align", False)},
        "both": agg([h for h in tagged if h.get("fvg_align") is True and h.get("ob_align") is True]),
        "none": agg([h for h in tagged if h.get("fvg_align") is False and h.get("ob_align") is False]),
    }


def _context_stats(history):
    """Baglam etiketlerine gore kapanan islemlerin ozeti (sadece olcum). Hafta ici/sonu eski kayitlar icin de hesaplanir."""
    closed = [h for h in history if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") in ("WIN", "LOSS")]

    def agg(items):
        n = len(items)
        if not n:
            return {"n": 0, "wr": 0.0, "avg_r": 0.0, "net_r": 0.0}
        net = sum(float(h.get("pnl_r") or 0.0) for h in items)
        wins = sum(1 for h in items if h.get("status") == "WIN")
        return {"n": n, "wr": round(wins / n * 100.0, 1), "avg_r": round(net / n, 3), "net_r": round(net, 2)}

    def by(fn, keys):
        buckets = {k: [] for k in keys}
        for h in closed:
            try:
                k = fn(h)
            except Exception:
                k = None
            if k in buckets:
                buckets[k].append(h)
        return {k: agg(v) for k, v in buckets.items()}

    def bucket(val, edges, names):
        if val is None:
            return None
        for e, nm in zip(edges, names):
            if float(val) < e:
                return nm
        return names[-1]

    def weekend(h):
        ts = int(h.get("created_ts_ms") or 0)
        if not ts:
            return None
        return "SONU" if datetime.fromtimestamp(ts / 1000.0, timezone.utc).weekday() >= 5 else "ICI"

    return {
        "untagged": sum(1 for h in closed if h.get("btc_align") is None and h.get("htf_align") is None),
        "btc_align": by(lambda h: h.get("btc_align"), ("UYUMLU", "ZIT", "NÖTR")),
        "htf_align": by(lambda h: h.get("htf_align"), ("UYUMLU", "ZIT", "NÖTR")),
        "ext": by(lambda h: bucket(h.get("ext_atr"), (2, 4, 6), ("lt2", "2to4", "4to6", "ge6")),
                  ("lt2", "2to4", "4to6", "ge6")),
        "cluster": by(lambda h: bucket(h.get("cluster_1h"), (6, 16), ("c0_5", "c6_15", "c16")),
                      ("c0_5", "c6_15", "c16")),
        "open_same": by(lambda h: bucket(h.get("open_same_side"), (5, 15), ("o0_4", "o5_14", "o15")),
                        ("o0_4", "o5_14", "o15")),
        "weekend": by(weekend, ("ICI", "SONU")),
    }


def _whatif_stats(history):
    """SADECE OLCUM. (1) 'X R'da stopu girise cek' ve (2) 'TP1'i X R'a cek (tamami orada kapanir)' ne kadar degistirirdi?
    Sadece replay ile izlenmis (wi alani olan) KAPANAN islemler. Gercek sonuc tablosu degismez."""
    closed = [h for h in history if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS
              and h.get("status") in ("WIN", "LOSS") and isinstance(h.get("wi"), dict)]
    out = {"n": len(closed), "be": [], "tp": [], "note": "ayni dakika sirasi bilinemez; hafif iyimser"}
    if not closed:
        return out
    actual = sum(float(h.get("pnl_r") or 0.0) for h in closed)
    out["actual_net_r"] = round(actual, 2)
    for x in WHATIF_R:
        k = str(int(round(x * 10)))
        reached = [h for h in closed if h["wi"].get("t" + k)]
        be_hit = [h for h in reached if h["wi"].get("b" + k)]
        alt = sum((-float(h.get("cost_r") or 0.0)) if (h["wi"].get("b" + k)) else float(h.get("pnl_r") or 0.0)
                  for h in closed)
        out["be"].append({"x": x, "reached": len(reached), "back_to_entry": len(be_hit),
                          "alt_net_r": round(alt, 2), "delta_r": round(alt - actual, 2)})
        # TP1'i x R'a cekersek: x'e ulasan = +x - maliyet, ulasamayan = gercek sonuc
        def hit(h):
            if h["wi"].get("t" + k):
                return True
            try:
                return int(h.get("stage", 0)) >= 1 and float(h.get("rr1") or 0.0) >= x - 1e-9
            except (TypeError, ValueError):
                return False
        hits = [h for h in closed if hit(h)]
        alt_tp = sum((x - float(h.get("cost_r") or 0.0)) if hit(h) else float(h.get("pnl_r") or 0.0) for h in closed)
        out["tp"].append({"x": x, "hit": len(hits), "hit_pct": round(len(hits) / len(closed) * 100.0, 1),
                          "alt_net_r": round(alt_tp, 2), "delta_r": round(alt_tp - actual, 2)})
    return out


def _event_stats(history):
    """SADECE OLCUM. Ayni saatte ayni yonde gelen sinyaller TEK olay sayilir (piyasa genelinde korele).
    Olay sonucu = uyelerinin ortalama R'i. 'Etkin ornek' = olay sayisi."""
    closed = [h for h in history if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") in ("WIN", "LOSS")]
    groups = {}
    for h in closed:
        ts = int(h.get("created_ts_ms") or 0)
        if not ts:
            continue
        groups.setdefault((h.get("side"), ts // 3600000), []).append(float(h.get("pnl_r") or 0.0))

    def agg(keys):
        ev = [sum(v) / len(v) for k, v in groups.items() if k[0] in keys]
        if not ev:
            return {"events": 0, "trades": 0, "win_events": 0, "avg_event_r": 0.0}
        return {"events": len(ev), "trades": sum(len(v) for k, v in groups.items() if k[0] in keys),
                "win_events": sum(1 for r in ev if r > 0), "avg_event_r": round(sum(ev) / len(ev), 3)}
    return {"all": agg(("LONG", "SHORT")), "LONG": agg(("LONG",)), "SHORT": agg(("SHORT",))}


def _stamp_live_r_locked(hist):
    """SADECE KAYIT: acik pozisyonlara anlik R (simdi kapatsaydik) yazar; disa aktarilan json'da gorunsun diye."""
    for h in hist:
        if h.get("status") != "BEKLIYOR":
            continue
        try:
            px = _trade_price(pair_to_swap(h.get("symbol", "")), None)
            if px is None:
                continue
            h["live_r"] = round(float(trade_pnl_r(h, "MANUAL", px)), 3)
            h["live_r_ts"] = now_ms()
        except Exception:
            continue


# =====================================================================
#  OGRENME / METRIKLER
# =====================================================================
def compute_learning_profile(history):
    concept_stats = {}
    group_stats = {k: {"win": 0, "loss": 0, "net_r": 0.0} for k in GROUP_SIGNAL_CODES}
    layer_stats = {k: {"activations": 0, "win": 0, "loss": 0, "net_r": 0.0} for k in GROUP_LAYER_CODES}
    combo_stats = {}
    symbol_stats = {}
    tf_stats = {}
    side_stats = {}
    regime_stats = {}
    fail_reasons = {}

    closed_trades = sorted(
        (h for h in history if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") in ("WIN", "LOSS")),
        key=lambda h: int(h.get("closed_ts_ms") or h.get("created_ts_ms") or 0), reverse=True,
    )
    for t in closed_trades:
        won = t.get("status") == "WIN"
        sym = t.get("symbol", "?")
        tf = t.get("tf", "?")

        for d_map, key in ((symbol_stats, sym), (tf_stats, tf),
                           (side_stats, t.get("side", "?")),
                           (regime_stats, t.get("regime", "?"))):
            st = d_map.setdefault(key, {"win": 0, "loss": 0, "net_r": 0.0})
            if won:
                st["win"] += 1
            else:
                st["loss"] += 1
            st["net_r"] = round(st["net_r"] + float(t.get("pnl_r", 0.0)), 2)

        abcd_map = (t.get("abcd_groups") or {}) if t.get("grp_ver") in (3, 4) else {}
        for g_code in GROUP_SIGNAL_CODES:
            if abcd_map.get(g_code):
                gs = group_stats[g_code]
                gs["win" if won else "loss"] += 1
                gs["net_r"] = round(gs["net_r"] + float(t.get("pnl_r", 0.0)), 2)
        for layer_code in GROUP_LAYER_CODES:
            if abcd_map.get(layer_code):
                ls = layer_stats[layer_code]
                ls["activations"] += 1
                ls["win" if won else "loss"] += 1
                ls["net_r"] = round(ls["net_r"] + float(t.get("pnl_r", 0.0)), 2)
        combo = t.get("abcd_code") if t.get("grp_ver") in (3, 4) else None
        if combo:
            cb = combo_stats.setdefault(combo, {"win": 0, "loss": 0, "net_r": 0.0})
            cb["win" if won else "loss"] += 1
            cb["net_r"] = round(cb["net_r"] + float(t.get("pnl_r", 0.0)), 2)

        c_pairs = []
        for c_name in (t.get("concepts") or []):
            name = c_name.split(" ", 1)[1] if " " in c_name else c_name
            base_c = name.split(" ·")[0].strip()
            if base_c in MAIN_CONCEPTS:
                c_pairs.append((c_name, base_c))

        for base_c in {b for _, b in c_pairs}:
            cs = concept_stats.setdefault(base_c, {"win": 0, "loss": 0, "mult": 1.0})
            if won:
                cs["win"] += 1
            else:
                cs["loss"] += 1
        if not won:
            for c_name, _ in c_pairs:
                fail_reasons[c_name] = fail_reasons.get(c_name, 0) + 1

    concept_mults = {}
    for c_name, cs in concept_stats.items():
        tot = cs["win"] + cs["loss"]
        if tot >= 30:
            wr = cs["win"] / tot
            mult = max(0.90, min(1.10, 1.0 + (wr - 0.45) * 0.5))
        else:
            mult = 1.0
        cs["mult"] = round(mult, 2)
        concept_mults[c_name] = mult

    blocked = []

    total_wl = len(closed_trades)
    top_fails = sorted(fail_reasons.items(), key=lambda x: -x[1])[:5]

    def finalize_table(src, is_symbol=False):
        out = []
        for k, v in src.items():
            tot = v["win"] + v["loss"]
            wr = round(v["win"] / tot * 100.0, 1) if tot else 0.0
            lbl = swap_to_pair(k) if is_symbol else k
            out.append({"name": lbl, "win": v["win"], "loss": v["loss"], "wr": wr, "net_r": v.get("net_r", 0.0)})
        out.sort(key=lambda x: (-x["net_r"], -x["wr"]))
        return out

    groups_table = []
    for g_code in GROUP_SIGNAL_CODES:
        gs = group_stats[g_code]
        tot = gs["win"] + gs["loss"]
        groups_table.append({"code": g_code, "name": GROUP_LABELS[g_code], "win": gs["win"], "loss": gs["loss"],
                             "wr": round(gs["win"] / tot * 100.0, 1) if tot else 0.0, "net_r": gs["net_r"]})
    confluence_table = []
    for layer_code in GROUP_LAYER_CODES:
        ls = layer_stats[layer_code]
        n_layer = ls["win"] + ls["loss"]
        confluence_table.append({"code": layer_code, "name": GROUP_LABELS[layer_code],
                                 "activations": ls["activations"], "win": ls["win"], "loss": ls["loss"],
                                 "wr": round(ls["win"] / n_layer * 100.0, 1) if n_layer else 0.0,
                                 "net_r": ls["net_r"],
                                 "note": "Yalnızca bu katmanın eşlik ettiği ana grup işlemleridir; bağımsız strateji sonucu değildir."})
    combos_table = []
    for code, cb in combo_stats.items():
        tot = cb["win"] + cb["loss"]
        combos_table.append({"code": code, "win": cb["win"], "loss": cb["loss"],
                             "wr": round(cb["win"] / tot * 100.0, 1) if tot else 0.0, "net_r": cb["net_r"]})
    combos_table.sort(key=lambda x: (-x["net_r"], -x["wr"]))

    return {
        "concept_mults": concept_mults,
        "groups_table": groups_table,
        "confluence_table": confluence_table,
        "combos_table": combos_table,
        "concepts_table": sorted(
            [{"name": k, **v, "wr": round(v["win"] / max(1, v["win"] + v["loss"]) * 100.0, 1)} for k, v in concept_stats.items()],
            key=lambda x: (-x["mult"], -x["wr"]),
        ),
        "symbols_table": finalize_table(symbol_stats, is_symbol=True),
        "tfs_table": finalize_table(tf_stats, is_symbol=False),
        "sides_table": finalize_table(side_stats, is_symbol=False),
        "regimes_table": finalize_table(regime_stats, is_symbol=False),
        "top_fail_reasons": [{"reason": r, "count": c} for r, c in top_fails],
        "blocked_symbols": [swap_to_pair(s) for s in blocked],
        "learned_trades": total_wl,
    }


def _bootstrap_confidence_intervals(values, samples=CI_BOOTSTRAP_SAMPLES):
    """Dairesel moving-block bootstrap; kisa zaman bagimliligini IID'den daha iyi korur."""
    vals = [float(x) for x in values]
    n = len(vals)
    if n < 2:
        return None
    rng = random.Random(20261126 + n)
    block = min(5, max(2, int(round(n ** 0.5))))
    net_samples, exp_samples = [], []
    for _ in range(max(100, int(samples))):
        draw = []
        while len(draw) < n:
            start = rng.randrange(n)
            for j in range(block):
                draw.append(vals[(start + j) % n])
                if len(draw) >= n:
                    break
        total = sum(draw)
        net_samples.append(total)
        exp_samples.append(total / n)
    net_samples.sort()
    exp_samples.sort()
    lo = int(0.025 * (len(net_samples) - 1))
    hi = int(0.975 * (len(net_samples) - 1))
    return {"net_r_95": [round(net_samples[lo], 2), round(net_samples[hi], 2)],
            "expectancy_r_95": [round(exp_samples[lo], 3), round(exp_samples[hi], 3)],
            "method": f"Dairesel moving-block bootstrap (blok={block}); parite korelasyonu/eşzamanlı portföy riski modellenmez"}

def _calc_metrics_from_trades(trades):
    if not trades:
        return {"trades": 0, "win_rate": 0.0, "profit_factor": 0.0,
                "max_drawdown_r": 0.0, "expectancy_r": 0.0, "avg_rr": 0.0,
                "net_r": 0.0, "sl_rate": None, "tp1_rate": None, "tp2_rate": None,
                "tp3_rate": None, "be_rate": None, "timeout_rate": None, "avg_cost_r": 0.0,
                "ci95": None, "sample_warning": "ÖRNEKLEM YOK"}
    ordered = sorted(trades, key=lambda t: int(t.get("ts", 0) or 0))
    vals = [float(t.get("net_r", 0.0)) for t in ordered]
    wins, losses = [x for x in vals if x > 0], [x for x in vals if x <= 0]
    gross_win, gross_loss = sum(wins), abs(sum(losses))
    eq = peak = max_dd = 0.0
    for value in vals:
        eq += value
        peak = max(peak, eq)
        max_dd = max(max_dd, peak - eq)
    avg_win = gross_win / len(wins) if wins else 0.0
    avg_loss = gross_loss / len(losses) if losses else 0.0
    payoff = avg_win / avg_loss if avg_loss > 0 else avg_win
    pf = gross_win / gross_loss if gross_loss > 0 else (99.0 if gross_win > 0 else 0.0)
    n = len(vals)
    return {
        "trades": n, "win_rate": round(len(wins) / n * 100.0, 1),
        "profit_factor": round(min(pf, 99.0), 2), "max_drawdown_r": round(max_dd, 2),
        "expectancy_r": round(sum(vals) / n, 3), "avg_rr": round(payoff, 2),
        "net_r": round(sum(vals), 2),
        "sl_rate": round(sum(1 for t in ordered if t.get("exit") == "SL") / n * 100.0, 1),
        "tp1_rate": round(sum(1 for t in ordered if int(t.get("stage_at_exit", 0)) >= 1) / n * 100.0, 1),
        "tp2_rate": round(sum(1 for t in ordered if int(t.get("stage_at_exit", 0)) >= 2) / n * 100.0, 1),
        "tp3_rate": round(sum(1 for t in ordered if t.get("exit") == "TP3") / n * 100.0, 1),
        "be_rate": round(sum(1 for t in ordered if t.get("exit") == "BE") / n * 100.0, 1),
        "timeout_rate": round(sum(1 for t in ordered if t.get("exit") == "TIMEOUT") / n * 100.0, 1),
        "avg_cost_r": round(sum(float(t.get("cost_r", 0.0)) for t in ordered) / n, 3),
        "ci95": _bootstrap_confidence_intervals(vals),
        "sample_warning": None if n >= CI_MIN_SAMPLE else f"ÖRNEKLEM AZ: {n}/{CI_MIN_SAMPLE} işlem; CI geniş ve kararsız olabilir.",
    }

def compute_supply_demand_research(history):
    """Independent forward-PAPER metrics per engine and timeframe; never pool engines for selection."""
    rows = [dict(r) for r in (history or []) if r.get("strategy_engine") in ACTIVE_STRATEGY_IDS]

    def metric(items):
        closed = sorted((r for r in items if r.get("status") in ("WIN", "LOSS")),
                        key=lambda r: int(r.get("closed_ts_ms") or r.get("created_ts_ms") or 0))
        wins = [r for r in closed if float(r.get("pnl_r") or 0.0) > 0]
        losses = [r for r in closed if float(r.get("pnl_r") or 0.0) <= 0]
        gross_win = sum(float(r.get("pnl_r") or 0.0) for r in wins)
        gross_loss = abs(sum(float(r.get("pnl_r") or 0.0) for r in losses))
        net = gross_win - gross_loss
        equity = peak = dd = 0.0
        for r in closed:
            equity += float(r.get("pnl_r") or 0.0)
            peak = max(peak, equity)
            dd = max(dd, peak - equity)
        n = len(closed)
        return {
            "signals": len(items), "closed": n, "open": sum(1 for r in items if r.get("status") == "BEKLIYOR"),
            "wins": len(wins), "losses": len(losses),
            "win_rate": round(len(wins) / n * 100.0, 1) if n else None,
            "net_r": round(net, 3), "expectancy_r": round(net / n, 4) if n else None,
            "profit_factor": round(gross_win / gross_loss, 3) if gross_loss else (99.0 if gross_win else 0.0),
            "max_drawdown_r": round(dd, 3),
            "sample_warning": f"Örneklem az: {n}/30 kapanmış işlem." if n < 30 else None,
        }

    strategies = []
    for engine in ACTIVE_STRATEGY_IDS:
        engine_rows = [r for r in rows if r.get("strategy_engine") == engine]
        by_tf = {tf: metric([r for r in engine_rows if r.get("tf") == tf]) for tf in ALL_SCAN_TFS}
        by_entry = {variant: metric([r for r in engine_rows if r.get("entry_variant") == variant])
                    for variant in sorted({str(r.get("entry_variant") or "UNKNOWN") for r in engine_rows})}
        strategies.append({"code": engine, "name": STRATEGY_LABELS.get(engine, engine),
                           **metric(engine_rows), "by_tf": by_tf, "by_entry": by_entry})
    return {"strategies": strategies, "provisional_leader": None,
            "decision": "FORWARD_PAPER_ONLY",
            "minimum_closed_trades_for_provisional_leader": 30,
            "source": "İki motorun sonuçları ayrı ayrı tutulur; motor/zaman dilimi örnekleri birbirine eklenmez."}


# =====================================================================
#  DURUM (TEMİZ Supply & Demand OTURUMU -> KALICI YENİ OTURUM KAYITLARI)
# =====================================================================
loaded_hist = load_json_file(HISTORY_FILE, [])
initial_hist = loaded_hist if isinstance(loaded_hist, list) else []
initial_ui = load_json_file(UI_STATE_FILE, {})
if not isinstance(initial_ui, dict):
    initial_ui = {}

# Mevcut JSON/JSONL geçmişini ilk geçişten önce yedekle; kaynak kayıtları yedekte kalır.
JSON_BACKUP_DIR = os.path.join(BASE_DIR, "supply_demand_json_backups_v3")
def backup_existing_json_files():
    stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
    paths = (HISTORY_FILE, LEARN_FILE, UI_STATE_FILE, CANDIDATE_LOG_FILE)
    existing = [path for path in paths if os.path.isfile(path)]
    if not existing:
        return []
    os.makedirs(JSON_BACKUP_DIR, exist_ok=True)
    saved = []
    for path in existing:
        target = os.path.join(JSON_BACKUP_DIR, f"{stamp}_{os.path.basename(path)}")
        try:
            shutil.copy2(path, target)
            saved.append(target)
        except OSError as exc:
            log.warning("Geçmiş yedeklenemedi (%s): %s", path, exc)
    return saved

JSON_BACKUPS_CREATED = backup_existing_json_files()
PROFILE_MIGRATION_REQUIRED = (initial_ui.get("strategy_profile_id") != PRO_STRATEGY_PROFILE_ID)

if PROFILE_MIGRATION_REQUIRED:
    # Yeni Supply & Demand paneli ilk kez açılırken eski V5.2/önceki oturum işlemlerini
    # yeni performans geçmişine TAŞIMA. Eski dosyalar yukarıda yedeklendi.
    log.info("Temiz Supply & Demand PAPER oturumu başlatılıyor; diğer botların kayıtları ayrıdır.")
    initial_hist = []
    initial_ui["strategy_profile_id"] = PRO_STRATEGY_PROFILE_ID
    initial_ui["net_1x_offset"] = 0.0
    initial_ui["closed_hidden_ids"] = []
    initial_ui["closed_cleared_at_ms"] = 0
    save_json_file(HISTORY_FILE, [])
    save_json_file(UI_STATE_FILE, initial_ui)
    # Aday tanı günlüğü de yeni oturum için sıfırdan başlasın; varsa yedeği duruyor.
    try:
        with open(CANDIDATE_LOG_FILE, "w", encoding="utf-8"):
            pass
    except OSError as exc:
        log.warning("Aday günlüğü temiz başlatılamadı: %s", exc)
else:
    # Koruyucu kural: yeni oturumda hiçbir eski/etiketsiz strateji işlemi görünemez.
    _filtered_hist = [h for h in initial_hist if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS]
    if len(_filtered_hist) != len(initial_hist):
        initial_hist = _filtered_hist
        save_json_file(HISTORY_FILE, initial_hist)
    SEEN_DIAG = {}

# Öğrenme/performans tablosu yalnızca bu temiz Supply & Demand oturumunun kayıtlarından hesaplanır.
initial_learn = compute_learning_profile(initial_hist)
save_json_file(LEARN_FILE, initial_learn)
SEEN_DIAG = {}

STATE = {
    "tf": initial_ui.get("tf", "4H") if initial_ui.get("tf") in ALL_SCAN_TFS else "4H",
    "price_mode": initial_ui.get("price_mode", "LAST") if initial_ui.get("price_mode") in ("LAST", "MARK", "INDEX") else "LAST",
    "selected_pair": initial_ui.get("selected_pair", "BTC/USDT"),
    "chart_trade_id": None,
    "bell_enabled": bool(initial_ui.get("bell_enabled", True)),
    "radio_enabled": bool(initial_ui.get("radio_enabled", False)),
    "radio_vol": int(initial_ui.get("radio_vol", 30)),
    "radio_idx": int(initial_ui.get("radio_idx", 0)),
    "leverage": max(1, min(125, int(initial_ui.get("leverage", 2) or 2))),
    "scanning": False,
    "last_scan": None,
    "scan_ok": 0,
    "scan_total": len(FALLBACK_CRYPTO_PAIRS),
    "scan_errors": 0,
    "ws_connected": False,
    "ws_status": "BAĞLANIYOR",
    "ws_reconnects": 0,
    "crypto_pairs": list(FALLBACK_CRYPTO_PAIRS),
    "last_prices": {},
    "bid_ask": {},
    "mark_prices": {},
    "index_prices": {},
    "swap_ok": set(),
    "idx_ok": set(),
    "items": [],
    "history": initial_hist,
    "learning": initial_learn,
    "backtest": None,
    "backtest_multi": None,
    "block_summary": None,
    "latest_signal_pair": None,
    "latest_signal_ts": 0,
    "net_1x_offset": (0.0 if PROFILE_MIGRATION_REQUIRED else float(initial_ui.get("net_1x_offset", 0.0) or 0.0)),
    "closed_hidden_ids": list(initial_ui.get("closed_hidden_ids") or []),
    "closed_cleared_at_ms": int(initial_ui.get("closed_cleared_at_ms") or 0),
}
LOCK = threading.Lock()
WAKE = threading.Event()
WS_SYNC = threading.Event()
WS_CLIENT = None
WS_CLIENT_BIZ = None


def persist_ui_state_locked():
    save_json_file(UI_STATE_FILE, {
        "tf": STATE["tf"],
        "price_mode": STATE["price_mode"],
        "selected_pair": STATE["selected_pair"],
        "bell_enabled": STATE["bell_enabled"],
        "radio_enabled": STATE["radio_enabled"],
        "radio_vol": STATE["radio_vol"],
        "radio_idx": STATE["radio_idx"],
        "leverage": STATE["leverage"],
        "net_1x_offset": round(float(STATE.get("net_1x_offset", 0.0) or 0.0), 4),
        "closed_hidden_ids": list(STATE.get("closed_hidden_ids") or []),
        "closed_cleared_at_ms": int(STATE.get("closed_cleared_at_ms") or 0),
        "strategy_profile_id": PRO_STRATEGY_PROFILE_ID,
    })


def _pending_symbols_locked():
    return {h["symbol"] for h in STATE["history"]
            if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") == "BEKLIYOR"}


def _crypto_active_price(sym, fallback_px):
    now_m = now_ms()
    mode = STATE["price_mode"]
    if mode == "MARK":
        b, lbl = STATE["mark_prices"].get(sym), "MARK (OKX SWAP)"
    elif mode == "INDEX":
        b, lbl = STATE["index_prices"].get(sym), "INDEX (OKX SWAP)"
    else:
        b, lbl = STATE["last_prices"].get(sym), "LAST (OKX SWAP)"
    if not b and mode != "LAST":
        b = STATE["last_prices"].get(sym)
        if b:
            lbl += " · LAST yedek"
    if not b:
        return {"price": fallback_px, "fresh": False, "label": lbl, "age_ms": 0}
    age_ms = max(0, now_m - b["ts_ms"])
    return {"price": b["price"], "fresh": (age_ms / 1000.0) <= SOFT_STALE_CRYPTO_SEC, "label": lbl, "age_ms": age_ms}


def _apply_price_to_candles(it, px, now_m):
    cs = it.get("candles")
    if not cs or px is None:
        return
    tf_ms = TF_SEC.get(it.get("tf", "4H"), 14400) * 1000
    last = cs[-1]
    if now_m >= last["ts"] + tf_ms:
        last["closed"] = True
        new_ts = last["ts"] + tf_ms * ((now_m - last["ts"]) // tf_ms)
        op = last["close"]
        cs.append({"ts": new_ts, "open": op, "high": max(op, px), "low": min(op, px),
                   "close": px, "vol": 0.0, "closed": False})
        if len(cs) > CANDLE_LIMIT:
            del cs[:len(cs) - CANDLE_LIMIT]
    else:
        last["close"] = px
        if px > last["high"]:
            last["high"] = px
        if px < last["low"]:
            last["low"] = px
    it["tick_ts_ms"] = now_m


def _refresh_item_price_locked(sym, now_m):
    for it in STATE["items"]:
        if it["id"] == sym and it.get("candles"):
            p = _crypto_active_price(sym, it["base_price"])
            if not p.get("fresh"):
                return
            _apply_price_to_candles(it, p["price"], now_m)
            it["price_age_ms"] = p.get("age_ms")
            it["price_source"] = p.get("label")
            return


def _observed_spread_info(sym):
    """Son bilinen bid/ask spread'ini döndürür; hiçbir zaman tek başına sinyal engellemez."""
    try:
        with LOCK:
            q = dict((STATE.get("bid_ask") or {}).get(sym) or {})
        bid, ask = float(q.get("bid") or 0.0), float(q.get("ask") or 0.0)
        if bid <= 0 or ask < bid:
            return {"spread_pct": None, "age_sec": None}
        mid = (bid + ask) / 2.0
        age = max(0.0, (now_ms() - int(q.get("ts_ms") or 0)) / 1000.0)
        return {"spread_pct": round((ask - bid) / max(mid, 1e-12) * 100.0, 5),
                "age_sec": round(age, 1)}
    except (TypeError, ValueError):
        return {"spread_pct": None, "age_sec": None}


def _trade_price(sym, fallback_px=None):
    """İşlem ve sinyal doğrulaması yalnızca güncel LAST fiyatını kullanır; bayat yedek kullanmaz."""
    b = STATE["last_prices"].get(sym)
    if not b or not b.get("price") or not b.get("ts_ms"):
        return None
    age_ms = max(0, now_ms() - int(b.get("ts_ms", 0)))
    if age_ms > PRICE_FRESHNESS_SEC * 1000.0:
        return None
    try:
        px = float(b["price"])
        return px if px > 0 else None
    except (TypeError, ValueError):
        return None


def _manual_close_price(sym):
    """Elle kapatma icin fiyat: once taze LAST; yoksa (ornegin hisse seans disi) son bilinen fiyat; o da yoksa
    son kapanmis mum. Donus: (fiyat, bayat_mi). Sadece panel takibi, borsaya emir gitmez."""
    px = _trade_price(sym, None)
    if px is not None:
        return px, False
    b = STATE["last_prices"].get(sym) or {}
    try:
        v = float(b.get("price") or 0.0)
        if v > 0:
            return v, True
    except (TypeError, ValueError):
        pass
    try:
        for tf in ("1H", "4H", "1D"):
            ent = CANDLE_CACHE.get((sym, tf))
            if ent and ent[1]:
                v = float(ent[1][-1].get("close") or 0.0)
                if v > 0:
                    return v, True
    except Exception:
        pass
    return None, False


LIVE_TICK_ADVANCES = False   # False: acik islemleri sadece 1 dk replay ilerletir (tek dogruluk kaynagi)


def resolve_pending_live_locked(now_m):
    if not LIVE_TICK_ADVANCES:
        return False
    changed = False
    for h in STATE["history"]:
        if h.get("status") != "BEKLIYOR":
            continue
        px = _trade_price(pair_to_swap(h["symbol"]), None)
        if px is None:
            continue
        before = int(h.get("stage", 0))
        advance_trade(h, px, px)
        if h.get("status") == "BEKLIYOR" and check_timeout(h, px, now_m):
            pass
        if h.get("status") != "BEKLIYOR" or int(h.get("stage", 0)) != before:
            changed = True
    if changed:
        STATE["learning"] = compute_learning_profile(STATE["history"])
        save_json_file(HISTORY_FILE, STATE["history"])
        save_json_file(LEARN_FILE, STATE["learning"])
    return changed


def manual_close_locked(trade_id):
    """Acik SANAL islemin kalan tamamini guncel LAST fiyatindan kapatir. Borsaya emir GONDERMEZ."""
    for h in STATE["history"]:
        if str(h.get("id")) != str(trade_id) or h.get("strategy_engine") not in ACTIVE_STRATEGY_IDS:
            continue
        if h.get("status") != "BEKLIYOR":
            return {"ok": False, "error": "Bu işlem zaten kapanmış."}
        px, stale = _manual_close_price(pair_to_swap(h.get("symbol", "")))
        if px is None:
            return {"ok": False, "error": "Hiç fiyat bilgisi yok; biraz sonra tekrar dene."}
        finish_trade(h, "MANUAL", px)
        if stale:
            h["exit_price_stale"] = True
        STATE["learning"] = compute_learning_profile(STATE["history"])
        save_json_file(HISTORY_FILE, STATE["history"])
        save_json_file(LEARN_FILE, STATE["learning"])
        return {"ok": True, "exit_price": h["exit_price"], "pnl_r": h["pnl_r"]}
    return {"ok": False, "error": "İşlem bulunamadı."}


def manual_close_all_locked():
    """Tum acik SANAL islemleri guncel LAST fiyatindan kapatir. Borsaya emir GONDERMEZ."""
    closed, skipped = 0, 0
    for h in STATE["history"]:
        if h.get("strategy_engine") not in ACTIVE_STRATEGY_IDS or h.get("status") != "BEKLIYOR":
            continue
        px, stale = _manual_close_price(pair_to_swap(h.get("symbol", "")))
        if px is None:
            skipped += 1
            continue
        try:
            finish_trade(h, "MANUAL", px)
            if stale:
                h["exit_price_stale"] = True
            closed += 1
        except Exception as exc:
            skipped += 1
            log.debug("Toplu kapatma hatasi (%s): %s", h.get("id"), exc)
    if closed:
        STATE["learning"] = compute_learning_profile(STATE["history"])
        save_json_file(HISTORY_FILE, STATE["history"])
        save_json_file(LEARN_FILE, STATE["learning"])
    return {"ok": True, "closed": closed, "skipped": skipped}


def _closed_trade_exit_price(h):
    if h.get("staged") and h.get("exit_price") is not None:
        try:
            v = float(h["exit_price"])
            if v > 0:
                return rp(v)
        except Exception:
            pass
    entry = float(h.get("entry") or 0.0)
    sl = float(h.get("sl") or entry)
    tp1 = float(h.get("tp1") or entry)
    tp2 = float(h.get("tp2") or tp1 or entry)
    tp3 = float(h.get("tp3") or tp2 or entry)
    reason = str(h.get("exit_reason") or "").upper()
    if reason == "SL":
        return rp(sl)
    if reason == "BE":
        return rp(entry)
    if reason in ("TP1", "TRAIL"):
        return rp(tp1)
    if reason == "TP2":
        return rp(tp2)
    if reason == "TP3":
        return rp(tp3)
    if h.get("exit_price") is not None:
        try:
            v = float(h["exit_price"])
            if v > 0:
                return rp(v)
        except Exception:
            pass
    if reason == "TIMEOUT":
        risk = _risk_abs(h)
        pnl_r = float(h.get("pnl_r") or 0.0)
        cost_r = float(h.get("cost_r") or 0.0)
        sgn = 1.0 if h.get("side") == "LONG" else -1.0
        if entry > 0 and risk > 0:
            est = entry + sgn * (pnl_r + cost_r) * risk
            if est > 0:
                return rp(est)
    return rp(tp1 if h.get("status") == "WIN" else sl)


def _closed_trade_1x_pct_from_history(h):
    """1X getiri % = net pnl_r x risk% (kismi cikislar ve maliyet DAHIL; pnl_r ile tutarli)."""
    exit_px = _closed_trade_exit_price(h)
    risk_pct = float(h.get("risk_pct") or 1.0)
    raw_pct = float(h.get("pnl_r") or 0.0) * risk_pct
    return round(raw_pct, 2), exit_px


def _build_closed_trades_locked(leverage):
    lev = max(1, min(125, int(leverage or 2)))
    out = []
    hidden_ids = {str(x) for x in (STATE.get("closed_hidden_ids") or [])}
    cleared_at = int(STATE.get("closed_cleared_at_ms") or 0)
    for idx_h, h in enumerate(STATE["history"]):
        if h.get("strategy_engine") not in ACTIVE_STRATEGY_IDS:
            continue
        st = h.get("status")
        if st not in ("WIN", "LOSS"):
            continue
        if not h.get("id"):
            h["id"] = f"closed-{idx_h}-{int(h.get('closed_ts_ms') or h.get('created_ts_ms') or 0)}"
        hid = str(h["id"])
        cts = int(h.get("closed_ts_ms") or h.get("created_ts_ms") or 0)
        if hid in hidden_ids or (cleared_at > 0 and cts > 0 and cts <= cleared_at):
            continue
        entry = float(h.get("entry") or 0.0)
        raw_pct, exit_px = _closed_trade_1x_pct_from_history(h)
        side = h.get("side", "LONG")
        # Kar/zarar %, panelde SECILI kaldiracla hesaplanir. Plan kaldiraci sadece bilgi icin ayri tutulur.
        try:
            plan_lev = float(h.get("plan_leverage") or 0.0)
        except (TypeError, ValueError):
            plan_lev = 0.0
        lev_h = float(lev)
        lev_pct = raw_pct * lev_h
        reason = h.get("exit_reason") or ("TP1" if st == "WIN" else "SL")
        out.append({
            "id": h.get("id", ""),
            "pair": h.get("pair") or swap_to_pair(h.get("symbol", "")),
            "tf": h.get("tf", ""),
            "side": side,
            "status": st,
            "asset_class": _hist_asset_class(h),
            "strategy_label": h.get("strategy_label") or ("Önceki strateji geçmişi" if h.get("strategy_engine") not in ACTIVE_STRATEGY_IDS else h.get("strategy_id")),
            "exit_reason": reason,
            "entry": rp(entry),
            "exit_price": exit_px,
            "raw_pct": round(raw_pct, 2),
            "lev_pct": round(lev_pct, 2),
            "leverage": int(lev),
            "plan_leverage": round(plan_lev, 2),
            "fvg_align": h.get("fvg_align"), "ob_align": h.get("ob_align"),
            "btc_align": h.get("btc_align"), "htf_align": h.get("htf_align"),
            "ext_atr": h.get("ext_atr"), "cluster_1h": h.get("cluster_1h"),
            "post_sl": _post_sl_view(h) if (st == "LOSS" and (h.get("exit_reason") or "SL") == "SL") else None,
            "peak_pct": _peak_pct(h),
            "post_ex": _post_ex_view(h) if h.get("exit_reason") in ("TRAIL", "BE", "TP3", "MANUEL") else None,
            "pnl_r": float(h.get("pnl_r") or 0.0),
            "opened_at": h.get("date_time") or h.get("time") or "-",
            "closed_at": h.get("closed_time") or "-",
        })
    return out[:60]


# =====================================================================
#  WS: abonelikler (OKX SWAP kontratlari) ve mesajlar
# =====================================================================
def compute_ws_desired():
    with LOCK:
        tf = STATE["tf"]
        valid = set(STATE["crypto_pairs"])
        focus = []
        sel_sym = pair_to_swap(STATE["selected_pair"])
        if sel_sym in valid:
            focus.append(sel_sym)
        for h in STATE["history"]:
            if h.get("strategy_engine") not in ACTIVE_STRATEGY_IDS:
                continue
            sym_h = pair_to_swap(h.get("symbol", ""))
            if h.get("status") == "BEKLIYOR" and sym_h in valid and sym_h not in focus:
                focus.append(sym_h)
        focus = focus[:10]
    # Match the original panel: tickers + mark-price for the focused symbols,
    # and only the currently selected chart timeframe on the Business socket.
    # Both strategy engines on all three TFs are built from the REST candle cache; do not
    # multiply chart WS subscriptions by three unnecessarily.
    bar = OKX_WS_BAR.get(tf, "candle4H")
    pub_args, biz_args = [], []
    for sym in focus:
        pub_args.append({"channel": "tickers", "instId": sym})
        pub_args.append({"channel": "mark-price", "instId": sym})
        biz_args.append({"channel": bar, "instId": sym})
    return pub_args, biz_args


def ws_sync_loop():
    while True:
        WS_SYNC.wait(6.0)
        WS_SYNC.clear()
        try:
            pub_args, biz_args = compute_ws_desired()
            if WS_CLIENT:
                WS_CLIENT.set_desired(pub_args)
            if WS_CLIENT_BIZ:
                WS_CLIENT_BIZ.set_desired(biz_args)
        except Exception:
            log.exception("WS senkron hatası")


def on_ws_status(status_text, attempt):
    with LOCK:
        STATE["ws_status"] = status_text
        STATE["ws_connected"] = status_text.startswith("BAĞLI")
        if attempt > 0:
            STATE["ws_reconnects"] += 1
    if status_text.startswith("BAĞLI"):
        WS_SYNC.set()


def on_ws_message(msg):
    if msg.get("event"):
        if msg.get("event") == "error":
            log.warning("OKX WS hata: %s", msg.get("msg"))
        return
    arg = msg.get("arg") or {}
    ch = arg.get("channel") or ""
    inst = arg.get("instId") or ""
    rows = msg.get("data") or []
    if not rows:
        return
    m_now = now_ms()
    with LOCK:
        valid = set(STATE["crypto_pairs"]) | {pair_to_swap(s) for s in _pending_symbols_locked()}
        tf_now = STATE["tf"]
        for row in rows:
            try:
                if ch == "tickers" and inst in valid and row.get("last") not in (None, ""):
                    ts_v = int(row.get("ts") or m_now)
                    STATE["last_prices"][inst] = {"price": float(row["last"]), "ts_ms": ts_v, "src": "ws"}
                    try:
                        bid, ask = float(row.get("bidPx") or 0.0), float(row.get("askPx") or 0.0)
                        if bid > 0 and ask >= bid:
                            STATE.setdefault("bid_ask", {})[inst] = {"bid": bid, "ask": ask,
                                                                     "ts_ms": ts_v, "src": "ws"}
                    except (TypeError, ValueError):
                        pass
                    _refresh_item_price_locked(inst, m_now)
                elif ch == "mark-price" and inst in valid and row.get("markPx") not in (None, ""):
                    ts_v = int(row.get("ts") or m_now)
                    STATE["mark_prices"][inst] = {"price": float(row["markPx"]), "ts_ms": ts_v, "src": "ws"}
                    _refresh_item_price_locked(inst, m_now)
                elif ch == OKX_WS_BAR.get(tf_now) and inst in valid and isinstance(row, list) and len(row) >= 5:
                    c_ts = int(row[0])
                    c_o, c_h, c_l, c_c = float(row[1]), float(row[2]), float(row[3]), float(row[4])
                    c_v = float(row[5]) if len(row) > 5 else 0.0
                    c_closed = (row[8] == "1") if len(row) > 8 else False
                    for it in STATE["items"]:
                        if it["id"] == inst and it.get("candles") and it.get("tf") == tf_now:
                            cs = it["candles"]
                            if cs[-1]["ts"] == c_ts:
                                cs[-1]["open"] = c_o
                                cs[-1]["high"] = max(c_h, cs[-1]["high"] if not c_closed else c_h)
                                cs[-1]["low"] = min(c_l, cs[-1]["low"] if not c_closed else c_l)
                                cs[-1]["close"] = c_c
                                cs[-1]["vol"] = c_v
                                cs[-1]["closed"] = c_closed
                            elif c_ts > cs[-1]["ts"]:
                                cs[-1]["closed"] = True
                                cs.append({"ts": c_ts, "open": c_o, "high": c_h, "low": c_l, "close": c_c, "vol": c_v, "closed": c_closed})
                                it["candles"] = cs[-CANDLE_LIMIT:]
                            break
            except Exception as e:
                log.debug("WS satir isleme hatasi (%s): %s", inst, e)


# =====================================================================
#  FIYAT DONGUSU (taramadan bagimsiz, 2sn)
# =====================================================================
def price_loop():
    cycle = 0
    while True:
        t0 = time.time()
        try:
            with LOCK:
                need = set(STATE["crypto_pairs"]) | {pair_to_swap(s) for s in _pending_symbols_locked()}
            started = now_ms()
            last_m, mark_m, idx_m, bid_ask_m = fetch_okx_rest_snapshot(need, with_mark_idx=(cycle % 2 == 0))
            m_now = now_ms()
            with LOCK:
                for src_map, dst in ((last_m, STATE["last_prices"]), (mark_m, STATE["mark_prices"]), (idx_m, STATE["index_prices"])):
                    for k, v in src_map.items():
                        cur = dst.get(k)
                        if cur and cur.get("src") == "ws" and cur["ts_ms"] >= started:
                            continue
                        dst[k] = {"price": v["price"], "ts_ms": v.get("ts_ms", m_now), "src": "rest"}
                for k, v in bid_ask_m.items():
                    cur = STATE.setdefault("bid_ask", {}).get(k)
                    if cur and cur.get("src") == "ws" and int(cur.get("ts_ms", 0)) >= started:
                        continue
                    STATE["bid_ask"][k] = dict(v)
                if mark_m:
                    STATE["swap_ok"] |= set(mark_m.keys())
                if idx_m:
                    STATE["idx_ok"] |= set(idx_m.keys())
                for it in STATE["items"]:
                    if it.get("candles"):
                        p = _crypto_active_price(it["id"], it["base_price"])
                        _apply_price_to_candles(it, p["price"], m_now)
                resolve_pending_live_locked(m_now)
            if cycle == 1:
                WS_SYNC.set()
        except Exception as e:
            log.warning("fiyat döngüsü: %s", e)
        cycle += 1
        time.sleep(max(0.3, PRICE_POLL_SEC - (time.time() - t0)))


# =====================================================================
#  TARAMA (1H, 4H, 1D araliklari + secili grafik TF otomatik analiz eder)
# =====================================================================
def compute_btc_bias_map():
    return {tf_k: "INDEPENDENT" for tf_k in ("1H", "4H", "1D")}




def _sd_aux_confirmation(aux_rows, signal):
    """30m only adds a note; it never blocks or independently creates a signal."""
    try:
        tf = signal.get("tf")
        signal_close = int(signal.get("signal_ts_ms") or 0)
        side = signal.get("side")
        eligible = [r for r in (aux_rows or [])
                    if int(r.get("ts") or 0) + 30 * 60 * 1000 <= signal_close]
        if not eligible:
            return False
        last = eligible[-1]
        o, h, lo, close = (float(last[k]) for k in ("open", "high", "low", "close"))
        rng = max(h - lo, 1e-12)
        loc = (close - lo) / rng
        if side == "LONG":
            return close > o and loc >= 0.60
        return close < o and loc <= 0.40
    except Exception:
        return False

def fetch_and_analyze_one(sym, chart_tf, btc_bias_map, learn_snap, open24h, want_diag=False, market_snapshot=None):
    all_needed_tfs = list(dict.fromkeys([*ALL_SCAN_TFS, chart_tf]))
    closed_map, all_raw_map = {}, {}
    for tf_x in all_needed_tfs:
        try:
            cs = get_candles_cached(sym, tf_x)
        except Exception as e:
            log.debug("Mum çekilemedi (%s %s): %s", sym, tf_x, e)
            continue
        if cs:
            all_raw_map[tf_x] = cs
            cl = [c for c in cs if c["closed"]]
            if len(cl) >= 60:
                closed_map[tf_x] = cl

    chart_all = all_raw_map.get(chart_tf) or []
    if not chart_all or not closed_map:
        return None
    ref_tf = chart_tf if chart_tf in all_raw_map else next(iter(all_raw_map))
    ref_all = all_raw_map[ref_tf]
    tf_ms = TF_SEC.get(ref_tf, 14400) * 1000
    if (now_ms() - ref_all[-1]["ts"]) > tf_ms * 8:
        return None

    meta = {"id": sym, "pair": swap_to_pair(sym), "provider": "OKX SWAP"}
    with LOCK:
        last_info = STATE["last_prices"].get(sym)
        last_age_ms = max(0, now_ms() - int(last_info.get("ts_ms", 0))) if last_info else None
        last_fresh = bool(last_info and last_info.get("price") and last_age_ms is not None
                          and last_age_ms <= PRICE_FRESHNESS_SEC * 1000.0)
        live_px = float(last_info["price"]) if last_fresh else None
    if not last_fresh or live_px is None or live_px <= 0:
        return None

    if open24h and open24h > 0:
        chg = (live_px - open24h) / open24h * 100.0
    else:
        prev_c = closed_map[ref_tf][-1]["close"] if ref_tf in closed_map else ref_all[-1]["close"]
        chg = ((live_px - prev_c) / prev_c * 100.0) if prev_c else 0.0

    diag = [] if want_diag else None
    signals = evaluate_signal_all_tfs(meta, closed_map, live_px, btc_bias_map, learn_snap, diag=diag)
    aux_rows = closed_map.get(AUX_CONFIRM_TF) or []
    if signals and not aux_rows:
        try:
            aux_all = get_candles_cached(sym, AUX_CONFIRM_TF)
            aux_rows = [c for c in aux_all if c.get("closed", True)]
        except Exception:
            aux_rows = []
    if signals:
        spread_info = _observed_spread_info(sym)
        for sig in signals:
            tf_sig = sig.get("tf", chart_tf)
            sig.setdefault("cost_pct_est", roundtrip_cost_pct(tf_sig))
            risk_pct = float(sig.get("risk_pct") or 0.0)
            sig.setdefault("cost_r", round(roundtrip_cost_pct(tf_sig) / max(risk_pct, 1e-9), 3))
            sig["cost_source"] = "Tahmini round-trip maliyet + funding varsayımı; gerçek ücret değildir."
            sig["observed_spread_pct"] = spread_info.get("spread_pct")
            sig["spread_age_sec"] = spread_info.get("age_sec")
            sig["spread_gate"] = "INFO_ONLY"
            sig["volume_gate"] = "BOS_DISPLACEMENT_CHECK"
            signal_close_ts = int(sig.get("signal_ts_ms") or 0)
            eligible_aux = [r for r in aux_rows
                            if int(r.get("ts") or 0) + 30 * 60 * 1000 <= signal_close_ts]
            sig["aux_30m_confirmed"] = _sd_aux_confirmation(eligible_aux, sig) if eligible_aux else False
            if sig["aux_30m_confirmed"]:
                sig.setdefault("concepts", []).append("30M YARDIMCI TEYİT")
                aux_mark = eligible_aux[-1]
                sig["chart_annotations"].setdefault("markers", []).append({
                    "type": "AUX30", "ts": int(aux_mark["ts"]), "price": rp(float(aux_mark["close"])),
                    "label": "30M TEYİT", "side": sig["side"]})
        
    chart_rows = closed_map.get(chart_tf) or [c for c in chart_all if c.get("closed", True)]
    _, sd_chart_annotations = _sd_analyze_tf(meta, chart_tf, chart_rows, allow_signal=chart_tf in ALL_SCAN_TFS)
    _, ifvg_chart_annotations = _ifvg_analyze_tf(meta, chart_tf, chart_rows, allow_signal=False)
    chart_annotations = dict(sd_chart_annotations or {})
    chart_annotations["zones"] = list(chart_annotations.get("zones") or []) + list((ifvg_chart_annotations or {}).get("zones") or [])
    chart_annotations["levels"] = list(chart_annotations.get("levels") or []) + list((ifvg_chart_annotations or {}).get("levels") or [])
    chart_annotations["markers"] = list(chart_annotations.get("markers") or []) + list((ifvg_chart_annotations or {}).get("markers") or [])
    chart_annotations["ifvg_status"] = (ifvg_chart_annotations or {}).get("ifvg_status", "IFVG: YOK")
    chart_annotations["sweep_status"] = (ifvg_chart_annotations or {}).get("sweep_status", "LİKİDİTE SÜPÜRMESİ: YOK")
    sig = next((x for x in signals if x.get("tf") == chart_tf), None)

    return {
        "id": sym, "pair": meta["pair"], "provider": meta["provider"],
        "tf": chart_tf, "base_price": chart_all[-1]["close"], "open24h": open24h,
        "change_pct": round(chg, 2), "candles": chart_all[-500:],
        "signal": sig, "signals": signals, "chart_annotations": chart_annotations, "diag": diag, "price_source": "LAST (OKX SWAP)",
        "price_age_ms": last_age_ms, "price_fresh": True,
    }

def safe_fetch_analyze(sym, tf, btc_bias_map, learn_snap, open24h, want_diag=False, market_snapshot=None):
    try:
        return fetch_and_analyze_one(sym, tf, btc_bias_map, learn_snap, open24h, want_diag, market_snapshot)
    except Exception as e:
        log.warning("Parite analiz hatasi (%s %s): %s", sym, tf, e)
        return None


def _merged_items_locked(results_by_id, target_tf, live_set, order):
    base = {it["id"]: it for it in STATE["items"] if it.get("tf") == target_tf and it["id"] in live_set}
    base.update(results_by_id)
    return sorted(base.values(), key=lambda x: order.get(x["id"], 999999))


def cls_of_sig_ok(sig):
    """Hisse sınıfındaki adayları yalnızca izin verilen normal seanslarda al."""
    try:
        cls = asset_class_of(pair_to_swap(sig["symbol"]))
        return cls != "EQUITY" or equity_session_state() in EQUITY_TRADE_SESSIONS
    except Exception:
        return True


BURST_MAX_SAME_SIDE_60M = 3   # v3.2: ayni TF + ayni yonde 60 dk icinde en fazla 3 yeni sinyal (tum motorlar birlikte)


def _entry_quality_key(sig):
    """Toplu gelen adaylar arasinda siralama: giris bolgesine en yakin (kovalamayan) once, esitlikte daha fazla hedef alani olan once."""
    try:
        atr = float(sig.get("atr_value") or 0.0)
        entry = float(sig.get("entry") or 0.0)
        z = sig.get("entry_zone") or {}
        lo, hi = float(z.get("lo")), float(z.get("hi"))
        dist = max(lo - entry, entry - hi, 0.0) / atr if atr > 0 else 99.0
    except Exception:
        dist = 99.0
    try:
        room = float(sig.get("room_r") or 0.0)
    except Exception:
        room = 0.0
    return (round(dist, 3), -room)


def _burst_blocked(sig, hist, now_ms_value):
    cnt = 0
    for h in hist:
        if h.get("side") == sig.get("side") and h.get("tf") == sig.get("tf"):
            if now_ms_value - int(h.get("created_ts_ms", 0) or 0) <= 3_600_000:
                cnt += 1
    return cnt >= BURST_MAX_SAME_SIDE_60M


def run_scan(target_tf):
    with LOCK:
        STATE["scanning"] = True
        learn_snap = dict(STATE.get("learning") or {})
    try:
        live_pairs, disc_snap = discover_live_swap_pairs()
        with LOCK:
            STATE["crypto_pairs"] = live_pairs
            STATE["scan_total"] = len(live_pairs)
            for k, v in disc_snap.items():
                if k not in STATE["last_prices"]:
                    STATE["last_prices"][k] = {"price": v["price"], "ts_ms": v["ts_ms"], "src": "rest"}
        WS_SYNC.set()

        live_set = set(live_pairs)
        order = {s: i for i, s in enumerate(live_pairs)}
        btc_bias_map = compute_btc_bias_map()

        results_by_id, failed, done = {}, 0, 0
        diag_all = []
        with ThreadPoolExecutor(max_workers=MAX_WORKERS) as pool:
            futs = [
                pool.submit(safe_fetch_analyze, s, target_tf, btc_bias_map, learn_snap,
                            (disc_snap.get(s) or {}).get("open24h", 0.0), True, disc_snap.get(s) or {})
                for s in live_pairs
            ]
            for fut in as_completed(futs):
                r = fut.result()
                if r:
                    diag_all.append((r["id"], r.pop("diag", None)))
                    results_by_id[r["id"]] = r
                else:
                    failed += 1
                done += 1
                if done % 5 == 0:
                    with LOCK:
                        if STATE["tf"] == target_tf:
                            STATE["items"] = _merged_items_locked(results_by_id, target_tf, live_set, order)
                            STATE["scan_ok"] = len(results_by_id)
                            STATE["scan_total"] = len(live_pairs)
                            STATE["scan_errors"] = failed

        if failed > 0:
            log.info("Tarama ozeti (%s): %d/%d basarili, %d hatali/atladi", target_tf, len(results_by_id), len(live_pairs), failed)

        results = sorted(results_by_id.values(), key=lambda x: order.get(x["id"], 999999))
        cands = [sig for d in results for sig in (d.get("signals") or ([d["signal"]] if d.get("signal") else []))]
        cands.sort(key=lambda sig: (float(sig.get("score") or 0.0),
                                    {"1D": 3, "4H": 2, "1H": 1}.get(sig.get("tf"), 0)), reverse=True)

        catch_updates = catchup_pending_unlocked()
        try:
            post_updates = post_stop_unlocked()
        except Exception as exc:
            log.debug("Stop sonrasi takip basarisiz: %s", exc)
            post_updates = {}
        try:
            post_ex_updates = post_exit_unlocked()
        except Exception as exc:
            log.debug("Cikis sonrasi takip basarisiz: %s", exc)
            post_ex_updates = {}

        with LOCK:
            if STATE["tf"] == target_tf:
                STATE["items"] = _merged_items_locked(results_by_id, target_tf, live_set, order)

            m_now = now_ms()
            hist = [h for h in STATE["history"] if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS]
            STATE["history"] = hist

            for h in hist:
                if h.get("status") != "BEKLIYOR":
                    continue
                u = catch_updates.get(h.get("id"))
                if u:
                    replay_30m_candles(h, *u)
                if h.get("status") == "BEKLIYOR":
                    px = _trade_price(pair_to_swap(h["symbol"]), None)
                    check_timeout(h, px, m_now)

            if post_updates:
                for h in hist:
                    pu = post_updates.get(h.get("id"))
                    if pu and h.get("status") == "LOSS":
                        h.update(pu)
            if post_ex_updates:
                for h in hist:
                    pu = post_ex_updates.get(h.get("id"))
                    if pu and h.get("status") in ("WIN", "LOSS"):
                        h.update(pu)

            pending = [h for h in hist if h.get("status") == "BEKLIYOR"]
            seen_ids = {h.get("id") for h in hist}
            open_bases = {(h.get("strategy_engine"), base_asset(pair_to_swap(h.get("symbol", "")))) for h in pending}
            today_start = datetime.now().replace(hour=0, minute=0, second=0, microsecond=0).timestamp() * 1000
            today_cnt = sum(1 for h in hist if int(h.get("created_ts_ms", 0)) >= today_start)
            added = []
            cands = sorted(cands, key=_entry_quality_key)
            for sig in cands:
                sym = pair_to_swap(sig["symbol"])
                if sig.get("id") in seen_ids:
                    continue
                sig["asset_class"] = asset_class_of(sym)
                sig["session_state"] = equity_session_state() if sig["asset_class"] == "EQUITY" else "24/7"
                if not _has_valid_tp_sl(sig):
                    log.warning(
                        "PAPER adayı geçersiz TP/SL nedeniyle reddedildi: %s %s %s (%s)",
                        sig.get("symbol"), sig.get("tf"), sig.get("side"), sig.get("entry_variant"),
                    )
                    continue
                base = base_asset(sym)
                # One open virtual position per underlying coin AND engine. Distinct engines may coexist for clean A/B research; no shadow ledger.
                engine_base = (sig.get("strategy_engine", "SUPPLY_DEMAND"), base)
                if ONE_POSITION_PER_BASE and engine_base in open_bases:
                    continue
                if sig["asset_class"] == "EQUITY" and sig["session_state"] not in EQUITY_TRADE_SESSIONS:
                    continue
                if _burst_blocked(sig, hist, now_ms()):
                    log.info("TOPLU SINYAL SINIRI: %s %s %s 60 dk icinde %d sinyal dolu, atlandi",
                             sig.get("symbol"), sig.get("tf"), sig.get("side"), BURST_MAX_SAME_SIDE_60M)
                    continue
                px = _trade_price(sym, None)
                if px is None:
                    continue
                fixed = reanchor_signal(sig, px)
                if not fixed:
                    continue
                fixed.setdefault("last_processed_candle_ts", int(fixed.get("candle_ts") or 0))
                hist.insert(0, fixed)
                seen_ids.add(fixed["id"])
                open_bases.add(engine_base)
                added.append(fixed)

            if added:
                STATE["selected_pair"] = added[0]["pair"]
                STATE["latest_signal_pair"] = added[0]["pair"]
                STATE["latest_signal_ts"] = now_ms()
                persist_ui_state_locked()

            active_history = [h for h in hist if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") == "BEKLIYOR"]
            closed_history = [h for h in hist if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") != "BEKLIYOR"][:HISTORY_LIMIT]
            STATE["history"] = sorted(active_history + closed_history,
                                      key=lambda h: int(h.get("created_ts_ms", 0) or 0), reverse=True)
            try:
                _stamp_live_r_locked(STATE["history"])
            except Exception as exc:
                log.debug("live_r yazilamadi: %s", exc)
            STATE["learning"] = compute_learning_profile(STATE["history"])
            STATE["scan_ok"] = len(results)
            STATE["scan_total"] = len(live_pairs)
            STATE["scan_errors"] = failed
            STATE["last_scan"] = datetime.now().strftime("%H:%M:%S")
            save_json_file(HISTORY_FILE, STATE["history"])
            save_json_file(LEARN_FILE, STATE["learning"])
        if added:
            WS_SYNC.set()
    finally:
        with LOCK:
            STATE["scanning"] = False


def scanner_loop():
    while True:
        with LOCK:
            tf = STATE["tf"]
        try:
            run_scan(tf)
        except Exception:
            log.exception("Tarama hatası")
        WAKE.wait(SCAN_INTERVAL_SEC)
        WAKE.clear()


def quick_refresh_selected(tf):
    try:
        with LOCK:
            pair = STATE["selected_pair"]
        sym = pair_to_swap(pair)
        cs = get_okx_candles(sym, tf)
        if not cs:
            return
        with LOCK:
            if STATE["tf"] != tf:
                return
            for it in STATE["items"]:
                if it["id"] == sym:
                    it["candles"] = cs[-500:]
                    it["tf"] = tf
                    it["base_price"] = cs[-1]["close"]
                    break
            else:
                STATE["items"].append({
                    "id": sym, "pair": swap_to_pair(sym), "provider": "OKX SWAP", "tf": tf,
                    "base_price": cs[-1]["close"], "open24h": 0.0, "change_pct": 0.0,
                    "candles": cs[-500:], "signal": None, "chart_annotations": {},
                })
    except Exception as e:
        log.warning("Secili parite hizli yenileme hatasi (%s %s): %s", pair_to_swap(STATE.get("selected_pair", "")), tf, e)


def get_snapshot():
    with LOCK:
        mode = STATE["price_mode"]
        tf_now = STATE["tf"]
        sel_pair = STATE["selected_pair"]
        lev_now = STATE.get("leverage", 2)
        out_items = []
        price_lookup = {}
        sel_it = None
        sel_row = None

        for it in STATE["items"]:
            sym = it["id"]
            p_info = _crypto_active_price(sym, it["base_price"])
            price_lookup[sym] = p_info["price"]
            last_b = STATE["last_prices"].get(sym)
            mark_b = STATE["mark_prices"].get(sym)
            idx_b = STATE["index_prices"].get(sym)
            o24 = it.get("open24h") or 0.0
            chg = ((p_info["price"] - o24) / o24 * 100.0) if (o24 and p_info["price"]) else it.get("change_pct", 0.0)
            row = {
                "id": sym,
                "pair": it["pair"],
                "provider": it["provider"],
                "price": p_info["price"],
                "price_fresh": p_info["fresh"],
                "price_label": p_info["label"],
                "age_ms": p_info["age_ms"],
                "last_price": last_b["price"] if last_b else p_info["price"],
                "mark_price": mark_b["price"] if mark_b else p_info["price"],
                "index_price": idx_b["price"] if idx_b else p_info["price"],
                "change_pct": round(chg, 2),
            }
            out_items.append(row)
            if it["pair"] == sel_pair:
                sel_it, sel_row = it, row
        if sel_it is None and STATE["items"]:
            sel_it, sel_row = STATE["items"][0], out_items[0]

        selected = None
        if sel_it is not None:
            candles_out = []
            if sel_it.get("tf") == tf_now:
                candles_out = [dict(c) for c in (sel_it.get("candles") or [])]
            selected = dict(sel_row)
            selected["candles"] = candles_out
            selected["chart_annotations"] = dict(sel_it.get("chart_annotations") or {})
            chart_trade_id = STATE.get("chart_trade_id")
            selected_chart_trade = None
            if chart_trade_id:
                selected_chart_trade = next((h for h in STATE["history"]
                    if h.get("id") == chart_trade_id and h.get("pair") == selected.get("pair")
                    and h.get("tf") == tf_now and h.get("strategy_engine") in ACTIVE_STRATEGY_IDS
                    and h.get("chart_annotations")), None)
            if selected_chart_trade is None:
                selected_chart_trade = next((h for h in sorted(STATE["history"],
                    key=lambda x: int(x.get("created_ts_ms", 0) or 0), reverse=True)
                    if h.get("pair") == selected.get("pair") and h.get("tf") == tf_now
                    and h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("chart_annotations")), None)
            selected["chart_signal"] = dict(selected_chart_trade) if selected_chart_trade else None
            selected["chart_trade_selected"] = bool(chart_trade_id and selected_chart_trade and selected_chart_trade.get("id") == chart_trade_id)

        learn = STATE.get("learning") or {}
        today_start = datetime.now().replace(hour=0, minute=0, second=0, microsecond=0).timestamp() * 1000
        today_cnt = sum(1 for h in STATE["history"] if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and int(h.get("created_ts_ms", 0)) >= today_start)

        active_sigs = []
        # Only accepted normal PAPER trades from the two active engines are shown in the signal feed.
        card_rows = [h for h in STATE["history"]
                     if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") == "BEKLIYOR"]
        card_rows.sort(key=lambda h: int(h.get("created_ts_ms", 0) or 0), reverse=True)
        for h in card_rows[:SIGNAL_CARD_LIMIT]:
            sym_h = pair_to_swap(h.get("symbol", ""))
            # All cards use fresh LAST quotes.
            cur_p = _trade_price(sym_h, None)
            entry_p = float(h.get("entry") or 0.0)
            risk = _risk_abs(h)
            sgn = 1.0 if h.get("side") == "LONG" else -1.0
            fav = (cur_p - entry_p) * sgn if cur_p is not None else None
            item = dict(h)
            item["current_price"] = cur_p
            last_quote = STATE["last_prices"].get(sym_h)
            quote_age_ms = (max(0, now_ms() - int(last_quote.get("ts_ms", 0))) if last_quote else None)
            item["signal_price_source"] = "LAST (OKX SWAP)"
            item["last_price_age_ms"] = quote_age_ms
            item["last_price_fresh"] = bool(quote_age_ms is not None and quote_age_ms <= PRICE_FRESHNESS_SEC * 1000.0)
            item["dist_pct"] = round(fav / max(entry_p, 1e-9) * 100.0, 2) if fav is not None else None
            item["r_now"] = round(fav / risk, 2) if fav is not None and risk > 0 else None
            item["late"] = bool(cur_p is not None and int(h.get("stage", 0)) == 0 and fav >= 0.5 * risk)
            now_r = trade_pnl_r(h, "MANUAL", cur_p) if cur_p is not None else None
            item["close_now_r"] = now_r
            item["close_now_pct"] = round(now_r * float(h.get("risk_pct") or 0.0), 2) if now_r is not None else None
            item["close_now_usd"] = round(now_r * float(h.get("risk_usd") or ACCOUNT_RISK_USD), 2) if now_r is not None else None
            active_sigs.append(item)

        active_sigs.sort(key=lambda x: int(x.get("created_ts_ms", 0) or 0), reverse=True)
        wl_trades = [t for t in STATE["history"] if t.get("strategy_engine") in ACTIVE_STRATEGY_IDS and t.get("status") in ("WIN", "LOSS")]
        live_perf = _calc_metrics_from_trades([{"net_r": float(t.get("pnl_r", 0.0))} for t in wl_trades])
        closed_trades = _build_closed_trades_locked(lev_now)

        raw_sum_1x = sum(_closed_trade_1x_pct_from_history(h)[0] for h in wl_trades)
        offset_1x = float(STATE.get("net_1x_offset", 0.0) or 0.0)
        net_1x_pct = round(raw_sum_1x - offset_1x, 2)
        today_1x_pct = round(
            sum(
                _closed_trade_1x_pct_from_history(h)[0]
                for h in wl_trades
                if int(h.get("closed_ts_ms") or h.get("created_ts_ms") or 0) >= today_start
            ),
            2,
        )

        class_stats = _class_stats(wl_trades)
        pend_now = [t for t in STATE["history"]
                    if t.get("strategy_engine") in ACTIVE_STRATEGY_IDS and t.get("status") == "BEKLIYOR"]
        day_pnl_usd = round(sum(
            float(t.get("pnl_r") or 0.0) for t in wl_trades
            if int(t.get("closed_ts_ms") or t.get("created_ts_ms") or 0) >= today_start
        ) * ACCOUNT_RISK_USD, 2)
        risk_guard = {
            "open_risk_positions": sum(1 for t in pend_now if int(t.get("stage", 0) or 0) == 0),
            "max_open": MAX_OPEN_POSITIONS,
            "day_pnl_usd": day_pnl_usd,
            "max_daily_loss_usd": MAX_DAILY_LOSS_USD,
            "one_per_base": ONE_POSITION_PER_BASE,
            "equity_session": equity_session_state(),
        }

        current_history = [t for t in STATE["history"] if t.get("strategy_engine") in ACTIVE_STRATEGY_IDS]
        trade_stats = {
            "opened": len(current_history),
            "win": sum(1 for t in current_history if t.get("status") == "WIN"),
            "loss": sum(1 for t in current_history if t.get("status") == "LOSS"),
            "pending": sum(1 for t in current_history if t.get("status") == "BEKLIYOR"),
            "expired": sum(1 for t in current_history if t.get("exit_reason") == "TIMEOUT"),
        }

        return {
            "tf": tf_now,
            "price_mode": mode,
            "selected_pair": sel_row["pair"] if sel_row else sel_pair,
            "bell_enabled": STATE["bell_enabled"],
            "radio_enabled": STATE["radio_enabled"],
            "radio_vol": STATE["radio_vol"],
            "radio_idx": STATE["radio_idx"],
            "leverage": lev_now,
            "scanning": STATE["scanning"],
            "last_scan": STATE["last_scan"],
            "scan_ok": STATE["scan_ok"],
            "scan_total": STATE["scan_total"],
            "scan_errors": STATE.get("scan_errors", 0),
            "ws_connected": STATE["ws_connected"],
            "ws_status": STATE["ws_status"],
            "ws_reconnects": STATE["ws_reconnects"],
            "items": out_items,
            "selected_item": selected,
            "signals": active_sigs,
            "closed_trades": closed_trades,
            "net_1x_pct": net_1x_pct,
            "today_1x_pct": today_1x_pct,
            "live_perf": live_perf,
            "trade_stats": trade_stats,
            "class_stats": class_stats,
            "risk_guard": risk_guard,
            "today_signals": today_cnt,
            "max_day": MAX_SIGNALS_PER_DAY,
            "signal_quota": "YOK",
            "min_groups": 1,
            "min_groups_policy": "Supply & Demand ve Liquidity IFVG ayrı motorlar olarak yalnızca 1H/4H/1D sinyal üretir; 30m yalnızca yardımcı teyit/işlem takibidir.",
            "abcd_legend": GROUP_LABELS,
            "learning": learn,
            "strategy_research": compute_supply_demand_research(STATE["history"]),
            "backtest": STATE.get("backtest"),
            "backtest_multi": STATE.get("backtest_multi"),
            "block_analysis": None,
            "confluence_stats": _confluence_stats(STATE["history"]),
            "context_stats": _context_stats(STATE["history"]),
            "whatif_stats": _whatif_stats(STATE["history"]),
            "event_stats": _event_stats(STATE["history"]),
            "post_stop_stats": _post_stop_stats(STATE["history"]),
            "result_summary": _result_summary(STATE["history"]),
            "post_exit_stats": _post_exit_stats(STATE["history"]),
            "market_universe": dict(LAST_DISCOVERY_STATS),
            "data_health": {
                "ws_connected": bool(STATE.get("ws_connected")),
                "ws_status": STATE.get("ws_status"),
                "ws_reconnects": int(STATE.get("ws_reconnects", 0)),
                "tracked_pairs": len(STATE.get("crypto_pairs") or []),
                "stale_last_prices": sum(
                    1 for sym in (STATE.get("crypto_pairs") or [])
                    if not (STATE.get("last_prices", {}).get(sym)
                            and now_ms() - int(STATE["last_prices"][sym].get("ts_ms", 0)) <= PRICE_FRESHNESS_SEC * 1000)
                ),
            },
            "strategy_mode": STRATEGY_MODE,
            "strategy_version": "SUPPLY-DEMAND-PLUS-LIQUIDITY-IFVG-1H-4H-1D-30M-AUX-v3.0",
            "strategy_build": PRO_BOT_BUILD,
        }


HTML_PAGE = r"""<!DOCTYPE html>
<html lang="tr">
<head>
<meta charset="UTF-8" />
<meta name="viewport" content="width=device-width, initial-scale=1.0" />
<title>PRO BOT Supply & Demand + Liquidity IFVG 1H·4H·1D · PAPER</title>
<script src="https://unpkg.com/lightweight-charts@4.1.3/dist/lightweight-charts.standalone.production.js"></script>
<style>
  :root {
    --bg: #000000;
    --surface: #0a0a0a;
    --surface-2: #121212;
    --line: #262626;
    --text: #ffffff;
    --muted: #a3a3a3;
  }
  * { box-sizing: border-box; margin: 0; padding: 0; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif; }
  body { background: var(--bg); color: var(--text); min-height: 100vh; padding: 12px; }
  .topbar {
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 10px;
    background: var(--surface); border: 1px solid var(--line); border-radius: 8px; padding: 10px 14px; margin-bottom: 12px;
  }
  .brand { font-weight: 700; font-size: 14px; letter-spacing: 0.4px; display: flex; align-items: center; gap: 8px; }
  .sq { width: 8px; height: 8px; background: #ffffff; display: inline-block; }
  .controls { display: flex; flex-wrap: wrap; align-items: center; gap: 6px; }
  .btn, select {
    background: var(--surface-2); color: var(--text); border: 1px solid var(--line);
    border-radius: 6px; padding: 6px 10px; font-size: 12px; font-weight: 600; cursor: pointer;
  }
  .btn:hover { border-color: #ffffff; }
  .btn.active { background: #ffffff; color: #000000; border-color: #ffffff; }
  .vol-wrap { display: inline-flex; align-items: center; gap: 4px; font-size: 11px; color: var(--muted); }
  input[type="range"] { width: 68px; accent-color: #ffffff; cursor: pointer; }
  .meta { font-size: 12px; color: var(--muted); margin-left: 4px; }
  .grid { display: grid; grid-template-columns: 275px 1fr 375px; gap: 12px; align-items: start; }
  @media (max-width: 1220px) { .grid { grid-template-columns: 1fr; } }
  .card { background: var(--surface); border: 1px solid var(--line); border-radius: 8px; padding: 12px; }
  .card-title {
    font-size: 11px; font-weight: 700; color: var(--muted); text-transform: uppercase;
    letter-spacing: 0.7px; margin-bottom: 10px; display: flex; justify-content: space-between; align-items: center; gap: 8px;
  }
  .search-inp {
    width: 100%; background: var(--surface-2); color: var(--text); border: 1px solid var(--line);
    border-radius: 6px; padding: 6px 8px; font-size: 12px; margin-bottom: 8px;
  }
  .list { max-height: 74vh; overflow-y: auto; display: flex; flex-direction: column; gap: 4px; }
  .row-item {
    display: flex; justify-content: space-between; align-items: center;
    padding: 8px 10px; border-radius: 6px; background: var(--surface-2);
    border: 1px solid transparent; cursor: pointer;
  }
  .row-item:hover { border-color: #525252; }
  .row-item.active { border-color: #ffffff; background: #1a1a1a; }
  .pair { font-size: 13px; font-weight: 700; }
  .sub { font-size: 11px; color: var(--muted); }
  .right { text-align: right; }
  .px { font-size: 13px; font-weight: 700; }
  .badge {
    display: inline-block; font-size: 10px; font-weight: 700; padding: 2px 6px;
    border-radius: 4px; border: 1px solid #404040; color: #e5e5e5; margin-top: 2px;
  }
  .chart-head { display: flex; justify-content: space-between; align-items: baseline; flex-wrap: wrap; gap: 8px; margin-bottom: 10px; }
  .big-px { font-size: 25px; font-weight: 800; letter-spacing: -0.3px; }
  #chartBox { width: 100%; height: 420px; border: 1px solid var(--line); border-radius: 6px; background: #000000; position:relative; overflow:hidden; }
  #chartOverlay { position:absolute; inset:0; width:100%; height:100%; z-index:5; pointer-events:none; }
  .chart-explain { margin-top:8px; padding:9px 10px; border:1px solid var(--line); border-radius:6px; background:var(--surface-2); color:var(--muted); font-size:11px; line-height:1.65; white-space:normal; }
  .chart-explain b { color:var(--text); }
  .sd-pill { display:inline-block; margin:2px 4px 2px 0; padding:2px 6px; border:1px solid #4b5563; border-radius:4px; color:var(--text); font-size:10px; }
  .price-types { display: grid; grid-template-columns: repeat(3, 1fr); gap: 8px; margin-top: 10px; }
  .pt-box { background: var(--surface-2); border: 1px solid var(--line); border-radius: 6px; padding: 8px; }
  .pt-box span { display: block; font-size: 10px; color: var(--muted); }
  .pt-box strong { font-size: 13px; color: #ffffff; }
  .sig-list { display: flex; flex-direction: column; gap: 8px; max-height: 76vh; overflow-y: auto; }
  .sig-card {
    background: var(--surface-2); border: 1px solid var(--line); border-radius: 6px; padding: 10px;
    cursor: pointer; transition: border-color 0.15s ease;
  }
  .sig-card:hover { border-color: #737373; }
  .sig-card.focused { border-color: #ffffff; background: #181818; }
  .sig-card.late { border-style: dashed; }
  .close-box { margin: 6px 0; font-size: 11px; color: #ffffff; line-height: 1.4; }
  .close-btn { width: 100%; margin-top: 5px; font-weight: 800; border-color: #ffffff; }
  .close-btn:disabled { opacity: 0.4; cursor: default; }
  .sig-card.flash { animation: flashAnim 1.1s ease-out 3; }
  @keyframes flashAnim {
    0% { box-shadow: 0 0 0 0 rgba(255,255,255,0.9); background: #2a2a2a; }
    100% { box-shadow: 0 0 0 12px rgba(255,255,255,0); background: #181818; }
  }
  .sig-top { display: flex; justify-content: space-between; align-items: center; margin-bottom: 5px; }
  .side-pill { font-size: 11px; font-weight: 800; padding: 2px 7px; border-radius: 4px; border: 1px solid #ffffff; }
  .side-pill.long { background: #ffffff; color: #000000; }
  .side-pill.short { background: #000000; color: #ffffff; }
  .live-row { display: flex; justify-content: space-between; align-items: baseline; margin: 4px 0 2px 0; }
  .live-px { font-size: 18px; font-weight: 800; letter-spacing: -0.2px; }
  .live-r { font-size: 12px; font-weight: 700; color: #e5e5e5; }
  .track { position: relative; height: 4px; background: #262626; border-radius: 2px; margin: 12px 6px 10px 6px; }
  .track i.tk { position: absolute; top: -4px; width: 2px; height: 12px; background: #737373; transform: translateX(-1px); }
  .track b.tk-now {
    position: absolute; top: -4px; width: 12px; height: 12px; border-radius: 50%; background: #ffffff;
    border: 2px solid #000000; transform: translateX(-50%); transition: left 0.6s ease;
  }
  .lv-grid { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 5px; margin: 6px 0; }
  .lv-cell { background: #050505; border: 1px solid var(--line); border-radius: 5px; padding: 5px; }
  .lv-cell span { display: block; font-size: 9px; color: var(--muted); }
  .lv-cell strong { font-size: 11px; color: #ffffff; white-space: nowrap; }
  .chips { display: flex; flex-wrap: wrap; gap: 4px; margin-top: 5px; }
  .chip { font-size: 10px; padding: 2px 6px; border-radius: 4px; background: #1f1f1f; color: #e5e5e5; border: 1px solid #333333; }
  .ai-note { font-size: 11px; color: #d4d4d4; margin-top: 6px; line-height: 1.4; }
  .inv-note { font-size: 10px; color: var(--muted); margin-top: 4px; line-height: 1.35; }
  .time-note { font-size: 11px; color: #ffffff; margin: 2px 0 4px 0; font-weight: 600; }
  .muted { color: var(--muted); font-size: 12px; }

  .p3-grid { display: grid; grid-template-columns: repeat(6, minmax(0, 1fr)); gap: 8px; margin-bottom: 10px; }
  @media (max-width: 980px) { .p3-grid { grid-template-columns: repeat(2, 1fr); } }
  .kpi { background: var(--surface-2); border: 1px solid var(--line); border-radius: 6px; padding: 8px; position: relative; }
  .kpi span { display: block; font-size: 10px; color: var(--muted); }
  .kpi strong { font-size: 14px; }
  .kpi-head { display: flex; justify-content: space-between; align-items: center; gap: 4px; }
  .trash-btn {
    background: transparent; color: var(--muted); border: 1px solid transparent;
    border-radius: 4px; padding: 1px 4px; font-size: 11px; line-height: 1; cursor: pointer;
  }
  .trash-btn:hover { color: #ffffff; border-color: #525252; background: #1f1f1f; }
  .p3-cols { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 10px; }
  @media (max-width: 1100px) { .p3-cols { grid-template-columns: 1fr; } }
  .sub-box { background: var(--surface-2); border: 1px solid var(--line); border-radius: 6px; padding: 9px; font-size: 11px; line-height: 1.45; }

  .lev-controls { display: inline-flex; align-items: center; gap: 6px; flex-wrap: wrap; }
  .lev-inp {
    width: 68px; background: var(--surface-2); color: var(--text); border: 1px solid var(--line);
    border-radius: 6px; padding: 5px 8px; font-size: 12px; font-weight: 700; text-align: center;
  }
  .closed-list { display: flex; flex-direction: column; gap: 6px; max-height: 360px; overflow-y: auto; }
  .closed-row {
    display: grid; grid-template-columns: 1.3fr 0.85fr 1fr 1fr 1.35fr; gap: 8px; align-items: center;
    background: var(--surface-2); border: 1px solid var(--line); border-radius: 6px; padding: 9px 10px; cursor: pointer;
  }
  .closed-row:hover { border-color: #737373; }
  @media (max-width: 980px) {
    .closed-row { grid-template-columns: 1fr 1fr; }
  }
  .st-tag {
    display: inline-block; font-size: 10px; font-weight: 800; padding: 2px 7px;
    border-radius: 4px; border: 1px solid #ffffff;
  }
  .st-tag.win { background: #ffffff; color: #000000; }
  .st-tag.loss { background: #000000; color: #e5e5e5; border-color: #525252; }
  .c-lbl { display: block; font-size: 10px; color: var(--muted); }
  .c-val { font-size: 12px; font-weight: 700; }
</style>
</head>
<body>
  <audio id="radioAudio" preload="none" crossorigin="anonymous"></audio>

  <div class="topbar">
    <div class="brand">
      <span class="sq"></span>
      <span>OKX SWAP · SUPPLY & DEMAND + LIQUIDITY IFVG PAPER</span>
    </div>
    <div class="controls">
      <select id="priceModeSel" title="Fiyat Türü">
        <option value="LAST">LAST PRICE</option>
        <option value="MARK">MARK PRICE</option>
        <option value="INDEX">INDEX PRICE</option>
      </select>
      <button class="btn tf" data-tf="1H" title="Grafik zaman dilimi">1H</button>
      <button class="btn tf active" data-tf="4H" title="Grafik zaman dilimi">4H</button>
      <button class="btn tf" data-tf="1D" title="Grafik zaman dilimi">1D</button>
      <button class="btn" id="scanBtn">Şimdi Tara</button>
      <button class="btn active" id="bellBtn">Çan: AÇIK</button>
      <button class="btn" id="bellTestBtn">Çan Test</button>
      <button class="btn" id="ntfyTestBtn" title="Telefona ntfy test bildirimi gönder">NTFY Test</button>
      <button class="btn" id="closeAllBtn" title="Tüm açık sanal pozisyonları güncel fiyattan kapat (borsaya emir gitmez)" style="color:#ff6b6b">Tümünü Kapat</button>
      <button class="btn" id="radioBtn">Radyo: KAPALI</button>
      <button class="btn" id="radioNextBtn" title="Sonraki Radyo / MP3">Değiştir</button>
      <span class="vol-wrap">
        <span>Ses</span>
        <input type="range" id="radioVol" min="0" max="100" value="30" />
      </span>
      <span class="meta" id="metaTxt">Yükleniyor...</span>
      <span class="meta" id="dataHealth">Veri sağlığı yükleniyor...</span>
    </div>
  </div>

  <div class="grid">
    <div class="card">
      <div class="card-title"><span>OKX SWAP Canlı Kontratlar</span><span id="cntTxt">0</span></div>
      <input type="text" id="searchInp" class="search-inp" placeholder="Parite ara (örn. BTC, SOL, TON)..." />
      <div class="list" id="pairList"></div>
    </div>

    <div class="card">
      <div class="chart-head">
        <div>
          <span class="muted" id="chartTitle">BTC/USDT · 4H</span>
          <div class="big-px" id="chartPrice">-</div>
        </div>
        <div class="muted" id="chartMeta">-</div>
      </div>
      <div id="chartBox"></div>
      <div id="chartExplain" class="chart-explain">Grafik analiz açıklamaları yükleniyor…</div>

      <div class="price-types">
        <div class="pt-box"><span>LAST PRICE</span><strong id="lastVal">-</strong></div>
        <div class="pt-box"><span>MARK PRICE</span><strong id="markVal">-</strong></div>
        <div class="pt-box"><span>INDEX PRICE</span><strong id="indexVal">-</strong></div>
      </div>
    </div>

    <div class="card">
      <div class="card-title"><span>Supply & Demand + Sweep/IFVG · PAPER Sinyalleri</span><span id="sigCnt">0</span></div>
      <div class="muted" id="sigSummary" style="margin-bottom:8px;">Sanal takip: 0 açılan · 0 WIN · 0 LOSS · Yeni Supply & Demand araştırma oturumu</div>
      <div id="sigList" class="sig-list"></div>
    </div>
  </div>

  <div class="card" style="margin-top:12px;">
    <div class="card-title">
      <span>Strateji Motorları · Ayrı PAPER Performansı</span>
      <span style="display:flex;flex-wrap:wrap;gap:6px;align-items:center;">
        <span class="muted">Forward PAPER · iki bağımsız motor · her biri ayrı ölçülür</span>
      </span>
    </div>

    <div class="p3-grid">
      <div class="kpi"><span>TOPLAM AÇILAN SİNYAL</span><strong id="kOpen">0</strong></div>
      <div class="kpi"><span>KÂRLA KAPANAN (WIN)</span><strong id="kTpCnt">0</strong></div>
      <div class="kpi"><span>STOP OLAN (LOSS)</span><strong id="kSlCnt">0</strong></div>
      <div class="kpi"><span>BEKLEYEN</span><strong id="kPend">0</strong></div>
      <div class="kpi"><span>SÜRE DOLUP KAPANAN</span><strong id="kExpd">0</strong></div>
      <div class="kpi">
        <div class="kpi-head">
          <span>NET TOPLAM (1X)</span>
          <button type="button" class="trash-btn" id="resetNetBtn" title="Net Toplam (1X) değerini sıfırla (yeni kapanan işlemler eklenir)">🗑</button>
        </div>
        <strong id="kNet1x">0.00%</strong>
      </div>
    </div>

    <div class="p3-grid">
      <div class="kpi"><span>WIN RATE · İKİ MOTOR TOPLAMI</span><strong id="kWr">0.0%</strong></div>
      <div class="kpi"><span>PF · İKİ MOTOR TOPLAMI</span><strong id="kPf">0.00</strong></div>
      <div class="kpi"><span>MAX DRAWDOWN</span><strong id="kDd">0.00R</strong></div>
      <div class="kpi"><span>EXPECTANCY</span><strong id="kExp">0.000R</strong></div>
      <div class="kpi"><span>ORT. KAZANÇ / ORT. KAYIP</span><strong id="kRr">0.00</strong></div>
    </div>

    <div class="p3-cols">
      <div class="sub-box">
        <div style="font-weight:700; margin-bottom:4px;">Öğrenen Model & Başarısızlık Analizi</div>
        <div id="learnTxt" class="muted">Henüz kapanmış WIN/LOSS işlemi bekleniyor.</div>
      </div>
      <div class="sub-box">
        <div style="font-weight:700; margin-bottom:4px;">Motor / Zaman Dilimi Özeti</div>
        <div id="perfBreakTxt" class="muted">Veri biriktikçe listelenir.</div>
      </div>
      <div class="sub-box">
        <div style="font-weight:700; margin-bottom:4px;">Sinyal Gerekçesi / Yapı Analizi</div>
        <div id="btTxt" class="muted">Sinyal kartına tıklandığında seçili motorun kaydedilmiş Supply/Demand, FVG/IFVG, OB, BOS/MSS, sweep, likidite, giriş ve stop çizimleri gösterilir.</div>
      </div>
    </div>
  </div>

  <div class="card" style="margin-top:12px;">
    <div class="card-title"><span>Supply & Demand + Liquidity IFVG · Kurulum ve PAPER Analizi</span></div>
    <div class="p3-cols">
      <div class="sub-box">
        <div style="font-weight:700; margin-bottom:4px;">Sinyal Takibi</div>
        <div id="blockTxt" class="muted">S&D: hacimli BOS → retest veya taze FVG/OB dönüşü. IFVG: likidite süpürmesi → MSS → IFVG ilk retest. İki motorun sonuçları ayrıdır; gölge motor yoktur. Her motor kendi içinde aynı coinde tek açık sanal pozisyon tutar.</div>
      </div>
      <div class="sub-box">
        <div style="font-weight:700; margin-bottom:4px;">Araştırma Durumu</div>
        <div id="abTxt" class="muted">Yeni Supply & Demand profili ayrı PAPER geçmişi toplar. Kazançlı olduğu henüz doğrulanmamıştır.</div>
      </div>
    </div>
  </div>

  <div class="card" style="margin-top:12px;">
    <div class="card-title">
      <span>Kapanan Pozisyonlar (WIN / STOP LOSS)</span>
      <div class="lev-controls">
        <button type="button" class="btn" id="clearClosedBtn" title="Kapanan tüm pozisyonları temizle ve sıfırdan başla">Hepsini Temizle</button>
        <span class="muted">Kaldıraç:</span>
        <button class="btn lev-q active" data-lev="2">2x</button>
        <button class="btn lev-q" data-lev="5">5x</button>
        <button class="btn lev-q" data-lev="10">10x</button>
        <button class="btn lev-q" data-lev="20">20x</button>
        <input type="number" id="levInp" class="lev-inp" min="1" max="125" value="2" title="Özel kaldıraç (1-125x)" />
        <span class="muted" id="closedCnt">0 kayıt</span>
      </div>
    </div>
    <div id="closedList" class="closed-list">
      <div class="muted">Henüz kapanmış WIN veya LOSS pozisyon bulunmuyor.</div>
    </div>
  </div>

<script>
let currentTf = "4H";
let priceMode = "LAST";
let selectedPair = "BTC/USDT";
let leverageVal = 2;
let allItems = [];
let searchFilter = "";
let knownSignalIds = null;
let uiSyncedOnce = false;
let polling = false;
let failCount = 0;

let bellEnabled = true;
let radioEnabled = false;
let radioVol = 30;
let radioIdx = 0;

let audioCtx = null;
let synthGain = null;
let synthTimer = null;

const RADIO_STREAMS = [
  { name: "SomaFM Groove Salad", url: "https://ice1.somafm.com/groovesalad-128-mp3" },
  { name: "SomaFM Beat Blender", url: "https://ice1.somafm.com/beatblender-128-mp3" },
  { name: "SomaFM Def Con Radio", url: "https://ice1.somafm.com/defcon-128-mp3" },
  { name: "SomaFM PopTron", url: "https://ice1.somafm.com/poptron-128-mp3" },
  { name: "SomaFM Dub Step Beyond", url: "https://ice1.somafm.com/dubstep-128-mp3" },
];

const radioEl = document.getElementById("radioAudio");

function setText(el, txt) { if (el && el.textContent !== txt) el.textContent = txt; }
function esc(s) {
  return String(s).replace(/[&<>"']/g, ch => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[ch]));
}

function savePrefsToServer() {
  const q = new URLSearchParams({
    bell: bellEnabled ? "1" : "0",
    radio: radioEnabled ? "1" : "0",
    vol: String(radioVol),
    ridx: String(radioIdx),
    lev: String(leverageVal),
  });
  return fetch(`/api/prefs?${q.toString()}`, { method: "POST" }).catch(() => {});
}

function syncLeverageButtons() {
  document.querySelectorAll(".btn.lev-q").forEach(b => {
    b.classList.toggle("active", Number(b.dataset.lev) === Number(leverageVal));
  });
  const inp = document.getElementById("levInp");
  if (inp && document.activeElement !== inp) inp.value = String(leverageVal);
}

function setLeverage(v) {
  const n = Math.max(1, Math.min(125, parseInt(v, 10) || 2));
  leverageVal = n;
  syncLeverageButtons();
  // Once sunucuya kaydet, sonra yenile: eski deger geri gelip secimi bozmasin.
  Promise.resolve(savePrefsToServer()).then(() => poll());
}

document.querySelectorAll(".btn.lev-q").forEach(b => {
  b.addEventListener("click", () => setLeverage(b.dataset.lev));
});

document.getElementById("levInp").addEventListener("change", (e) => setLeverage(e.target.value));

function ensureAudio() {
  if (!audioCtx) {
    const Ctx = window.AudioContext || window.webkitAudioContext;
    if (!Ctx) return null;
    audioCtx = new Ctx();
  }
  if (audioCtx.state === "suspended") {
    audioCtx.resume().catch(() => {});
  }
  return audioCtx;
}

function playLoudBell() {
  if (!bellEnabled) return;
  const ctx = ensureAudio();
  if (!ctx) return;
  const now = ctx.currentTime;
  const strikes = [0];
  strikes.forEach((offset) => {
    const freqs = [783.99, 1174.66];
    const master = ctx.createGain();
    master.gain.setValueAtTime(0.0005, now + offset);
    master.gain.linearRampToValueAtTime(0.11, now + offset + 0.035);
    master.gain.exponentialRampToValueAtTime(0.0005, now + offset + 0.45);
    master.connect(ctx.destination);

    freqs.forEach((f, idx) => {
      const osc = ctx.createOscillator();
      const g = ctx.createGain();
      osc.type = "sine";
      osc.frequency.setValueAtTime(f, now + offset);
      g.gain.setValueAtTime(idx === 0 ? 0.45 : 0.22, now + offset);
      g.connect(g.context.destination);
      osc.connect(g);
      osc.connect(master);
      osc.start(now + offset);
      osc.stop(now + offset + 0.48);
    });
  });
}

function startFallbackSynth() {
  const ctx = ensureAudio();
  if (!ctx) return;
  if (!synthGain) {
    synthGain = ctx.createGain();
    synthGain.connect(ctx.destination);
  }
  synthGain.gain.setTargetAtTime((radioVol / 100) * 0.18, ctx.currentTime, 0.1);
  const notes = [196.0, 246.94, 293.66, 329.63, 392.0, 293.66, 329.63, 440.0];
  let step = 0;

  function tick() {
    if (!radioEnabled || !audioCtx || !synthGain || !radioEl.paused) return;
    const t0 = audioCtx.currentTime;
    const freq = notes[step % notes.length] * (step % 8 === 7 ? 1.5 : 1.0);
    const osc = ctx.createOscillator();
    const env = ctx.createGain();
    osc.type = "triangle";
    osc.frequency.setValueAtTime(freq, t0);
    env.gain.setValueAtTime(0.0001, t0);
    env.gain.linearRampToValueAtTime(0.25, t0 + 0.015);
    env.gain.exponentialRampToValueAtTime(0.0008, t0 + 0.22);
    osc.connect(env);
    env.connect(synthGain);
    osc.start(t0);
    osc.stop(t0 + 0.23);
    step += 1;
    if (radioEnabled) synthTimer = setTimeout(tick, 220);
  }
  stopFallbackSynth();
  tick();
}

function stopFallbackSynth() {
  if (synthTimer) {
    clearTimeout(synthTimer);
    synthTimer = null;
  }
  if (synthGain && audioCtx) {
    synthGain.gain.setTargetAtTime(0.0001, audioCtx.currentTime, 0.06);
  }
}

function tuneRadio(index, autoPlay = true) {
  radioIdx = ((index % RADIO_STREAMS.length) + RADIO_STREAMS.length) % RADIO_STREAMS.length;
  const st = RADIO_STREAMS[radioIdx];
  radioEl.volume = Math.max(0, Math.min(1, radioVol / 100));
  radioEl.src = st.url;
  document.getElementById("radioBtn").textContent = radioEnabled ? `Radyo: ${st.name.split(" ")[0]}` : "Radyo: KAPALI";
  if (autoPlay && radioEnabled) {
    radioEl.play().then(() => {
      stopFallbackSynth();
    }).catch(() => {
      startFallbackSynth();
    });
  }
  savePrefsToServer();
}

radioEl.addEventListener("error", () => {
  if (!radioEnabled) return;
  const next = (radioIdx + 1) % RADIO_STREAMS.length;
  if (next !== radioIdx) {
    tuneRadio(next, true);
  } else {
    startFallbackSynth();
  }
});

document.getElementById("bellBtn").addEventListener("click", () => {
  ensureAudio();
  bellEnabled = !bellEnabled;
  const b = document.getElementById("bellBtn");
  b.textContent = bellEnabled ? "Çan: AÇIK" : "Çan: KAPALI";
  b.classList.toggle("active", bellEnabled);
  savePrefsToServer();
});

document.getElementById("bellTestBtn").addEventListener("click", () => {
  ensureAudio();
  const prev = bellEnabled;
  bellEnabled = true;
  playLoudBell();
  bellEnabled = prev;
});

document.getElementById("radioBtn").addEventListener("click", () => {
  ensureAudio();
  radioEnabled = !radioEnabled;
  const b = document.getElementById("radioBtn");
  b.classList.toggle("active", radioEnabled);
  if (radioEnabled) {
    tuneRadio(radioIdx, true);
  } else {
    b.textContent = "Radyo: KAPALI";
    radioEl.pause();
    stopFallbackSynth();
    savePrefsToServer();
  }
});

document.getElementById("radioNextBtn").addEventListener("click", () => {
  ensureAudio();
  if (!radioEnabled) radioEnabled = true;
  document.getElementById("radioBtn").classList.add("active");
  tuneRadio(radioIdx + 1, true);
});

document.getElementById("radioVol").addEventListener("input", (e) => {
  radioVol = Number(e.target.value);
  radioEl.volume = Math.max(0, Math.min(1, radioVol / 100));
  if (synthGain && audioCtx && radioEnabled) {
    synthGain.gain.setTargetAtTime((radioVol / 100) * 0.18, audioCtx.currentTime, 0.08);
  }
  savePrefsToServer();
});

let chart = null;
let candleSeries = null;
let lEntry = null, lTarget = null, lSl = null, lTp2 = null, lTp3 = null;
let activeChartSignalId = "";
let chartKey = "", chartSetAt = 0, chartLastTs = 0, chartLen = 0;

function fmt(v) {
  if (v === null || v === undefined || isNaN(v)) return "VERİ YOK";
  const n = Number(v);
  if (n >= 1000) return n.toLocaleString("en-US", { minimumFractionDigits: 2, maximumFractionDigits: 2 });
  if (n >= 1) return n.toFixed(4);
  if (n >= 0.01) return n.toFixed(6);
  const d = Math.min(10, Math.max(6, 3 - Math.floor(Math.log10(Math.max(n, 1e-12)))));
  return n.toFixed(d);
}

let overlayCanvas = null;
let lastChartAnnotations = {};

function initChart() {
  const box = document.getElementById("chartBox");
  if (!window.LightweightCharts || !box) return;
  box.style.position = "relative";
  chart = LightweightCharts.createChart(box, {
    width: box.clientWidth, height: box.clientHeight,
    layout: { background: { color: "#000000" }, textColor: "#ffffff" },
    grid: { vertLines: { color: "rgba(255,255,255,0.06)" }, horzLines: { color: "rgba(255,255,255,0.06)" } },
    rightPriceScale: { borderColor: "#262626" },
    timeScale: { borderColor: "#262626", timeVisible: true, secondsVisible: false },
  });
  candleSeries = chart.addCandlestickSeries({
    upColor: "#e5e7eb", downColor: "#525252",
    borderUpColor: "#f8fafc", borderDownColor: "#737373",
    wickUpColor: "#f8fafc", wickDownColor: "#737373",
    priceFormat: { type: "price", precision: 8, minMove: 0.00000001 },
  });
  overlayCanvas = document.createElement("canvas");
  overlayCanvas.id = "chartOverlay";
  box.appendChild(overlayCanvas);
  const redraw = () => drawChartOverlays(lastChartAnnotations);
  chart.timeScale().subscribeVisibleLogicalRangeChange(redraw);
  window.addEventListener("resize", () => {
    if (chart && box) chart.applyOptions({ width: box.clientWidth, height: box.clientHeight });
    redraw();
  });
}

function clearLines() {
  if (!candleSeries) return;
  [lEntry, lTarget, lSl, lTp2, lTp3].forEach(l => { if (l) candleSeries.removePriceLine(l); });
  lEntry = lTarget = lSl = lTp2 = lTp3 = null;
  activeChartSignalId = "";
}

function drawChartOverlays(annotations) {
  if (!overlayCanvas || !chart || !candleSeries) return;
  const box = document.getElementById("chartBox");
  const w = box.clientWidth, h = box.clientHeight;
  const dpr = window.devicePixelRatio || 1;
  if (overlayCanvas.width !== Math.round(w*dpr) || overlayCanvas.height !== Math.round(h*dpr)) {
    overlayCanvas.width = Math.round(w*dpr); overlayCanvas.height = Math.round(h*dpr);
    overlayCanvas.style.width = `${w}px`; overlayCanvas.style.height = `${h}px`;
  }
  const ctx = overlayCanvas.getContext("2d");
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  ctx.clearRect(0, 0, w, h);
  const ts = chart.timeScale();
  const colors = {
    DEMAND: "rgba(34,197,94,0.16)", SUPPLY: "rgba(239,68,68,0.16)",
    FVG_BULL: "rgba(59,130,246,0.17)", FVG_BEAR: "rgba(168,85,247,0.16)",
    IFVG_BULL: "rgba(34,211,238,0.18)", IFVG_BEAR: "rgba(251,146,60,0.18)",
    OB_BULL: "rgba(16,185,129,0.19)", OB_BEAR: "rgba(244,114,182,0.17)"
  };
  const borders = {
    DEMAND: "rgba(74,222,128,0.80)", SUPPLY: "rgba(248,113,113,0.80)",
    FVG_BULL: "rgba(96,165,250,0.85)", FVG_BEAR: "rgba(192,132,252,0.85)",
    IFVG_BULL: "rgba(34,211,238,0.95)", IFVG_BEAR: "rgba(251,146,60,0.95)",
    OB_BULL: "rgba(52,211,153,0.90)", OB_BEAR: "rgba(244,114,182,0.85)"
  };
  const zones = (annotations && annotations.zones) || [];
  zones.forEach(z => {
    const y1 = candleSeries.priceToCoordinate(Number(z.hi));
    const y2 = candleSeries.priceToCoordinate(Number(z.lo));
    if (y1 == null || y2 == null) return;
    let x1 = z.start_ts ? ts.timeToCoordinate(Math.floor(Number(z.start_ts)/1000)) : 0;
    let x2 = z.end_ts ? ts.timeToCoordinate(Math.floor(Number(z.end_ts)/1000)) : w-55;
    if (x1 == null) x1 = 0;
    if (x2 == null) x2 = w-58;
    x1 = Math.max(0, Math.min(w, x1)); x2 = Math.max(x1+8, Math.min(w-48, x2));
    const top = Math.min(y1,y2), height = Math.max(2, Math.abs(y2-y1));
    ctx.fillStyle = colors[z.type] || "rgba(148,163,184,0.12)";
    ctx.strokeStyle = borders[z.type] || "rgba(148,163,184,0.75)";
    ctx.lineWidth = 1; ctx.fillRect(x1,top,x2-x1,height); ctx.strokeRect(x1,top,x2-x1,height);
    ctx.font = "bold 10px Arial"; ctx.fillStyle = borders[z.type] || "#e5e7eb";
    ctx.fillText(String(z.label || z.type), Math.max(4,x1+4), Math.max(12,top+12));
  });
  (annotations && annotations.levels || []).forEach(l => {
    const y = candleSeries.priceToCoordinate(Number(l.price));
    if (y == null || y < 0 || y > h) return;
    const c = l.type === "LIQUIDITY_TARGET" ? "rgba(250,204,21,0.90)" :
      l.type === "SWEPT_LIQUIDITY" ? "rgba(251,146,60,0.95)" :
      (l.type === "LIQUIDITY_HIGH" || l.type === "EQUAL_HIGH" ? "rgba(248,113,113,0.65)" : "rgba(96,165,250,0.65)");
    ctx.beginPath(); ctx.setLineDash([4,4]); ctx.strokeStyle = c; ctx.lineWidth = 1;
    ctx.moveTo(0,y); ctx.lineTo(w-52,y); ctx.stroke(); ctx.setLineDash([]);
    ctx.font = "9px Arial"; ctx.fillStyle = c; ctx.fillText(`${l.label || l.type} ${fmt(l.price)}`, 5, Math.max(10,y-3));
  });
  (annotations && annotations.markers || []).forEach(m => {
    const x = ts.timeToCoordinate(Math.floor(Number(m.ts)/1000));
    const y = candleSeries.priceToCoordinate(Number(m.price));
    if (x == null || y == null || x < 0 || x > w || y < 0 || y > h) return;
    const type = String(m.type || "");
    const color = type === "STOP" ? "#f87171" : type === "EXIT" ? "#fbbf24" : type.startsWith("TP") ? "#4ade80" :
      (type === "BOS" || type === "MSS") ? "#facc15" : type === "LIQUIDITY_SWEEP" ? "#fb923c" :
      (type === "IFVG_TAP" || type === "IFVG_INVERSION") ? "#22d3ee" : type === "ENTRY" ? "#ffffff" : "#60a5fa";
    ctx.beginPath(); ctx.fillStyle = color;
    if (type === "STOP") { ctx.rect(x-4,y-4,8,8); }
    else { ctx.moveTo(x,y-6); ctx.lineTo(x+5,y+4); ctx.lineTo(x-5,y+4); ctx.closePath(); }
    ctx.fill(); ctx.font = "bold 10px Arial"; ctx.fillStyle = color;
    ctx.fillText(String(m.label || type), Math.min(w-125, x+7), Math.max(12,y-7));
  });
}

function renderChart(item, tf, sigs) {
  if (!candleSeries) initChart();
  if (!candleSeries || !item || !item.candles || !item.candles.length) return;
  const cs = item.candles;
  const last = cs[cs.length - 1];
  const liveSig = (sigs || []).find(s => s.pair === item.pair && s.tf === tf) || null;
  const sig = item.chart_trade_selected ? (item.chart_signal || liveSig) : (liveSig || item.chart_signal || null);
  const sigKey = sig ? `${sig.id}:${sig.entry}:${sig.sl}:${sig.target_price || sig.tp2}` : "NONE";
  const key = `${item.pair}|${tf}|${item.price_label}`;
  const toBar = c => ({ time: Math.floor(c.ts / 1000), open: c.open, high: c.high, low: c.low, close: c.close });
  candleSeries.setData(cs.map(toBar));
  if (key !== chartKey && chart) chart.timeScale().fitContent();
  chartSetAt = Date.now(); chartKey = key; chartLastTs = last.ts; chartLen = cs.length;
  if (sigKey !== activeChartSignalId) {
    clearLines();
    if (sig) {
      activeChartSignalId = sigKey;
      lEntry = candleSeries.createPriceLine({ price: sig.entry, color: "#ffffff", lineWidth: 2, lineStyle: 2, title: "GİRİŞ" });
      lTarget = candleSeries.createPriceLine({ price: sig.tp1 || sig.target_price, color: "#4ade80", lineWidth: 1, lineStyle: 0, title: "TP1" });
      if (sig.tp2) lTp2 = candleSeries.createPriceLine({ price: sig.tp2, color: "#86efac", lineWidth: 1, lineStyle: 0, title: "TP2" });
      if (sig.tp3) lTp3 = candleSeries.createPriceLine({ price: sig.tp3, color: "#22c55e", lineWidth: 1, lineStyle: 0, title: "TP3" });
      lSl = candleSeries.createPriceLine({ price: sig.sl, color: "#f87171", lineWidth: 2, lineStyle: 2, title: "STOP LOSS" });
    }
  }
  lastChartAnnotations = (sig && sig.chart_annotations) || item.chart_annotations || {};
  drawChartOverlays(lastChartAnnotations);
  const info = document.getElementById("chartExplain");
  if (info) {
    const a = lastChartAnnotations || {};
    const pills = [a.supply_demand_status || "Supply/Demand: güncel bölge yok", a.entry_zone_status || "Giriş bölgesi bekleniyor", a.fvg_status || "FVG: YOK", a.ob_status || "ORDER BLOCK: YOK", a.ifvg_status || "IFVG: YOK", a.sweep_status || "Likidite süpürmesi: YOK"];
    const reason = sig ? (sig.entry_reason || sig.ai_reason || "") : (a.status || "Henüz teyitli yapı yok.");
    const stop = sig ? `<b>Stop:</b> ${esc(sig.stop_reason || sig.invalidation || "-")}` : "";
    const target = sig ? `<b>Hedef:</b> ${esc(sig.target_reason || sig.target_source || "-")}` : "";
    const exit = sig && sig.status !== "BEKLIYOR"
      ? `<br/><b>Gerçekleşen çıkış:</b> ${esc(sig.exit_reason || "-")} · ${fmt(sig.exit_price)} · ${esc(sig.closed_time || "-")}` : "";
    info.innerHTML = `${pills.map(x => `<span class="sd-pill">${esc(x)}</span>`).join("")}<br/><b>Analiz:</b> ${esc(reason)} ${stop ? `<br/>${stop}` : ""} ${target ? `<br/>${target}` : ""} ${exit}<br/><span>Grafik bölgeleri: yeşil=Demand, kırmızı=Supply, mavi/mor=FVG, turkuaz/turuncu=IFVG, yeşil/pembe=Order Block; işaretler BOS/MSS, sweep, retest, giriş, stop ve hedefleri gösterir.</span>`;
  }
}

let pairListKey = "";
function renderPairList() {
  const q = searchFilter.trim().toLowerCase();
  const filtered = q ? allItems.filter(it => it.pair.toLowerCase().includes(q)) : allItems;
  setText(document.getElementById("cntTxt"), `${filtered.length}/${allItems.length}`);
  const list = document.getElementById("pairList");
  const key = filtered.map(it => it.pair).join(",");
  if (key !== pairListKey) {
    pairListKey = key;
    const st = list.scrollTop;
    list.innerHTML = filtered.map(it => `
      <div class="row-item" data-pair="${esc(it.pair)}">
        <div><div class="pair">${esc(it.pair)}</div><div class="sub js-lbl"></div></div>
        <div class="right"><div class="px js-px"></div><span class="badge js-chg"></span></div>
      </div>`).join("");
    list.scrollTop = st;
  }
  const rows = list.children;
  filtered.forEach((it, i) => {
    const row = rows[i];
    if (!row) return;
    row.classList.toggle("active", it.pair === selectedPair);
    setText(row.querySelector(".js-lbl"), it.price_fresh ? it.price_label : `${it.price_label} · GECİKMELİ`);
    setText(row.querySelector(".js-px"), fmt(it.price));
    setText(row.querySelector(".js-chg"), `${it.change_pct >= 0 ? "+" : ""}${it.change_pct}%`);
  });
}

document.getElementById("pairList").addEventListener("click", (e) => {
  const row = e.target.closest(".row-item");
  if (row && row.dataset.pair) selectPair(row.dataset.pair);
});

function trackPos(s, v) {
  const target = Number(s.target_price || s.tp2 || s.tp1);
  let p = s.side === "LONG" ? (v - s.sl) / (target - s.sl) : (s.sl - v) / (s.sl - target);
  if (!isFinite(p)) p = 0;
  return Math.max(0, Math.min(1, p)) * 100;
}

function buildSigCard(s) {
  const rrl = s.rr_levels || {};
  const sigTime = s.date_time || s.time || "-";
  const abcdCode = s.strategy_id ? ` · ${esc(s.strategy_id)} ${esc(s.entry_variant || "")}` : "";
  const expText = `${s.strategy_label || s.strategy_engine || "STRATEJİ"} · deneysel PAPER kaydı; kârlılık henüz doğrulanmadı.`;
  const tickLevels = [s.entry, s.target_price || s.tp2 || s.tp1];
  const ticks = tickLevels.map(v => `<i class="tk" style="left:${trackPos(s, v)}%"></i>`).join("");
  return `
    <div class="sig-card" data-id="${esc(s.id)}" data-pair="${esc(s.pair)}" data-tf="${esc(s.tf)}">
      <div class="sig-top">
        <div><strong>${esc(s.pair)}</strong> <span class="muted">(${esc(s.tf)}${esc(abcdCode)} · PAPER)</span></div>
        <span class="side-pill ${s.side === 'LONG' ? 'long' : 'short'}">${s.side}</span>
      </div>
      <div class="time-note">Sinyal Geldi: ${esc(sigTime)} · En Uygun TF: ${esc(s.tf)}</div>
      <div class="live-row"><span class="live-px js-cur">-</span><span class="live-r js-r">-</span></div>
      <div class="track" title="SL → GİRİŞ → TP1">${ticks}<b class="tk-now js-now" style="left:0%"></b></div>
      <div class="muted js-stage" style="font-size:11px;"></div>
      <div class="muted" style="font-size:11px;">Hedef ${s.target_r ?? s.rr ?? "-"}R · Giriş-stop fiyat mesafesi %${s.risk_pct ?? "-"} · Katsayı x${s.risk_multiplier ?? 1}</div>
      <div class="muted" style="font-size:10px;">${esc(expText)}</div>
      <div class="muted js-quote-meta" style="font-size:10px;">Sinyal fiyatı LAST · veri yaşı ${s.last_price_age_ms == null ? "?" : Math.round(s.last_price_age_ms / 1000) + " sn"} · ${s.last_price_fresh ? "güncel" : "bayat/bekleniyor"}</div>
      <div class="muted" style="font-size:10px;">Giriş sebebi: ${esc(s.entry_variant || "-")} · Hedef: ${esc(s.target_source || "-")}</div>
      <div class="muted" style="font-size:10px;">FVG: ${esc(s.fvg_status || (s.fvg_align ? "VAR" : "YOK"))} · Order Block: ${esc(s.ob_status || (s.ob_align ? "VAR" : "YOK"))}</div>
      <div class="muted" style="font-size:10px;">IFVG: ${esc(s.ifvg_status || "BU GİRİŞ TİPİNDE KULLANILMIYOR")} · Likidite: ${esc(s.sweep_status || "-")}</div>
      <div class="muted" style="font-size:10px;">Supply/Demand: ${esc(s.supply_demand_zone ? `${fmt(s.supply_demand_zone.lo)} – ${fmt(s.supply_demand_zone.hi)}` : "kaydedilmedi")}</div>
      <div class="lv-grid">
        <div class="lv-cell"><span>Giriş</span><strong>${fmt(s.entry)}</strong></div>
        <div class="lv-cell"><span class="js-sl-lbl">Stop Loss</span><strong class="js-sl">${fmt(s.sl)}</strong></div>
        <div class="lv-cell"><span class="js-tp1-lbl">TP1 (%50)</span><strong>${fmt(s.tp1 || s.target_price)}</strong></div>
        <div class="lv-cell"><span class="js-tp2-lbl">TP2 (%30)</span><strong>${s.tp2 ? fmt(s.tp2) : "-"}</strong></div>
        <div class="lv-cell"><span class="js-tp3-lbl">TP3 (kalan %20)</span><strong>${s.tp3 ? fmt(s.tp3) : "-"}</strong></div>
        <div class="lv-cell"><span>Hedef Kaynağı</span><strong>${esc(s.target_source || "-")}</strong></div>
        <div class="lv-cell"><span>Profil</span><strong>Aktif PAPER · deneysel</strong></div>
        <div class="lv-cell"><span>Risk / Potansiyel</span><strong>%${s.risk_pct ?? "-"} · ${s.target_r ?? s.rr ?? "-"}R</strong></div>
      </div>
      <div class="close-box">
        <div class="js-close-info">-</div>
        <button type="button" class="btn close-btn js-close" disabled>✕ Pozisyonu Şimdi Kapat</button>
      </div>
      <div class="chips">${(s.concepts || []).map(c => `<span class="chip">${esc(c)}</span>`).join("")}</div>
      <div class="ai-note">${esc(s.ai_reason || "")}</div>
      <div class="inv-note">Giriş: ${esc(s.entry_reason || "-")}<br/>Stop gerekçesi: ${esc(s.stop_reason || s.invalidation || "-")}<br/>Çıkış/hedef gerekçesi: ${esc(s.target_reason || "-")}</div>
    </div>`;
}

function updateSigCard(el, s) {
  const stage = s.stage || 0;
  const hasFreshCur = s.current_price !== undefined && s.current_price !== null && s.last_price_fresh;
  const cur = hasFreshCur ? s.current_price : null;
  const rNow = hasFreshCur ? (s.r_now || 0) : 0;
  const dist = hasFreshCur ? (s.dist_pct || 0) : 0;
  el.classList.toggle("focused", s.pair === selectedPair);
  el.classList.toggle("late", !!s.late);
  setText(el.querySelector(".js-cur"), hasFreshCur ? fmt(cur) : "LAST fiyatı bekleniyor");
  setText(el.querySelector(".js-r"), hasFreshCur ? `${rNow >= 0 ? "▲ +" : "▼ "}${rNow.toFixed(2)}R · ${dist >= 0 ? "+" : ""}${dist}%` : "Anlık R: veri bekleniyor");
  const now = el.querySelector(".js-now");
  if (now && hasFreshCur) now.style.left = `${trackPos(s, cur)}%`;
  let st = s.staged
    ? (stage >= 2 ? (s.tp3_hit ? "TP1+TP2 alındı, TP3 görüldü · kalan %20 sıkı iz süren stopta" : "TP1+TP2 alındı · kalan %20 iz süren stopta · TP3'te hepsi kapanır")
       : stage === 1 ? "TP1 alındı (%50) · stop girişte · TP2 bekleniyor"
       : "TP1 bekleniyor · aynı mumda SL/TP görülürse SL önceliklidir")
    : (stage >= 3 ? "Tek hedef gerçekleşti" : "Tek hedef bekleniyor · aynı mumda SL/TP görülürse SL önceliklidir");
  if (s.late) st = "Fiyat giriş bölgesinden uzaklaştı · girişi kovalama";
  setText(el.querySelector(".js-stage"), st);
  setText(el.querySelector(".js-sl-lbl"), "Stop Loss");
  setText(el.querySelector(".js-sl"), fmt(s.sl));
  setText(el.querySelector(".js-tp1-lbl"), stage >= 1 ? "TP1 ✓ alındı (%50)" : "TP1 (%50)");
  setText(el.querySelector(".js-tp2-lbl"), stage >= 2 ? "TP2 ✓ alındı (%30)" : "TP2 (%30)");
  setText(el.querySelector(".js-tp3-lbl"), s.tp3_hit ? "TP3 ✓ görüldü" : "TP3 (kalan %20)");
  const btn = el.querySelector(".js-close");
  if (btn) {
    const ok = hasFreshCur && s.close_now_r !== null && s.close_now_r !== undefined;
    const sg = v => `${v >= 0 ? "+" : ""}${v.toFixed(2)}`;
    const txt = ok
        ? `Şimdi kapatırsan: ${sg(s.close_now_pct * leverageVal)}% (${leverageVal}x) · ${sg(s.close_now_pct)}% (1x) · ${sg(s.close_now_r)}R · plana göre ${sg(s.close_now_usd)} $`
        : "Kapatmak için güncel fiyat bekleniyor";
    setText(el.querySelector(".js-close-info"), txt);
    btn.disabled = !ok;
    btn.textContent = "✕ Pozisyonu Şimdi Kapat";
    btn.dataset.summary = `${s.pair} (${s.tf} ${s.side}) - ${txt}`;
  }
  const quoteMeta = el.querySelector(".js-quote-meta");
  if (quoteMeta) {
    const age = s.last_price_age_ms == null ? "?" : `${Math.round(s.last_price_age_ms / 1000)} sn`;
    quoteMeta.textContent = `Sinyal fiyatı ${s.signal_price_source || "LAST (OKX SWAP)"} · veri yaşı ${age} · ${s.last_price_fresh ? "güncel" : "bayat/bekleniyor"}`;
  }
}

let sigListKey = "";
function renderSignals(sigs) {
  const list = document.getElementById("sigList");
  const key = sigs.map(s => s.id).join("|");
  if (key !== sigListKey) {
    const st = list.scrollTop;
    sigListKey = key;
    list.innerHTML = sigs.length
      ? sigs.map(buildSigCard).join("")
      : `<div class="sig-card muted" style="cursor:default;">İki bağımsız motor taranıyor: (1) hacimli BOS → Supply/Demand retesti; teyit yoksa taze FVG/OB alternatifi. (2) likidite süpürmesi → hacimli MSS/displacement → IFVG dönüşü ve ilk retest. Ana sinyal zamanları 1H/4H/1D; 30M yalnızca yardımcıdır. Geçerli kurulum yoksa sinyal üretilmez. Kârlılık henüz doğrulanmamıştır.</div>`;
    list.scrollTop = st;
  }
  const cards = list.children;
  sigs.forEach((s, i) => { if (cards[i] && cards[i].dataset && cards[i].dataset.id) updateSigCard(cards[i], s); });
}

async function closeTrade(id, btn) {
  if (!confirm(`${btn.dataset.summary} | Kalan pozisyonun tamamı güncel fiyattan kapatılsın mı? (Sadece panel takibi; borsaya emir gitmez.)`)) return;
  try {
    const r = await fetch(`/api/close_trade?id=${encodeURIComponent(id)}`, { method: "POST" });
    const res = await r.json();
    if (!res.ok) alert(res.error || "Kapatılamadı");
  } catch (e) {
    alert("Sunucuya ulaşılamadı; işlem durumunu kontrol et.");
  }
  poll();
}

document.getElementById("sigList").addEventListener("click", (e) => {
  const closeBtn = e.target.closest(".js-close");
  if (closeBtn) {
    closeTrade(closeBtn.closest(".sig-card").dataset.id, closeBtn);
    return;
  }
  const card = e.target.closest(".sig-card");
  if (card && card.dataset.pair) focusSignal(card.dataset.pair, card.dataset.tf, card.dataset.id);
});

function flashSignal(id) {
  const list = document.getElementById("sigList");
  const el = Array.from(list.children).find(c => c.dataset && c.dataset.id === id);
  if (!el) return;
  list.scrollTop = 0;
  el.classList.add("flash");
  setTimeout(() => el.classList.remove("flash"), 3600);
}

const CLASS_LABEL = { CRYPTO: "KRİPTO", EQUITY: "HİSSE", COMMODITY: "EMTİA", FX: "DÖVİZ", BOND: "TAHVİL", UNKNOWN: "?" };
function classTag(c) {
  if (!c || c === "CRYPTO") return "";
  return ` <span class="muted" style="border:1px solid #444;border-radius:4px;padding:0 5px;font-size:10px;">${esc(CLASS_LABEL[c] || c)}</span>`;
}

let closedListKey = "";
function renderClosedTrades(closedList) {
  const box = document.getElementById("closedList");
  const items = closedList || [];
  setText(document.getElementById("closedCnt"), `${items.length} kayıt · ${leverageVal}x`);
  const key = items.map(t => `${t.id}:${t.status}:${t.exit_price}:${t.leverage}:${t.post_sl ? t.post_sl.n : 0}:${t.post_ex ? t.post_ex.n : 0}`).join("|");
  if (key === closedListKey) return;
  closedListKey = key;
  if (!items.length) {
    box.innerHTML = `<div class="muted">Henüz kapanmış WIN veya LOSS pozisyon bulunmuyor.</div>`;
    return;
  }
  box.innerHTML = items.map(t => {
    const isWin = t.status === "WIN";
    const rSign = t.raw_pct >= 0 ? "+" : "";
    const lSign = t.lev_pct >= 0 ? "+" : "";
    const exitLbl = t.exit_reason === "SL" ? "Stop Loss Fiyatı" : (t.exit_reason ? `${esc(t.exit_reason)} Fiyatı` : "Çıkış Fiyatı");
    const ps = t.post_sl;
    const psTxt = (!isWin && ps)
      ? `stop sonrası ${ps.n}/${ps.bars} mum: ${ps.back ? "girişe döndü" : "girişe dönmedi"}${ps.tp1 ? " · TP1'e ulaştı" : ""} · en iyi ${ps.best_r >= 0 ? "+" : ""}${ps.best_r}R · aleyhe ek ${ps.cont_r}R`
      : "";
    const pe = t.post_ex;
    const peTxt = pe
      ? `çıkıştan sonra ${pe.n}/${pe.bars} mum: aynı yönde ek +${pe.fav_pct}% · geri dönüş %${pe.adv_pct}`
      : "";
    const peakTxt = (t.peak_pct !== null && t.peak_pct !== undefined)
      ? `en iyi görülen +${t.peak_pct}% · alınan ${rSign}${t.raw_pct.toFixed(2)}% (kaldıraçsız)`
      : "";
    const outcomeTxt = isWin
      ? `${rSign}${t.raw_pct.toFixed(2)}%'de ${esc(t.exit_reason || "TP")} oldu`
      : `${rSign}${t.raw_pct.toFixed(2)}% ${esc(t.exit_reason || "SL")} oldu`;
    return `
      <div class="closed-row" data-id="${esc(t.id)}" data-pair="${esc(t.pair)}" data-tf="${esc(t.tf)}">
        <div>
          <div class="pair">${esc(t.pair)} <span class="muted">(${esc(t.tf)} · ${esc(t.side)} · ${esc(t.strategy_label || "Eski geçmiş")})</span>${classTag(t.asset_class)}</div>
          <div class="sub">Kapanış: ${esc(t.closed_at)}${(t.fvg_align === undefined || t.fvg_align === null) ? "" : ` · FVG ${t.fvg_align ? "✓" : "✗"} · OB ${t.ob_align ? "✓" : "✗"}`}${t.btc_align ? ` · BTC ${esc(t.btc_align)}` : ""}${t.htf_align ? ` · 4H/1D ${esc(t.htf_align)}` : ""}${t.cluster_1h != null ? ` · küme ${esc(t.cluster_1h)}` : ""}</div>
        </div>
        <div>
          <span class="st-tag ${isWin ? "win" : "loss"}">${isWin ? "KÂR (WIN)" : "STOP (LOSS)"}</span>
          <div class="sub" style="margin-top:3px;">${esc(outcomeTxt)}</div>
          ${peakTxt ? `<div class="sub" style="margin-top:3px;">${esc(peakTxt)}</div>` : ""}
          ${psTxt ? `<div class="sub" style="margin-top:3px;">${esc(psTxt)}</div>` : ""}
          ${peTxt ? `<div class="sub" style="margin-top:3px;">${esc(peTxt)}</div>` : ""}
        </div>
        <div>
          <span class="c-lbl">Giriş Fiyatı</span>
          <strong class="c-val">${fmt(t.entry)}</strong>
        </div>
        <div>
          <span class="c-lbl">${exitLbl}</span>
          <strong class="c-val">${fmt(t.exit_price)}</strong>
        </div>
        <div class="right">
          <span class="c-lbl">Kâr / Zarar (${t.leverage}x Kaldıraç${t.plan_leverage ? ` · plan ${t.plan_leverage}x` : ""})</span>
          <strong class="c-val">${lSign}${t.lev_pct.toFixed(2)}% <span class="muted">(${rSign}${t.raw_pct.toFixed(2)}% · ${t.pnl_r >= 0 ? "+" : ""}${t.pnl_r}R)</span></strong>
        </div>
      </div>`;
  }).join("");
}

document.getElementById("closedList").addEventListener("click", (e) => {
  const row = e.target.closest(".closed-row");
  if (row && row.dataset.pair) focusSignal(row.dataset.pair, row.dataset.tf, row.dataset.id);
});

function renderFaz3(d) {
  const ts = d.trade_stats || {};
  setText(document.getElementById("kOpen"), `${ts.opened ?? 0}`);
  setText(document.getElementById("kTpCnt"), `${ts.win ?? 0}`);
  setText(document.getElementById("kSlCnt"), `${ts.loss ?? 0}`);
  setText(document.getElementById("kPend"), `${ts.pending ?? 0}`);
  setText(document.getElementById("kExpd"), `${ts.expired ?? 0}`);
  const n1x = Number(d.net_1x_pct ?? 0);
  const t1x = Number(d.today_1x_pct ?? 0);
  setText(document.getElementById("kNet1x"), `${n1x >= 0 ? "+" : ""}${n1x.toFixed(2)}% (Bugün: ${t1x >= 0 ? "+" : ""}${t1x.toFixed(2)}%)`);
  const rg = d.risk_guard || {};
  const dp = Number(rg.day_pnl_usd ?? 0);
  const guardTxt = rg.max_open != null || rg.max_daily_loss_usd != null
    ? ` · Riskli açık: ${rg.open_risk_positions ?? 0}/${rg.max_open ?? "∞"} · Bugün net: ${dp >= 0 ? "+" : "-"}$${Math.abs(dp).toFixed(2)} (limit -$${rg.max_daily_loss_usd ?? "∞"})`
    : "";
  const rsAll = (d.result_summary || []).find(r => r.tf === "ALL");
  const tp1Txt = (rsAll && rsAll.decided)
    ? ` · TP1'e ulaşan: ${rsAll.tp1_hit}/${rsAll.decided} (%${rsAll.tp1_wr})`
    : "";
  setText(document.getElementById("sigSummary"),
    `Sanal takip (iki motor toplamı): ${ts.opened ?? 0} açılan · ${ts.pending ?? 0} açık · ${ts.win ?? 0} WIN · ${ts.loss ?? 0} LOSS${tp1Txt} · Bugün: ${d.today_signals ?? 0} / ${d.max_day ?? 'Sınırsız'}${guardTxt}`);

  const lp = d.live_perf || {};
  setText(document.getElementById("kWr"), Number(lp.trades || 0) > 0 ? `${lp.win_rate ?? 0.0}%` : "—");
  setText(document.getElementById("kPf"), `${lp.profit_factor ?? 0.00}`);
  setText(document.getElementById("kDd"), `${lp.max_drawdown_r ?? 0.00}R`);
  setText(document.getElementById("kExp"), `${lp.expectancy_r ?? 0.000}R`);
  setText(document.getElementById("kRr"), `${lp.avg_rr ?? 0.00}`);

  const lr = d.learning || {};
  const fails = (lr.top_fail_reasons || []).map(f => `${f.reason} (${f.count})`).join(", ");
  const blk = (lr.blocked_symbols || []).join(", ");
  document.getElementById("learnTxt").innerHTML =
    `Sistem: <b>Supply & Demand + Liquidity Sweep / MSS / IFVG (1H/4H/1D)</b> · Kapanmış PAPER örneği: <b>${lr.learned_trades ?? 0}</b><br/>` +
    `Başarısızlık Nedenleri: ${esc(fails || "Henüz kayıt yok")}` +
    (blk ? `<br/>Geçici bloklu pariteler: ${esc(blk)}` : "");

  const grpTxt = (lr.groups_table || []).map(g => `${g.code}: ${g.wr}% (${g.net_r}R, ${g.win + g.loss} işlem)`).join(" | ");
  const comboTxt = (lr.combos_table || []).slice(0, 5).map(c => `${c.code}: ${c.wr}% (${c.net_r}R, ${c.win + c.loss})`).join(" | ");
  const tfTxt = (lr.tfs_table || []).map(t => `${t.name}: ${t.wr}% (${t.net_r}R)`).join(" | ");
  const topC = (lr.concepts_table || []).slice(0, 4).map(c => `${c.name} (${c.mult}x)`).join(", ");
  const clsTxt = Object.entries(d.class_stats || {}).map(([k, g]) => `${CLASS_LABEL[k] || k}: ${g.wr}% (${g.net_r}R, ${g.n} işlem)`).join(" | ");
  const sr = d.strategy_research || {};
  const smcRows = (sr.strategies || []).map(x => {
    const byTf = Object.entries(x.by_tf || {}).map(([tf, m]) => `${tf}: ${m.closed} kapanan, WR ${m.win_rate ?? "—"}%, Exp ${m.expectancy_r ?? "—"}R`).join(" · ");
    const byEntry = Object.entries(x.by_entry || {}).map(([entry, m]) => `${entry}: ${m.closed} kapanan, WR ${m.win_rate ?? "—"}%, Net ${m.net_r}R`).join(" · ");
    return `<div><b>${esc(x.name || x.code)}</b>: ${x.signals} sinyal · ${x.closed} kapanan · WR ${x.win_rate ?? "—"}% · PF ${x.profit_factor} · Net ${x.net_r}R · Exp ${x.expectancy_r ?? "—"}R · DD ${x.max_drawdown_r}R · Açık ${x.open}<br/><span class="muted">${esc(byTf || "Zaman dilimi verisi bekleniyor")}</span><br/><span class="muted">Giriş tipi: ${esc(byEntry || "Henüz kapanan giriş tipi yok")}</span></div>`;
  }).join("");
  const leader = sr.provisional_leader ? `Geçici lider: ${sr.provisional_leader} (en az 30 kapanmış işlem ve pozitif expectancy/PF>1)` : "Henüz lider yok: her model için yeterli örneklem veya pozitif net avantaj bekleniyor.";
  document.getElementById("perfBreakTxt").innerHTML =
    `<b>Bağımsız motor sonuçları (birbirine karıştırılmaz; 30 kapanış öncesi lider seçilmez)</b><br/>${smcRows || "Kapanmış işlem bekleniyor."}<div style="margin-top:4px;color:#e0b45a">${esc(leader)}</div>` +
    `<div style="margin-top:6px">Mevcut oturum kapanan işlemleri: ${esc(grpTxt || "Henüz yok")}<br/>Zaman dilimleri: ${esc(tfTxt || "Henüz yok")}<br/>Varlık sınıfı: ${esc(clsTxt || "Henüz yok")}</div>`;

  const bt = d.backtest;
  const btEl = document.getElementById("btTxt");
  if (bt && bt.running) {
    btEl.textContent = `${bt.pair || "Seçili parite"} ${bt.tf || ""} backtest çalışıyor...`;
  } else if (bt && bt.error) {
    btEl.textContent = bt.error;
  } else if (bt && bt.ok) {
    const o = bt.overall || {};
    const rows = (bt.engines || []).map(r =>
      `<div style="margin-top:5px"><b>${esc(r.strategy)} / ${esc(r.entry_variant)}</b>: ${r.signal_count ?? 0} tetik · ${r.trade_count} işlem · WR ${r.win_rate}% · PF ${r.profit_factor} · Net ${r.net_r}R · Exp ${r.expectancy_r}R · Max DD ${r.max_drawdown_r}R · SL ${r.sl_rate ?? 0}% · Timeout ${r.timeout_rate ?? 0}% · Ort. maliyet ${r.avg_cost_r ?? 0}R` +
      `${r.sample_warning ? ` · <span style="color:#e0b45a">${esc(r.sample_warning)}</span>` : ""}` +
      ` · Atlanan: kovalama ${r.skipped_chase}, çakışma ${r.skipped_overlap}, tamamlanmamış ${r.incomplete}</div>`
    ).join("");
    btEl.innerHTML = `<b>${esc(bt.pair)} · ${esc(bt.tf)} · ${bt.candles} temiz mum</b> (${esc(bt.from)}–${esc(bt.to)})<br/>` +
      `Tahmini round-trip maliyet: <b>${bt.cost_pct_assumption}%</b><br/>` +
      `Toplu motor özeti (ayrı deneylerin basit toplamı, portföy simülasyonu değildir): <b>${o.trades} işlem · WR ${o.win_rate}% · PF ${o.profit_factor} · Net ${o.net_r}R · Exp ${o.expectancy_r}R · Max DD ${o.max_drawdown_r}R</b>` +
      `${rows}<div style="margin-top:7px;color:#e0b45a">${esc(bt.notice || "")}</div>`;
  } else {
    btEl.textContent = "Sinyal kartına tıklayın: o sinyalin üretildiği mumlar, Supply/Demand, FVG, Order Block, BOS, likidite, giriş ve stop çizimleri burada gösterilir.";
  }

  const ba = d.block_analysis;
  const bEl = document.getElementById("blockTxt");
  if (bEl && ba) {
    const frows = (ba.filters || []).map(r => {
      const virt = r.virt_n
        ? `sanal ${r.virt_n} işlem · WR ${r.virt_wr}% · SL ${r.virt_sl}% · Net ${r.virt_net_r}R · Exp ${r.virt_exp}R${r.virt_n < 20 ? " (örnek az, kesin yorum yapma)" : ""}`
        : "sanal sonuç bekleniyor";
      const tops = (r.top_symbols || []).length ? ` · en çok: ${esc(r.top_symbols.join(", "))}` : "";
      return `<div><b>${esc(r.filter)}</b>: ${r.blocked} kez engelledi · ${virt}${tops}</div>`;
    }).join("");
    const srows = (ba.symbols || []).map(r => `<div>${esc(r.pair)}: ${r.total} · ${esc((r.top || []).join(", "))}</div>`).join("");
    const fun = (ba.funnel || []).map(f => `${esc(f.name)} ${f.count}`).join(" | ");
    bEl.innerHTML =
      `Supply & Demand ve Liquidity IFVG iki ayrı normal PAPER motorudur. Gölge motor/ayrı gölge defteri yoktur; iki motorun performansı birbirine karıştırılmadan raporlanır.<br/>` +
      `<div style="margin-top:6px"><b>Filtre bazında (sanal net R'ye göre sıralı)</b></div>${frows || "Henüz veri yok"}` +
      `<div style="margin-top:6px"><b>Parite bazında en çok engellenenler</b></div>${srows || "Henüz veri yok"}` +
      `<div style="margin-top:6px"><b>Erken eleme hunisi (kurulum hiç oluşmadı)</b>: ${fun || "-"}</div>`;
  }

  const cs = d.confluence_stats, pst = d.post_stop_stats;
  const bEl3 = document.getElementById("blockTxt");
  if (bEl3 && bEl3.parentNode) {
    let ex = document.getElementById("extraStatsTxt");
    if (!ex) {
      ex = document.createElement("div");
      ex.id = "extraStatsTxt";
      ex.className = bEl3.className;
      ex.style.marginTop = "10px";
      bEl3.parentNode.insertBefore(ex, bEl3.nextSibling);
    }
    const g = (a) => (a && a.n) ? `${a.n} işlem · ort ${a.avg_r >= 0 ? "+" : ""}${a.avg_r}R · WR ${a.wr}%` : "henüz yok";
    let html = "";
    const rs = d.result_summary;
    if (rs && rs.length) {
      const sg = (v) => (v >= 0 ? "+" : "") + v;
      html += `<div><b>Sonuç özeti</b> (fiyat hareketi %, maliyet dahil, kaldıraçsız)</div>`;
      rs.forEach(r => {
        if (!r.decided && !r.closed && !r.open_partial) return;
        const lbl = r.tf === "ALL" ? "Tümü" : r.tf;
        const small = r.decided < 20 ? " (örnek az, kesin yorum yapma)" : "";
        html += `<div style="margin-top:4px"><b>${lbl}</b> · TP1'de tamamen çıksaydık: ${r.decided} işlem karara bağlandı · TP1'e ulaşan ${r.tp1_hit} (WR %${r.tp1_wr}) · stop ${r.stopped} · ` +
          `toplam ${sg(r.simple_total_pct)}% · işlem başı ${sg(r.simple_avg_pct)}%` +
          `${r.breakeven_wr != null ? ` · başa baş WR ≈ %${r.breakeven_wr}` : ""}${small}</div>` +
          `<div class="muted" style="margin-left:10px">Mevcut kademeli sistem: kapanan ${r.closed} (WIN ${r.closed_win}, WR %${r.closed_wr}) toplam ${sg(r.closed_total_pct)}% · ` +
          `açıkta kısmi kâr alınmış ${r.open_partial} işlem (alınan ${sg(r.open_partial_pct)}%) · TP1/stop'a henüz ulaşmamış açık ${r.open_undecided}</div>`;
      });
      html += `<div class="muted" style="margin-top:4px">Başa baş WR: TP1'de çıkış stratejisinin zarar etmemesi için gereken minimum TP1'e ulaşma oranı. TP1 WR bunun üstündeyse bu senaryo artıda.</div>`;
    }
    if (cs) {
      const small = [cs.fvg_align, cs.ob_align].some(x => x && ((x.yes && x.yes.n < 20) || (x.no && x.no.n < 20)));
      html += `<div><b>FVG / Order Block uyumu</b> (yardımcı etiket, sinyali engellemez${small ? " · örnek az, kesin yorum yapma" : ""})</div>` +
        `<div>FVG uyumlu: ${g(cs.fvg_align.yes)} | uyumsuz: ${g(cs.fvg_align.no)}</div>` +
        `<div>OB uyumlu: ${g(cs.ob_align.yes)} | uyumsuz: ${g(cs.ob_align.no)}</div>` +
        `<div>İkisi de uyumlu: ${g(cs.both)} | hiçbiri: ${g(cs.none)}</div>` +
        `<div class="muted">Etiketsiz eski işlem: ${cs.untagged} (dahil değil)</div>`;
    }
    const cx = d.context_stats;
    if (cx) {
      const gl = (a) => (a && a.n) ? `${a.n} işlem · WR ${a.wr}% · ${a.net_r >= 0 ? "+" : ""}${a.net_r}R` : "yok";
      const row = (title, grp, labels) =>
        `<div>${title}: ${labels.map(([k, t]) => `${t} ${gl(grp && grp[k])}`).join(" | ")}</div>`;
      html += `<div style="margin-top:6px"><b>Bağlam etiketleri</b> (yardımcı etiket, sinyali engellemez · örnek az olabilir, kesin yorum yapma)</div>` +
        row("BTC 4H yönü ile", cx.btc_align, [["UYUMLU", "uyumlu"], ["ZIT", "zıt"], ["NÖTR", "nötr"]]) +
        row("Üst TF (1H→4H, 4H→1D) ile", cx.htf_align, [["UYUMLU", "uyumlu"], ["ZIT", "zıt"], ["NÖTR", "nötr"]]) +
        row("Sinyal yönünde ne kadar yol almıştı (ATR)", cx.ext, [["lt2", "&lt;2"], ["2to4", "2-4"], ["4to6", "4-6"], ["ge6", "6+"]]) +
        row("Son 60 dk aynı yönde sinyal (küme)", cx.cluster, [["c0_5", "0-5"], ["c6_15", "6-15"], ["c16", "16+"]]) +
        row("Sinyal anında aynı yönde açık pozisyon", cx.open_same, [["o0_4", "0-4"], ["o5_14", "5-14"], ["o15", "15+"]]) +
        row("Gün tipi (UTC)", cx.weekend, [["ICI", "hafta içi"], ["SONU", "hafta sonu"]]) +
        `<div class="muted">Etiketsiz eski işlem: ${cx.untagged} (yalnızca gün tipi hesaba dahil)</div>`;
    }
    const wf = d.whatif_stats, ev = d.event_stats;
    if (ev && ev.all && ev.all.events) {
      const e1 = (a) => a.events ? `${a.events} olay (${a.trades} işlem) · kazanan olay ${a.win_events} · olay başı ${a.avg_event_r >= 0 ? "+" : ""}${a.avg_event_r}R` : "yok";
      html += `<div style="margin-top:6px"><b>Bağımsız olay istatistiği</b> (aynı saatte aynı yöndeki sinyaller tek olay sayılır; etkin örnek = olay sayısı)</div>` +
        `<div>Hepsi: ${e1(ev.all)}</div><div>LONG: ${e1(ev.LONG)} | SHORT: ${e1(ev.SHORT)}</div>`;
    }
    if (wf && wf.n) {
      const sgn = (v) => (v >= 0 ? "+" : "") + v;
      html += `<div style="margin-top:6px"><b>"Ya olsaydı" ölçümü</b> (sadece ölçüm, kuralları değiştirmez · ${wf.n} kapanan işlem · gerçek net ${sgn(wf.actual_net_r)}R · ${wf.note})</div>` +
        wf.be.map(r => `<div>Stop, ${r.x}R görülünce girişe çekilseydi: ${r.reached} işlem ${r.x}R gördü, ${r.back_to_entry} tanesi girişe döndü → net ${sgn(r.alt_net_r)}R (fark ${sgn(r.delta_r)}R)</div>`).join("") +
        wf.tp.map(r => `<div>TP1 ${r.x}R'a çekilip hepsi orada kapansaydı: ulaşan ${r.hit} (%${r.hit_pct}) → net ${sgn(r.alt_net_r)}R (fark ${sgn(r.delta_r)}R)</div>`).join("");
    }
    if (pst) {
      html += `<div style="margin-top:6px"><b>Stop sonrası ne oluyor?</b> (stop olan işlemden sonraki ${pst.bars} mum)</div>` +
        (pst.done
          ? `<div>${pst.done} işlemin: girişe geri dönen ${pst.back_entry} (%${pst.back_pct}) · TP1'e ulaşan ${pst.reached_tp1} · stop'tan 1R+ daha aleyhe giden ${pst.continued}${pst.done < 20 ? " (örnek az, kesin yorum yapma)" : ""}</div>`
          : `<div>Henüz tamamlanmış takip yok</div>`) +
        (pst.tracking ? `<div class="muted">Takibi süren: ${pst.tracking}</div>` : "");
    }
    const pxs = d.post_exit_stats;
    if (pxs) {
      html += `<div style="margin-top:6px"><b>Kâr alınan işlemlerde çıkıştan sonra ne oluyor?</b> (TRAIL/BE/TP3/MANUEL sonrası ${pxs.bars} mum)</div>` +
        (pxs.done
          ? `<div>${pxs.done} işlemde fiyat çıkıştan sonra aynı yönde ortalama +${pxs.avg_fav_pct}% daha gitti · ek hareketi stop mesafesinden (1R) büyük olan ${pxs.over_1r} · ortalama geri dönüş (aleyhe) %${pxs.avg_adv_pct}${pxs.done < 20 ? " (örnek az, kesin yorum yapma)" : ""}</div>`
          : `<div>Henüz tamamlanmış takip yok</div>`) +
        (pxs.tracking ? `<div class="muted">Takibi süren: ${pxs.tracking}</div>` : "");
    }
    ex.innerHTML = html;
  }

  setText(document.getElementById("abTxt"), "Supply & Demand ve Liquidity IFVG ayrı performans tablolarında karşılaştırılır; tek bir birleşik strateji gibi değerlendirilmez.");
}

function render(data) {
  currentTf = data.tf || currentTf;
  priceMode = data.price_mode || priceMode;
  selectedPair = data.selected_pair || selectedPair;
  leverageVal = data.leverage !== undefined ? Number(data.leverage) : leverageVal;
  allItems = data.items || [];

  if (!uiSyncedOnce) {
    uiSyncedOnce = true;
    bellEnabled = data.bell_enabled !== undefined ? Boolean(data.bell_enabled) : true;
    radioEnabled = Boolean(data.radio_enabled);
    radioVol = data.radio_vol !== undefined ? Number(data.radio_vol) : 30;
    radioIdx = data.radio_idx !== undefined ? Number(data.radio_idx) : 0;
    document.getElementById("radioVol").value = String(radioVol);
    const bBtn = document.getElementById("bellBtn");
    bBtn.textContent = bellEnabled ? "Çan: AÇIK" : "Çan: KAPALI";
    bBtn.classList.toggle("active", bellEnabled);
    const rBtn = document.getElementById("radioBtn");
    rBtn.classList.toggle("active", radioEnabled);
    if (radioEnabled) {
      rBtn.textContent = `Radyo: ${RADIO_STREAMS[radioIdx % RADIO_STREAMS.length].name.split(" ")[0]}`;
    }
  }
  syncLeverageButtons();

  document.querySelectorAll(".btn.tf").forEach(b => b.classList.toggle("active", b.dataset.tf === currentTf));
  const pms = document.getElementById("priceModeSel");
  if (pms.value !== priceMode) pms.value = priceMode;

  const errPart = data.scan_errors ? ` · Hata:${data.scan_errors}` : "";
  const scanInfo = data.scanning ? ` · Taranıyor (${data.scan_ok}/${data.scan_total}${errPart})` : (data.last_scan ? ` · Tarama ${data.last_scan} (${data.scan_ok}/${data.scan_total}${errPart})` : "");
  setText(document.getElementById("metaTxt"), `${data.ws_status || "-"}${scanInfo}`);
  const dh = data.data_health || {};
  const mu = data.market_universe || {};
  const universeLabel = mu.using_fallback
    ? `YEDEK LİSTE (${dh.tracked_pairs ?? 0})`
    : `AKTİF SWAP ${mu.eligible ?? dh.tracked_pairs ?? 0}`;
  setText(document.getElementById("dataHealth"),
    `WS: ${dh.ws_connected ? "BAĞLI" : "BAĞLI DEĞİL"} · Evren: ${universeLabel} · Bayat LAST: ${dh.stale_last_prices ?? 0}/${dh.tracked_pairs ?? 0} · WS reconnect: ${dh.ws_reconnects ?? 0}`);

  const sel = data.selected_item;
  const sigs = data.signals || [];

  const curIds = new Set(sigs.map(s => s.id));
  let newestSig = null;
  if (knownSignalIds === null) {
    knownSignalIds = curIds;
  } else {
    sigs.forEach(s => { if (!knownSignalIds.has(s.id) && !newestSig) newestSig = s; });
    knownSignalIds = curIds;
    if (newestSig) {
      selectedPair = newestSig.pair;
      playLoudBell();
    }
  }

  renderPairList();

  if (sel) {
    setText(document.getElementById("chartTitle"), `${sel.pair} · ${currentTf} · ${sel.price_label}`);
    setText(document.getElementById("chartPrice"), fmt(sel.price));
    setText(document.getElementById("chartMeta"), `Gecikme: ${Math.round((sel.age_ms || 0) / 1000)}sn | Kaynak: ${sel.provider}${sel.price_fresh ? "" : " | ⚠ gecikmeli veri"}`);
    setText(document.getElementById("lastVal"), fmt(sel.last_price));
    setText(document.getElementById("markVal"), fmt(sel.mark_price));
    setText(document.getElementById("indexVal"), fmt(sel.index_price));
  }
  renderChart(sel, currentTf, sigs);

  setText(document.getElementById("sigCnt"), String(sigs.length));
  renderSignals(sigs);
  if (newestSig) flashSignal(newestSig.id);

  renderFaz3(data);
  renderClosedTrades(data.closed_trades);
}

document.getElementById("searchInp").addEventListener("input", (e) => {
  searchFilter = e.target.value || "";
  renderPairList();
});

async function poll() {
  if (polling) return;
  polling = true;
  try {
    const r = await fetch("/api/state", { cache: "no-store" });
    render(await r.json());
    failCount = 0;
  } catch (e) {
    console.error(e);
    failCount += 1;
    if (failCount > 3) setText(document.getElementById("metaTxt"), "Sunucuya ulaşılamıyor...");
  } finally {
    polling = false;
  }
}

async function selectPair(pair) {
  selectedPair = pair;
  chartKey = "";
  await fetch(`/api/select?pair=${encodeURIComponent(pair)}`, { method: "POST" });
  await fetch("/api/chart_trade?id=", { method: "POST" });
  poll();
}

async function focusSignal(pair, tf, tradeId) {
  if (tf && tf !== currentTf) {
    chartKey = "";
    await fetch(`/api/chart_tf?tf=${encodeURIComponent(tf)}`, { method: "POST" });
  }
  selectedPair = pair;
  chartKey = "";
  await fetch(`/api/select?pair=${encodeURIComponent(pair)}`, { method: "POST" });
  await fetch(`/api/chart_trade?id=${encodeURIComponent(tradeId || "")}`, { method: "POST" });
  await poll();
  document.getElementById("chartBox").scrollIntoView({ behavior: "smooth", block: "center" });
}

document.getElementById("priceModeSel").addEventListener("change", async (e) => {
  chartKey = "";
  await fetch(`/api/price_mode?mode=${encodeURIComponent(e.target.value)}`, { method: "POST" });
  poll();
});

document.querySelectorAll(".btn.tf").forEach(btn => {
  btn.addEventListener("click", async () => {
    chartKey = "";
    await fetch(`/api/chart_tf?tf=${encodeURIComponent(btn.dataset.tf)}`, { method: "POST" });
    poll();
  });
});

document.getElementById("scanBtn").addEventListener("click", async () => {
  await fetch(`/api/scan?tf=${encodeURIComponent(currentTf)}`, { method: "POST" });
  poll();
});

document.getElementById("clearClosedBtn").addEventListener("click", async () => {
  try {
    closedListKey = "";
    document.getElementById("closedList").innerHTML = `<div class="muted">Henüz kapanmış WIN veya LOSS pozisyon bulunmuyor.</div>`;
    setText(document.getElementById("closedCnt"), `0 kayıt · ${leverageVal}x`);
    await fetch("/api/clear_closed", { method: "POST" });
    await poll();
  } catch (e) {}
});

document.getElementById("resetNetBtn").addEventListener("click", async () => {
  try {
    await fetch("/api/reset_net_1x", { method: "POST" });
    poll();
  } catch (e) {}
});

document.getElementById("closeAllBtn").addEventListener("click", async () => {
  if (!confirm("TÜM açık sanal pozisyonlar güncel fiyattan kapatılsın mı? (Sadece panel takibi; borsaya emir gitmez. Geri alınamaz.)")) return;
  try {
    const res = await (await fetch("/api/close_all", { method: "POST" })).json();
    if (!res.ok) alert(res.error || "Kapatılamadı");
    else alert(`Kapatılan: ${res.closed}` + (res.skipped ? ` · Fiyat yok/atlanan: ${res.skipped} (tekrar dene)` : ""));
  } catch (e) {
    alert("Sunucuya ulaşılamadı; durumu kontrol et.");
  }
  poll();
});

document.getElementById("ntfyTestBtn").addEventListener("click", async () => {
  try {
    const res = await (await fetch("/api/ntfy_test", { method: "POST" })).json();
    alert(res.ok ? `Test gönderildi. ntfy konusu: ${res.topic}` : `Gönderilemedi: ${res.error} (konu: ${res.topic})`);
  } catch (e) {
    alert("Sunucuya ulaşılamadı.");
  }
});

initChart();
poll();
setInterval(poll, 1500);
</script>
</body>
</html>
"""


class Handler(BaseHTTPRequestHandler):
    def log_message(self, format, *args):
        return

    def _json(self, obj, code=200):
        raw = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Content-Length", str(len(raw)))
        self.end_headers()
        self.wfile.write(raw)

    def _origin_ok(self):
        """DNS-rebinding ve baska web sitesinden gelen istekleri reddeder (Host + Origin + Sec-Fetch-Site)."""
        allowed_hosts = (f"127.0.0.1:{PORT}", f"localhost:{PORT}")
        if (self.headers.get("Host") or "").strip().lower() not in allowed_hosts:
            return False
        origin = self.headers.get("Origin")
        if origin and origin not in tuple(f"http://{h}" for h in allowed_hosts):
            return False
        site = (self.headers.get("Sec-Fetch-Site") or "").lower()
        if site and site not in ("same-origin", "none"):
            return False
        return True

    def do_GET(self):
        if not self._origin_ok():
            self.send_response(403)
            self.end_headers()
            return
        path = urlparse(self.path).path
        if path == "/":
            raw = HTML_PAGE.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
            self.send_header("Pragma", "no-cache")
            self.send_header("Expires", "0")
            self.send_header("Content-Length", str(len(raw)))
            self.end_headers()
            self.wfile.write(raw)
        elif path == "/api/state":
            self._json(get_snapshot())
        else:
            self.send_response(404)
            self.end_headers()

    def do_POST(self):
        if not self._origin_ok():
            self._json({"ok": False, "error": "İzin verilmeyen kaynak."}, 403)
            return
        parsed = urlparse(self.path)
        qs = parse_qs(parsed.query)
        if parsed.path == "/api/chart_tf":
            tf = qs.get("tf", [None])[0]
            changed = False
            with LOCK:
                STATE["chart_trade_id"] = None
                if tf in ALL_SCAN_TFS:
                    changed = tf != STATE["tf"]
                    STATE["tf"] = tf
                    persist_ui_state_locked()
            if changed:
                threading.Thread(target=quick_refresh_selected, args=(tf,), daemon=True).start()
            WS_SYNC.set()
            self._json({"ok": True})
        elif parsed.path == "/api/scan":
            tf = qs.get("tf", [None])[0]
            changed = False
            with LOCK:
                if tf in ALL_SCAN_TFS:
                    changed = tf != STATE["tf"]
                    STATE["tf"] = tf
                    persist_ui_state_locked()
            if changed:
                threading.Thread(target=quick_refresh_selected, args=(tf,), daemon=True).start()
            WS_SYNC.set()
            WAKE.set()
            self._json({"ok": True})
        elif parsed.path == "/api/select":
            pair = qs.get("pair", ["BTC/USDT"])[0]
            with LOCK:
                STATE["selected_pair"] = pair
                STATE["chart_trade_id"] = None
                persist_ui_state_locked()
            WS_SYNC.set()
            self._json({"ok": True})
        elif parsed.path == "/api/chart_trade":
            trade_id = (qs.get("id", [""])[0] or "").strip()
            with LOCK:
                if trade_id and any(h.get("id") == trade_id and h.get("strategy_engine") in ACTIVE_STRATEGY_IDS
                                    for h in STATE["history"]):
                    STATE["chart_trade_id"] = trade_id
                else:
                    STATE["chart_trade_id"] = None
            self._json({"ok": True})
        elif parsed.path == "/api/price_mode":
            mode = (qs.get("mode", ["LAST"])[0] or "LAST").upper()
            if mode in ("LAST", "MARK", "INDEX"):
                with LOCK:
                    STATE["price_mode"] = mode
                    persist_ui_state_locked()
            self._json({"ok": True})
        elif parsed.path == "/api/prefs":
            with LOCK:
                if "bell" in qs:
                    STATE["bell_enabled"] = qs["bell"][0] in ("1", "true", "True")
                if "radio" in qs:
                    STATE["radio_enabled"] = qs["radio"][0] in ("1", "true", "True")
                if "vol" in qs:
                    try:
                        STATE["radio_vol"] = max(0, min(100, int(qs["vol"][0])))
                    except Exception:
                        pass
                if "ridx" in qs:
                    try:
                        STATE["radio_idx"] = max(0, int(qs["ridx"][0]))
                    except Exception:
                        pass
                if "lev" in qs:
                    try:
                        STATE["leverage"] = max(1, min(125, int(qs["lev"][0])))
                    except Exception:
                        pass
                persist_ui_state_locked()
            self._json({"ok": True})
        elif parsed.path in ("/api/backtest", "/api/backtest_multi"):
            self._json({"ok": False, "error": "Bu Supply & Demand + Liquidity IFVG araştırma profilinde tarihsel backtest henüz uygulanmadı; performans yalnızca ileri PAPER ile ölçülür."}, 410)
        elif parsed.path == "/api/ntfy_test":
            origin = self.headers.get("Origin")
            if origin and origin not in (f"http://127.0.0.1:{PORT}", f"http://localhost:{PORT}"):
                self._json({"ok": False, "error": "İzin verilmeyen kaynak."}, 403)
                return
            ok, err = ntfy_send("PRO BOT Supply & Demand test", "Supply & Demand bildirimleri çalışıyor.", 4, ["bell"])
            self._json({"ok": ok, "error": err, "topic": ntfy_topic(), "enabled": NTFY_ENABLED})
        elif parsed.path == "/api/close_trade":
            # Baska bir web sitesinin tarayici uzerinden islem kapatmasini engelle.
            origin = self.headers.get("Origin")
            if origin and origin not in (f"http://127.0.0.1:{PORT}", f"http://localhost:{PORT}"):
                self._json({"ok": False, "error": "İzin verilmeyen kaynak."}, 403)
                return
            with LOCK:
                res = manual_close_locked(qs.get("id", [""])[0])
            if res.get("ok"):
                WS_SYNC.set()
            self._json(res)
        elif parsed.path == "/api/close_all":
            origin = self.headers.get("Origin")
            if origin and origin not in (f"http://127.0.0.1:{PORT}", f"http://localhost:{PORT}"):
                self._json({"ok": False, "error": "İzin verilmeyen kaynak."}, 403)
                return
            with LOCK:
                res = manual_close_all_locked()
            if res.get("closed"):
                WS_SYNC.set()
            self._json(res)
        elif parsed.path == "/api/clear_closed":
            with LOCK:
                STATE["closed_cleared_at_ms"] = now_ms()
                cur_hidden = set(STATE.get("closed_hidden_ids") or [])
                for idx_h, h in enumerate(STATE["history"]):
                    if h.get("status") in ("WIN", "LOSS"):
                        if not h.get("id"):
                            h["id"] = f"closed-{idx_h}-{int(h.get('closed_ts_ms') or h.get('created_ts_ms') or now_ms())}"
                        cur_hidden.add(str(h["id"]))
                STATE["closed_hidden_ids"] = list(cur_hidden)[-4000:]
                save_json_file(HISTORY_FILE, STATE["history"])
                persist_ui_state_locked()
            self._json({"ok": True, "hidden_count": len(STATE["closed_hidden_ids"])})
        elif parsed.path == "/api/reset_net_1x":
            with LOCK:
                wl_now = [h for h in STATE["history"] if h.get("strategy_engine") in ACTIVE_STRATEGY_IDS and h.get("status") in ("WIN", "LOSS")]
                STATE["net_1x_offset"] = round(
                    sum(_closed_trade_1x_pct_from_history(h)[0] for h in wl_now), 4
                )
                persist_ui_state_locked()
            self._json({"ok": True})
        else:
            self.send_response(404)
            self.end_headers()


# =====================================================================
#  NTFY TELEFON BILDIRIMI (sadece okur; islem kurallarini DEGISTIRMEZ)
# =====================================================================
NTFY_ENABLED = True
NTFY_TFS = ("1H", "4H", "1D")   # aktif PAPER stratejilerinin yeni sinyalleri bildirilir
NTFY_SERVER = "https://ntfy.sh"
NTFY_TOPIC = ""   # BOS BIRAK: konu adi ilk calismada rastgele uretilip ntfy_konu_v2.txt'ye yazilir (koda/sohbete yazma).
NTFY_TOPIC_FILE = os.path.join(BASE_DIR, "ntfy_konu_supply_demand_v3.txt")


def ntfy_topic():
    if NTFY_TOPIC.strip():
        return NTFY_TOPIC.strip()
    try:
        with open(NTFY_TOPIC_FILE, "r", encoding="utf-8-sig") as f:
            t = f.read().strip()
        if t:
            return t
    except OSError:
        pass
    t = "probot-" + base64.b32encode(os.urandom(10)).decode("ascii").lower()
    try:
        with open(NTFY_TOPIC_FILE, "w", encoding="utf-8") as f:
            f.write(t)
    except OSError as exc:
        log.warning("ntfy konu dosyasi yazilamadi: %s", exc)
    return t


def ntfy_send(title, message, priority=3, tags=None):
    """Tek bildirim gonderir. (basarili_mi, hata_metni) dondurur."""
    body = {"topic": ntfy_topic(), "title": title, "message": message,
            "priority": priority, "tags": tags or []}
    try:
        req = urllib.request.Request(NTFY_SERVER, data=json.dumps(body).encode("utf-8"),
                                     headers={"Content-Type": "application/json"}, method="POST")
        with urllib.request.urlopen(req, timeout=8) as resp:
            resp.read()
        return True, ""
    except Exception as exc:
        log.warning("ntfy bildirimi gonderilemedi: %s", exc)
        return False, str(exc)


def _ntfy_event(old, h):
    """Sadece NTFY_TFS icindeki YENI sinyaller icin bildirim; aksi halde None."""
    if old is not None or h.get("status") != "BEKLIYOR" or h.get("tf") not in NTFY_TFS:
        return None
    return (f"{h.get('strategy_id', 'SUPPLY_DEMAND')} · {h.get('side')} · {h.get('pair') or h.get('symbol')} ({h.get('tf')})",
            f"Giriş: {h.get('entry')}\nTP1: {h.get('tp1')}\nStop: {h.get('sl_orig') or h.get('sl')}",
            5, ["rotating_light"])


def ntfy_collect(seen):
    """Gecmisteki degisiklikleri bulur; seen sozlugunu gunceller."""
    with LOCK:
        snaps = [dict(h) for h in STATE["history"] if h.get("id")]
    events = []
    for h in reversed(snaps):
        cur = (h.get("status"), int(h.get("stage", 0) or 0))
        old = seen.get(h["id"])
        if old == cur:
            continue
        seen[h["id"]] = cur
        ev = _ntfy_event(old, h)
        if ev:
            events.append(ev)
    return events


def ntfy_loop(seen):
    queue = []
    while True:
        try:
            queue.extend(ntfy_collect(seen))
            del queue[:-50]
            if queue:
                ok, _ = ntfy_send(*queue[0])
                if ok:
                    queue.pop(0)
                else:
                    time.sleep(30)   # ag/limit sorunu: sirada tut, sonra tekrar dene
        except Exception:
            log.exception("ntfy dongusu")
        time.sleep(2)


def main():
    global WS_CLIENT, WS_CLIENT_BIZ, SCANNER_ACTIVATION_TS_MS
    SCANNER_ACTIVATION_TS_MS = now_ms()
    print(f"SUPPLY & DEMAND + LIQUIDITY IFVG ACTIVE PAPER oturumu etkinleşti: {SCANNER_ACTIVATION_TS_MS}")
    WS_CLIENT = SimpleOKXWebSocket(OKX_WS_URL, on_ws_message, on_ws_status)
    WS_CLIENT_BIZ = SimpleOKXWebSocket(
        OKX_WS_BIZ_URL, on_ws_message, lambda s, a: WS_SYNC.set() if s.startswith("BAĞLI") else None)

    threading.Thread(target=WS_CLIENT.run_forever, daemon=True).start()
    threading.Thread(target=WS_CLIENT_BIZ.run_forever, daemon=True).start()
    threading.Thread(target=ws_sync_loop, daemon=True).start()
    threading.Thread(target=price_loop, daemon=True).start()
    if NTFY_ENABLED:
        with LOCK:   # acilistaki mevcut kayitlar icin tekrar bildirim gonderme
            ntfy_seen = {h["id"]: (h.get("status"), int(h.get("stage", 0) or 0))
                         for h in STATE["history"] if h.get("id")}
        threading.Thread(target=ntfy_loop, args=(ntfy_seen,), daemon=True).start()
        print(f"NTFY bildirimleri acik. Telefondaki ntfy uygulamasinda su konuya abone ol: {ntfy_topic()}")
    threading.Thread(target=scanner_loop, daemon=True).start()

    srv = ThreadingHTTPServer(("127.0.0.1", PORT), Handler)
    url = f"http://127.0.0.1:{PORT}/?panel_build={PRO_BOT_BUILD}"
    print("PRO BOT SUPPLY & DEMAND + LIQUIDITY IFVG PAPER — UNVALIDATED; no exchange orders are enabled.")
    print("İki bağımsız motor ve yeni v3 kayıtları; v1/v2/v201 verilerine dokunulmaz. Yalnızca OKX public SWAP verisi kullanılır.")
    print(f"OKX SWAP Canli Panel calisiyor: {url}")
    try:
        import webbrowser
        webbrowser.open(url)
    except Exception:
        pass
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        WS_CLIENT.stop()
        WS_CLIENT_BIZ.stop()
        print("\nPanel kapatildi.")


if __name__ == "__main__":
    main()