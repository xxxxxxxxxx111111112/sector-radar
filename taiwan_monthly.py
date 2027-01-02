"""대만 공식 월별 매출(TWSE + TPEx 개방 API 2건) 수집 및 월별 아카이브.

- 출처: 대만 정부 개방 데이터 라이선스 (TWSE openapi t187ap05_L, TPEx openapi mopsfin_t187ap05_O)
- Python 3.13 인증서 대응: 인증서 검증을 끄지 않고, 해당 두 대만 거래소 호스트에서만 VERIFY_X509_STRICT 해제.
- 동일 비교 가능 기업군(당월>0 & 전년동월>0) 기준 합산 YoY, 중앙값 YoY, YoY 증가 기업 수/유효 기업 수 산출.
"""
import argparse, datetime as dt, json, os, ssl, statistics, urllib.request

KST = dt.timezone(dt.timedelta(hours=9))
UA = "sector-radar-tw/1.0 (+https://github.com/xxxxxxxxxx111111112/sector-radar)"
URLS = {
    "TWSE": "https://openapi.twse.com.tw/v1/opendata/t187ap05_L",
    "TPEx": "https://www.tpex.org.tw/openapi/v1/mopsfin_t187ap05_O",
}

# 거래소 공식 산업 분류 중 한국 주도업종과 직접 연결되는 6개 핵심 IT/전자 업종
CORE_INDUSTRIES = [
    ("반도체업", "반도체", {"半導體業"}),
    ("전자부품업", "전자부품·PCB", {"電子零組件業"}),
    ("컴퓨터·주변기기", "서버·컴퓨터", {"電腦及週邊設備業"}),
    ("광전자업", "광전자·디스플레이", {"光電業"}),
    ("통신네트워크", "통신·네트워크", {"通信網路業"}),
    ("기타전자업", "기타전자·EMS", {"其他電子業"}),
]

# 대표 대형 10사 (공식 종목코드 기준)
KEY_COMPANIES = [
    ("2330", "TSMC", "파운드리"),
    ("2303", "UMC", "파운드리"),
    ("3711", "ASE", "OSAT 후공정"),
    ("2454", "MediaTek", "IC 설계"),
    ("2317", "Hon Hai(폭스콘)", "AI 서버·EMS"),
    ("2382", "Quanta", "AI 서버"),
    ("2308", "Delta Elec", "전력·냉각"),
    ("3037", "Unimicron", "기판·PCB"),
    ("3034", "Novatek", "디스플레이 IC"),
    ("2327", "Yageo", "MLCC·수동부품"),
]


def _tw_ssl_ctx():
    ctx = ssl.create_default_context()
    # Python 3.13 OpenSSL 3.x의 VERIFY_X509_STRICT만 해제(호스트명·신뢰 루트 검증은 그대로 유지)
    if hasattr(ssl, "VERIFY_X509_STRICT"):
        ctx.verify_flags &= ~ssl.VERIFY_X509_STRICT
    return ctx


def roc_ym_to_iso(s):
    s = str(s or "").strip()
    if len(s) == 5 and s.isdigit():
        return f"{int(s[:3]) + 1911:04d}-{int(s[3:]):02d}"
    if len(s) == 6 and s.isdigit():
        return f"{int(s[:4]):04d}-{int(s[4:]):02d}"
    return s


def _to_float(v):
    s = str(v or "").strip().replace(",", "")
    if not s or s in ("-", "N/A", "null"):
        return None
    try:
        return float(s)
    except ValueError:
        return None


def fetch_tw_json(url):
    req = urllib.request.Request(url, headers={"User-Agent": UA, "Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=30, context=_tw_ssl_ctx()) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    if not isinstance(data, list) or len(data) < 50:
        raise ValueError(f"예상치 못한 응답 행수: {len(data) if isinstance(data, list) else type(data)}")
    return data


def normalize_row(r, mkt):
    code = str(r.get("公司代號") or "").strip()
    name = str(r.get("公司名稱") or "").strip()
    ind = str(r.get("產業別") or "").strip()
    ym = roc_ym_to_iso(r.get("資料年月"))
    cur = _to_float(r.get("營業收入-當月營收"))
    prev_m = _to_float(r.get("營業收入-上月營收"))
    prev_y = _to_float(r.get("營業收入-去年當月營收"))
    return {
        "mkt": mkt,
        "code": code,
        "name": name,
        "ind": ind,
        "ym": ym,
        "cur": cur,
        "prevM": prev_m,
        "prevY": prev_y,
    }


def summarize_taiwan(rows):
    months = {}
    for r in rows:
        if r["ym"]:
            months[r["ym"]] = months.get(r["ym"], 0) + 1
    report_month = max(months, key=months.get) if months else ""
    active = [r for r in rows if r["ym"] == report_month]

    sectors = []
    for raw_key, ko_name, zh_set in CORE_INDUSTRIES:
        sub = [r for r in active if r["ind"] in zh_set and r["cur"] is not None and r["prevY"] is not None and r["cur"] > 0 and r["prevY"] > 0]
        if not sub:
            continue
        sum_cur = sum(r["cur"] for r in sub)
        sum_py = sum(r["prevY"] for r in sub)
        agg_yoy = round((sum_cur / sum_py - 1) * 100, 1)
        yoys = [(r["cur"] / r["prevY"] - 1) * 100 for r in sub]
        med_yoy = round(statistics.median(yoys), 1)
        up_cnt = sum(1 for y in yoys if y > 0)
        # 동일 비교군 MoM
        sub_m = [r for r in sub if r["prevM"] is not None and r["prevM"] > 0]
        agg_mom = round((sum(r["cur"] for r in sub_m) / sum(r["prevM"] for r in sub_m) - 1) * 100, 1) if sub_m else None
        sectors.append({
            "name": ko_name,
            "n": len(sub),
            "up": up_cnt,
            "yoy": agg_yoy,
            "medYoy": med_yoy,
            "mom": agg_mom,
        })

    by_code = {r["code"]: r for r in active}
    companies = []
    for code, label, role in KEY_COMPANIES:
        r = by_code.get(code)
        if not r or not r["cur"]:
            continue
        yoy = round((r["cur"] / r["prevY"] - 1) * 100, 1) if r["prevY"] and r["prevY"] > 0 else None
        mom = round((r["cur"] / r["prevM"] - 1) * 100, 1) if r["prevM"] and r["prevM"] > 0 else None
        companies.append({
            "code": code,
            "name": label,
            "role": role,
            "revMnTwd": round(r["cur"] / 1000.0, 1),  # 천 TWD -> 백만 TWD
            "yoy": yoy,
            "mom": mom,
        })

    now = dt.datetime.now(KST)
    return {
        "schemaVersion": 1,
        "reportMonth": report_month,
        "fetchedAtKst": now.strftime("%Y-%m-%d %H:%M:%S"),
        "unit": "백만 TWD",
        "totalCompanies": len(active),
        "sources": [
            {"name": "TWSE OpenAPI 월별 매출", "url": "https://data.gov.tw/dataset/18420"},
            {"name": "TPEx OpenAPI 월별 매출", "url": "https://data.gov.tw/dataset/56510"},
        ],
        "note": "대만 상장(TWSE)·장외(TPEx) 공식 개방 데이터. 전년동월과 당월 매출이 모두 0보다 큰 동일 기업군 합산 YoY와 중앙값 YoY를 함께 표시합니다. 합계와 중앙값 차이가 크면 대형주 쏠림을 뜻합니다.",
        "sectors": sectors,
        "companies": companies,
    }


def save_with_archive(summary, out_path, archive_dir=None):
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(summary, f, ensure_ascii=False, separators=(",", ":"))
    if archive_dir and summary.get("reportMonth"):
        os.makedirs(archive_dir, exist_ok=True)
        arch = os.path.join(archive_dir, f"taiwan_{summary['reportMonth']}.json")
        with open(arch, "w", encoding="utf-8") as f:
            json.dump(summary, f, ensure_ascii=False, indent=2)
        return arch
    return None


def self_test():
    assert roc_ym_to_iso("11511") == "2026-11"
    assert roc_ym_to_iso("11601") == "2027-01"
    mock = [
        {"mkt": "TWSE", "code": "2330", "name": "TSMC", "ind": "半導體業", "ym": "2026-11", "cur": 100000.0, "prevM": 105000.0, "prevY": 60000.0},
        {"mkt": "TWSE", "code": "2303", "name": "UMC", "ind": "半導體業", "ym": "2026-11", "cur": 10000.0, "prevM": 10000.0, "prevY": 10000.0},
    ]
    s = summarize_taiwan(mock)
    assert s["reportMonth"] == "2026-11"
    assert s["sectors"][0]["n"] == 2 and s["sectors"][0]["up"] == 1
    assert abs(s["sectors"][0]["yoy"] - 57.1) < 0.2
    print("taiwan_monthly self-test OK")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--out", help="taiwan-monthly.json 경로")
    ap.add_argument("--archive-dir", help="월별 아카이브 디렉터리")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return
    rows = []
    for mkt, url in URLS.items():
        raw = fetch_tw_json(url)
        rows.extend(normalize_row(r, mkt) for r in raw)
    summary = summarize_taiwan(rows)
    arch = save_with_archive(summary, args.out, args.archive_dir)
    print(f"TW monthly OK: reportMonth={summary['reportMonth']} total={summary['totalCompanies']} sectors={len(summary['sectors'])} companies={len(summary['companies'])} bytes={os.path.getsize(args.out)} arch={arch}")


if __name__ == "__main__":
    main()
