"""OpenDART 무료 API 공시 6종 수집 + 금액/비율 안전 파서 + 네이버 폴백 (표준 라이브러리 전용).

사용:
  python dart_disclosures.py --self-test
  python dart_disclosures.py --data site/data.json --out disclosures.json [--key-file .dart_key]
보안:
  - API 키는 환경변수 OPENDART_API_KEY 또는 --key-file에서만 읽으며 로그/예외/JSON에 절대 출력하지 않는다.
  - data.krx.co.kr 자동 접속 금지.
"""
import argparse, concurrent.futures, datetime as dt, io, json, os, re, ssl, sys, time, urllib.error, urllib.parse, urllib.request, zipfile
from xml.etree import ElementTree as ET

KST = dt.timezone(dt.timedelta(hours=9))
UA = "sector-radar-dart/1.0 (+https://github.com/xxxxxxxxxx111111112/sector-radar)"
MAX_ZIP_BYTES = 10 * 1024 * 1024
MAX_XML_UNZIPPED = 20 * 1024 * 1024

# 6대 핵심 공시 이벤트 (중립 사실 분류, 호재/악재 라벨 금지)
EVENT_RULES = [
    ("contract", "공급계약", re.compile(r"단일판매[·ㆍ・,\s/]*공급계약")),
    ("capex", "시설투자", re.compile(r"신규\s*시설\s*투자")),
    ("buyback", "자사주", re.compile(r"자기주식\s*(취득|소각|신탁계약)")),
    ("prelim", "잠정실적", re.compile(r"영업\s*\(?잠정\)?\s*실적")),
    ("rights", "유상증자", re.compile(r"유상증자\s*결정")),
    ("cb", "CB·BW", re.compile(r"(전환사채|신주인수권부사채)권?\s*발행\s*결정")),
]
RE_CORR = re.compile(r"^\s*\[기재정정\]|정정")
RE_CANCEL = re.compile(r"철회|해지|취소|중단")
RE_DOCTYPE = re.compile(br"<!(?:DOCTYPE|ENTITY)", re.I)


def redact_key(text, key):
    if not text:
        return ""
    s = str(text)
    if key:
        s = s.replace(key, "[REDACTED_KEY]")
    s = re.sub(r"crtfc_key=[^&\s\"']+", "crtfc_key=[REDACTED_KEY]", s)
    return s


def load_key(key_file=None):
    k = os.environ.get("OPENDART_API_KEY", "").strip()
    if k:
        return k
    if key_file and os.path.isfile(key_file):
        with open(key_file, "r", encoding="utf-8") as f:
            k = f.read().strip()
        if k:
            return k
    return ""


def classify_title(title):
    t = (title or "").strip()
    for code, label, pat in EVENT_RULES:
        if pat.search(t):
            return {
                "kind": code,
                "label": label,
                "corrected": bool(RE_CORR.search(t)),
                "canceled": bool(RE_CANCEL.search(t)),
            }
    return None


def safe_extract_xml_texts(zip_bytes):
    """ZIP 경로이탈·압축폭탄·XXE/DTD를 차단하고 XML/HTML 텍스트를 안전 추출."""
    if len(zip_bytes) > MAX_ZIP_BYTES:
        raise ValueError("ZIP 크기 한도 초과")
    texts = []
    total = 0
    with zipfile.ZipFile(io.BytesIO(zip_bytes)) as zf:
        for info in zf.infolist():
            name = info.filename
            if name.startswith("/") or name.startswith("\\") or ".." in name.replace("\\", "/").split("/"):
                raise ValueError(f"안전하지 않은 ZIP 경로: {name}")
            if info.file_size > MAX_XML_UNZIPPED:
                raise ValueError("압축 해제 크기 한도 초과")
            total += info.file_size
            if total > MAX_XML_UNZIPPED:
                raise ValueError("총 압축 해제 크기 한도 초과")
            if not name.lower().endswith((".xml", ".html", ".htm", ".txt")):
                continue
            raw = zf.read(info)
            if RE_DOCTYPE.search(raw[:4096]):
                raise ValueError("DOCTYPE/ENTITY 차단")
            for enc in ("utf-8", "cp949", "euc-kr"):
                try:
                    texts.append(raw.decode(enc))
                    break
                except UnicodeDecodeError:
                    continue
    return texts


def _num_from_str(s):
    m = re.search(r"([0-9][0-9,]{0,18}(?:\.[0-9]+)?)", s or "")
    if not m:
        return None
    try:
        return float(m.group(1).replace(",", ""))
    except ValueError:
        return None


def parse_event_metrics(kind, xml_texts):
    """신규시설투자/단일판매공급계약 원문에서 금액(억원)·비율(%) 보수 추출. 불확실하면 None."""
    if kind not in ("capex", "contract") or not xml_texts:
        return {}
    blob = "\n".join(xml_texts)
    # 태그 제거 후 공백 정리
    plain = re.sub(r"<[^>]+>", " ", blob)
    plain = re.sub(r"\s+", " ", plain)
    out = {}
    if kind == "capex":
        # 투자금액(원) 및 자기자본대비(%)
        m_amt = re.search(r"투자금액\s*\(?\s*원\s*\)?\s*[:：]?\s*([0-9,]{7,20})", plain)
        if m_amt:
            v = _num_from_str(m_amt.group(1))
            if v and v >= 1e7:
                out["amtEok"] = round(v / 1e8, 1)
        m_rat = re.search(r"자기자본\s*대비\s*\(?\s*%\s*\)?\s*[:：]?\s*([0-9]+(?:\.[0-9]+)?)", plain)
        if m_rat:
            v = _num_from_str(m_rat.group(1))
            if v is not None and 0 < v <= 500:
                out["ratioPct"] = round(v, 2)
                out["ratioBase"] = "자기자본"
    elif kind == "contract":
        m_amt = re.search(r"계약금액\s*\(?\s*원\s*\)?\s*[:：]?\s*([0-9,]{7,20})", plain)
        if m_amt:
            v = _num_from_str(m_amt.group(1))
            if v and v >= 1e7:
                out["amtEok"] = round(v / 1e8, 1)
        m_rat = re.search(r"매출액\s*대비\s*\(?\s*%\s*\)?\s*[:：]?\s*([0-9]+(?:\.[0-9]+)?)", plain)
        if m_rat:
            v = _num_from_str(m_rat.group(1))
            if v is not None and 0 < v <= 500:
                out["ratioPct"] = round(v, 2)
                out["ratioBase"] = "매출액"
    return out


def fetch_opendart_list(key, bgn_de, end_de, pblntf_ty, max_pages=12):
    rows = []
    status_seen = "000"
    for page in range(1, max_pages + 1):
        params = urllib.parse.urlencode({
            "crtfc_key": key,
            "bgn_de": bgn_de,
            "end_de": end_de,
            "pblntf_ty": pblntf_ty,
            "page_no": str(page),
            "page_count": "100",
        })
        url = f"https://opendart.fss.or.kr/api/list.json?{params}"
        req = urllib.request.Request(url, headers={"User-Agent": UA})
        try:
            with urllib.request.urlopen(req, timeout=20) as resp:
                data = json.loads(resp.read().decode("utf-8"))
        except Exception as e:
            raise RuntimeError(redact_key(f"OpenDART list 오류: {e}", key)) from None
        st = str(data.get("status", ""))
        status_seen = st
        if st == "013":  # 조회된 데이터 없음
            break
        if st in ("010", "011", "012", "020", "800", "900"):
            msg = redact_key(data.get("message", ""), key)
            raise RuntimeError(f"OpenDART 응답 오류 status={st} ({msg})")
        if st != "000":
            break
        lst = data.get("list") or []
        rows.extend(lst)
        total_page = int(data.get("total_page") or 1)
        if page >= total_page:
            break
        time.sleep(0.15)
    return rows, status_seen


def fetch_opendart_doc_metrics(key, rcept_no, kind):
    params = urllib.parse.urlencode({"crtfc_key": key, "rcept_no": rcept_no})
    url = f"https://opendart.fss.or.kr/api/document.xml?{params}"
    req = urllib.request.Request(url, headers={"User-Agent": UA})
    try:
        with urllib.request.urlopen(req, timeout=25) as resp:
            raw = resp.read(MAX_ZIP_BYTES + 1)
        if len(raw) > MAX_ZIP_BYTES or not raw.startswith(b"PK"):
            return {}
        texts = safe_extract_xml_texts(raw)
        return parse_event_metrics(kind, texts)
    except Exception:
        return {}


def _fetch_naver_one(code, cutoff):
    url = f"https://m.stock.naver.com/api/stock/{urllib.parse.quote(code)}/disclosure?pageSize=20&page=1"
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0", "Referer": "https://m.stock.naver.com/"})
    try:
        with urllib.request.urlopen(req, timeout=12) as resp:
            items = json.loads(resp.read().decode("utf-8"))
    except Exception:
        return code, []
    if not isinstance(items, list):
        return code, []
    evs = []
    for it in items:
        d = str(it.get("datetime") or it.get("date") or "")[:10].replace(".", "-")
        if len(d) == 8 and d.isdigit():
            d = f"{d[:4]}-{d[4:6]}-{d[6:8]}"
        if d and d < cutoff:
            continue
        title = str(it.get("title") or "").strip()
        cl = classify_title(title)
        if not cl:
            continue
        evs.append({
            "d": d,
            "k": cl["kind"],
            "l": cl["label"],
            "t": title[:90],
            "corr": cl["corrected"],
            "canc": cl["canceled"],
            "u": f"https://m.stock.naver.com/domestic/stock/{code}/notice",
        })
    return code, evs[:6]


def fetch_naver_fallback(codes, days=90, limit_codes=220, workers=6):
    """OPENDART_API_KEY가 없을 때 화면 주요 기업 전체(후보·주도·종가·급등) 네이버 공시 자동 수집."""
    cutoff = (dt.datetime.now(KST).date() - dt.timedelta(days=days)).strftime("%Y-%m-%d")
    ordered = []
    seen = set()
    for c in codes:
        sc = str(c or "").strip()
        if sc and sc not in seen:
            seen.add(sc)
            ordered.append(sc)
            if len(ordered) >= limit_codes:
                break
    by_code = {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, min(workers, 8))) as ex:
        for code, evs in ex.map(lambda c: _fetch_naver_one(c, cutoff), ordered):
            if evs:
                by_code[code] = evs
    return by_code, len(ordered)


def collect_priority_codes(d):
    """data.json에서 화면 노출 우선순위 순으로 종목 코드를 중복 없이 수집."""
    out = []
    seen = set()
    def add(code):
        sc = str(code or "").strip()
        if sc and sc not in seen:
            seen.add(sc)
            out.append(sc)
    for c in (d.get("picks") or []):
        add(c if isinstance(c, str) else (c.get("code") if isinstance(c, dict) else ""))
    for c in (d.get("alternates") or []):
        add(c if isinstance(c, str) else (c.get("code") if isinstance(c, dict) else ""))
    for r in ((d.get("rotation") or {}).get("rows") or []):
        if isinstance(r, dict):
            add(r.get("code"))
    for s in (d.get("stocks") or []):
        if isinstance(s, dict):
            add(s.get("code"))
    b = d.get("board") or {}
    for k in ("close", "limit", "touch", "vol", "dry"):
        for item in (b.get(k) or []):
            if isinstance(item, str):
                add(item)
            elif isinstance(item, list) and item:
                add(item[0])
            elif isinstance(item, dict):
                add(item.get("code"))
    for r in (((d.get("market") or {}).get("universe") or {}).get("rows") or []):
        if isinstance(r, list) and r:
            add(r[0])
    return out


def build_disclosures(universe_codes, key="", days=90, max_doc_parse=25, fallback_codes=None):
    now = dt.datetime.now(KST)
    end_de = now.strftime("%Y%m%d")
    bgn_de = (now.date() - dt.timedelta(days=days)).strftime("%Y%m%d")
    doc_cutoff = (now.date() - dt.timedelta(days=30)).strftime("%Y%m%d")
    uni = set(universe_codes)
    by_code = {}
    mode = "naver_fallback"
    note = ""
    if key:
        try:
            all_rows = []
            for ty in ("I", "B"):
                r, _ = fetch_opendart_list(key, bgn_de, end_de, ty, max_pages=20)
                all_rows.extend(r)
            mode = "opendart"
            parsed_docs = 0
            seen_rcp = set()
            for r in all_rows:
                sc = str(r.get("stock_code") or "").strip()
                if sc not in uni:
                    continue
                rcp = str(r.get("rcept_no") or "").strip()
                if not rcp or rcp in seen_rcp:
                    continue
                title = str(r.get("report_nm") or "").strip()
                cl = classify_title(title)
                if not cl:
                    continue
                seen_rcp.add(rcp)
                rd = str(r.get("rcept_dt") or "")
                d_fmt = f"{rd[:4]}-{rd[4:6]}-{rd[6:8]}" if len(rd) == 8 else rd
                ev = {
                    "d": d_fmt,
                    "k": cl["kind"],
                    "l": cl["label"],
                    "t": title[:90],
                    "corr": cl["corrected"],
                    "canc": cl["canceled"],
                    "rcp": rcp,
                    "u": f"https://dart.fss.or.kr/dsaf001/main.do?rcpNo={rcp}",
                }
                if cl["kind"] in ("capex", "contract") and rd >= doc_cutoff and parsed_docs < max_doc_parse:
                    metrics = fetch_opendart_doc_metrics(key, rcp, cl["kind"])
                    if metrics:
                        ev.update(metrics)
                    parsed_docs += 1
                    time.sleep(0.12)
                by_code.setdefault(sc, []).append(ev)
            for sc in list(by_code):
                by_code[sc].sort(key=lambda x: x["d"], reverse=True)
                by_code[sc] = by_code[sc][:8]
        except Exception as e:
            note = redact_key(str(e), key)
            mode = "naver_fallback"
            by_code, scanned = fetch_naver_fallback(fallback_codes or sorted(uni), days=days)
            note = f"{note} (주요 {scanned}개 종목 네이버 공시 자동 수집 전환)"
    else:
        by_code, scanned = fetch_naver_fallback(fallback_codes or sorted(uni), days=days)
        note = f"무키 자동 모드: 화면 주요 {scanned}개 종목의 최근 {days}일 6대 공시를 네이버 공개 API로 수집했습니다. OPENDART_API_KEY 등록 시 전체 상장사·금액 원문 파싱으로 자동 확장됩니다."

    counts = {}
    for evs in by_code.values():
        for ev in evs:
            counts[ev["k"]] = counts.get(ev["k"], 0) + 1
    return {
        "schemaVersion": 1,
        "asOf": now.strftime("%Y-%m-%d"),
        "fetchedAtKst": now.strftime("%Y-%m-%d %H:%M:%S"),
        "windowDays": days,
        "mode": mode,
        "source": "금융감독원 OpenDART" if mode == "opendart" else "네이버 증권 공시(폴백)",
        "sourceUrl": "https://opendart.fss.or.kr/" if mode == "opendart" else "https://m.stock.naver.com/",
        "note": note,
        "stocksWithEvents": len(by_code),
        "counts": counts,
        "byCode": by_code,
    }


def self_test():
    # 1. 키 마스킹
    fake_key = "ABCDEF1234567890ABCDEF1234567890ABCDEF12"
    masked = redact_key(f"https://opendart.fss.or.kr/api/list.json?crtfc_key={fake_key}&x=1", fake_key)
    assert fake_key not in masked and "[REDACTED_KEY]" in masked
    # 2. 6종 분류 + 정정/철회
    c1 = classify_title("[기재정정]단일판매ㆍ공급계약체결")
    assert c1["kind"] == "contract" and c1["corrected"] and not c1["canceled"]
    c2 = classify_title("신규시설투자등(철회)")
    assert c2["kind"] == "capex" and c2["canceled"]
    assert classify_title("자기주식취득결정")["kind"] == "buyback"
    assert classify_title("연결재무제표기준영업(잠정)실적(공정공시)")["kind"] == "prelim"
    assert classify_title("유상증자 결정")["kind"] == "rights"
    assert classify_title("전환사채권발행결정")["kind"] == "cb"
    assert classify_title("임원ㆍ주요주주특정증권등소유상황보고서") is None
    # 3. 안전 ZIP + 금액/비율 파싱
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w") as zf:
        zf.writestr("doc.xml", "<doc><td>투자금액(원)</td><td>50,000,000,000</td><td>자기자본 대비(%)</td><td>12.34</td></doc>")
    txts = safe_extract_xml_texts(buf.getvalue())
    m = parse_event_metrics("capex", txts)
    assert m["amtEok"] == 500.0 and m["ratioPct"] == 12.34 and m["ratioBase"] == "자기자본"
    # 4. 경로 이탈 & XXE 차단
    bad_path = io.BytesIO()
    with zipfile.ZipFile(bad_path, "w") as zf:
        zf.writestr("../evil.xml", "<a/>")
    try:
        safe_extract_xml_texts(bad_path.getvalue())
        raise AssertionError("경로 이탈 미차단")
    except ValueError:
        pass
    bad_xxe = io.BytesIO()
    with zipfile.ZipFile(bad_xxe, "w") as zf:
        zf.writestr("x.xml", "<!DOCTYPE foo [<!ENTITY xxe SYSTEM 'file:///etc/passwd'>]><a/>")
    try:
        safe_extract_xml_texts(bad_xxe.getvalue())
        raise AssertionError("XXE 미차단")
    except ValueError:
        pass
    print("dart_disclosures self-test OK (5 checks passed)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--verify-key", action="store_true")
    ap.add_argument("--data", help="site/data.json 경로")
    ap.add_argument("--out", help="출력 disclosures.json 경로")
    ap.add_argument("--key-file", help="로컬 키 파일 경로")
    ap.add_argument("--days", type=int, default=90)
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return
    key = load_key(args.key_file)
    if args.verify_key:
        if not key:
            print("NO_KEY", file=sys.stderr)
            sys.exit(2)
        today = dt.datetime.now(KST).strftime("%Y%m%d")
        week_ago = (dt.datetime.now(KST).date() - dt.timedelta(days=7)).strftime("%Y%m%d")
        rows, st = fetch_opendart_list(key, week_ago, today, "I", max_pages=1)
        print(f"OPENDART_VERIFY_OK status={st} sample_rows={len(rows)}")
        return
    with open(args.data, "r", encoding="utf-8") as f:
        d = json.load(f)
    uni_codes = [r[0] for r in d["market"]["universe"]["rows"]]
    prio_codes = collect_priority_codes(d)
    res = build_disclosures(uni_codes, key=key, days=args.days, fallback_codes=prio_codes)
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(res, f, ensure_ascii=False, separators=(",", ":"))
    print(f"wrote {args.out}: mode={res['mode']} stocks={res['stocksWithEvents']} counts={res['counts']} bytes={os.path.getsize(args.out)}")


if __name__ == "__main__":
    main()
