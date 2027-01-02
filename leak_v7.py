"""7판 공개 배포 보안·스키마·용량 게이트 (`leak_v7.py`).

CI(.github/workflows/update.yml)에서 기존 tests/leak.py와 함께 실행해,
신규 분리 JSON(links.json, disclosures.json, taiwan-monthly.json, calendar.json, snapshots/*.json)의
허용 스키마, 금지 문자열(API키/로컬경로/회원자료/이메일/FnGuide 수치), 파일 크기 예산을 검사한다.
"""
import argparse, gzip, json, os, re, sys

FORBIDDEN_PATTERNS = [
    ("local_path", re.compile(r"[A-Za-z]:\\Users\\|rotation\\tarin|tarin/members", re.I)),
    ("email", re.compile(r"[A-Za-z0-9._%+-]+@(?!users\.noreply\.github\.com)[A-Za-z0-9.-]+\.[A-Za-z]{2,}")),
    ("dart_key_param", re.compile(r"crtfc_key=[A-Za-z0-9]{20,}")),
    ("secret_key_hex40", re.compile(r"(?:OPENDART_API_KEY|dart_key)['\"\s:=]+[A-Za-z0-9]{30,}", re.I)),
    ("krx_data_host", re.compile(r"data\.krx\.co\.kr", re.I)),
    ("member_url", re.compile(r"streamlit\.app|mybox\.naver\.com|naver\.me/", re.I)),
]

BUDGET_BYTES = {
    "links.json": 40_000,
    "disclosures.json": 250_000,
    "taiwan-monthly.json": 50_000,
    "calendar.json": 35_000,
}

ALLOWED_TOP_KEYS = {
    "links.json": {"v", "checked", "groups", "sectors", "macro"},
    "disclosures.json": {"schemaVersion", "asOf", "fetchedAtKst", "windowDays", "mode", "source", "sourceUrl", "note", "stocksWithEvents", "counts", "byCode"},
    "taiwan-monthly.json": {"schemaVersion", "reportMonth", "fetchedAtKst", "unit", "totalCompanies", "sources", "note", "sectors", "companies"},
    "calendar.json": {"schemaVersion", "asOf", "horizonDays", "generatedAtKst", "note", "events"},
}

FORBIDDEN_KEYS_DEEP = {"targetPrice", "eps", "per", "pbr", "reportTitle", "broker", "osc5d", "memberOnly"}


def walk_keys(obj, path=""):
    if isinstance(obj, dict):
        for k, v in obj.items():
            yield k, f"{path}.{k}"
            yield from walk_keys(v, f"{path}.{k}")
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            yield from walk_keys(v, f"{path}[{i}]")


def check_site_dir(site_dir):
    errs = []
    # 1. data.json gzip budget (6판/7판 <= 430KB)
    dj = os.path.join(site_dir, "data.json")
    if os.path.isfile(dj):
        raw = open(dj, "rb").read()
        gz_sz = len(gzip.compress(raw, compresslevel=9))
        if gz_sz > 440_000:
            errs.append(f"data.json gzip 초과: {gz_sz} B > 440,000 B")
        txt = raw.decode("utf-8", errors="ignore")
        for pname, pat in FORBIDDEN_PATTERNS:
            if pat.search(txt):
                errs.append(f"data.json 금지 패턴 감지: {pname}")
    # 2. 분리 JSON 파일 검사
    for fname, max_b in BUDGET_BYTES.items():
        p = os.path.join(site_dir, fname)
        if not os.path.isfile(p):
            continue
        raw = open(p, "rb").read()
        if len(raw) > max_b:
            errs.append(f"{fname} 용량 초과: {len(raw)} B > {max_b} B")
        txt = raw.decode("utf-8")
        for pname, pat in FORBIDDEN_PATTERNS:
            if pat.search(txt):
                errs.append(f"{fname} 금지 패턴 감지: {pname}")
        obj = json.loads(txt)
        extra = set(obj.keys()) - ALLOWED_TOP_KEYS[fname]
        if extra:
            errs.append(f"{fname} 미허용 최상위 키: {sorted(extra)}")
        for k, kpath in walk_keys(obj):
            if k in FORBIDDEN_KEYS_DEEP:
                errs.append(f"{fname} 금지 키 발견: {kpath}")
    return errs


def self_test():
    import tempfile
    with tempfile.TemporaryDirectory() as td:
        with open(os.path.join(td, "calendar.json"), "w", encoding="utf-8") as f:
            json.dump({"schemaVersion": 1, "asOf": "2027-01-02", "horizonDays": 14, "generatedAtKst": "2027-01-02", "note": "", "events": []}, f)
        assert check_site_dir(td) == []
        with open(os.path.join(td, "disclosures.json"), "w", encoding="utf-8") as f:
            json.dump({"schemaVersion": 1, "asOf": "2027-01-02", "fetchedAtKst": "", "windowDays": 90, "mode": "opendart", "source": "", "sourceUrl": "", "note": "crtfc_key=" + "0" * 30, "stocksWithEvents": 0, "counts": {}, "byCode": {}}, f)
        errs = check_site_dir(td)
        assert any("dart_key_param" in e for e in errs), errs
    print("leak_v7 self-test OK")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--site", help="공개 site 디렉터리 경로")
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return
    errs = check_site_dir(args.site)
    if errs:
        for e in errs:
            print("LEAK_V7_FAIL:", e, file=sys.stderr)
        sys.exit(1)
    print(f"LEAK_V7_OK: {args.site}")


if __name__ == "__main__":
    main()
