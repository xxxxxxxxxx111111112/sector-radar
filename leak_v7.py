"""7판 공개 배포 게이트: 올릴 폴더에 있는 파일 전부를 본다. 예약 실행(update.yml)이 업로드 직전에 부른다.

사용: python leak_v7.py --site site

- 파일 목록: 꼭 있어야 할 9개가 모두 있고, 허용한 13개 밖의 파일·폴더·링크나 빈 파일이 없어야 한다(워크플로는 폴더를 통째로 올린다)
- 내용: 글로 된 파일의 원문, 그리고 JSON에서 이름과 글을 풀어낸 값에 금지한 꼴(로컬 경로, 메일, 키, 회원 자료 주소)이 없어야 한다
- JSON: 겹친 이름과 NaN이 없고, 보조 파일의 맨 위 항목이 약속과 같아야 한다
- 용량: data.json은 gzip 9단계로 430,000바이트 이하, 보조 파일은 파일마다 정한 한도 이하
"""
import argparse, gzip, json, os, re, sys

REQUIRED = ("data.json", "index.html", "version.json", "404.html", "manifest.webmanifest", "icon.svg", "icon-180.png", "icon-192.png", "icon-512.png")
GZIP_LIMIT = 430_000
BUDGET_BYTES = {"links.json": 40_000, "disclosures.json": 250_000, "taiwan-monthly.json": 50_000, "calendar.json": 35_000}      # 받지 못한 날에는 없을 수 있는 보조 파일
ALLOWED = set(REQUIRED) | set(BUDGET_BYTES)
ALLOWED_TOP_KEYS = {
    "links.json": {"v", "checked", "groups", "sectors", "macro"},
    "disclosures.json": {"schemaVersion", "asOf", "fetchedAtKst", "windowDays", "mode", "source", "sourceUrl", "note", "stocksWithEvents", "counts", "byCode"},
    "taiwan-monthly.json": {"schemaVersion", "reportMonth", "fetchedAtKst", "unit", "totalCompanies", "sources", "note", "sectors", "companies"},
    "calendar.json": {"schemaVersion", "asOf", "horizonDays", "generatedAtKst", "note", "events"},
    "version.json": {"generatedAtKst", "tradeDay", "stamp", "app"},
    "manifest.webmanifest": {"name", "short_name", "description", "lang", "start_url", "scope", "display", "background_color", "theme_color", "icons"},
}
FORBIDDEN_PATTERNS = [
    ("local_path", re.compile(r"[A-Za-z]:[\\/]+Users[\\/]|rotation[\\/]+tarin|tarin[\\/]+members", re.I)),
    ("email", re.compile(r"[A-Za-z0-9._%+-]+@(?!users\.noreply\.github\.com)[A-Za-z0-9.-]+\.[A-Za-z]{2,}")),
    ("dart_key_param", re.compile(r"crtfc_key=[A-Za-z0-9]{20,}")),
    ("secret_key_hex40", re.compile(r"(?:OPENDART_API_KEY|dart_key)['\"\s:=]+[A-Za-z0-9]{30,}", re.I)),
    ("krx_data_host", re.compile(r"data\.krx\.co\.kr", re.I)),
    ("member_url", re.compile(r"streamlit\.app|mybox\.naver\.com|naver\.me/", re.I)),
]
# 어느 깊이에도 없어야 하는 이름. 대소문자를 가리지 않는다
FORBIDDEN_KEYS_DEEP = {"targetprice", "eps", "per", "pbr", "reporttitle", "broker", "osc5d", "gaugemarks", "memberonly", "crtfc_key", "apikey", "api_key", "password", "secret", "token"}


def strict_json(text):
    """겹친 이름이나 NaN이 있으면 ValueError. 기본 해석기는 앞의 값을 말없이 버리지만 파일에는 그대로 남아 올라간다."""
    def once(pairs):
        d = dict(pairs)
        if len(d) != len(pairs):
            raise ValueError("같은 이름의 칸이 두 번 있음")
        return d

    def number(x):
        raise ValueError("JSON에 없는 수 " + x)
    return json.loads(text, object_pairs_hook=once, parse_constant=number)


def walk(obj, path=""):
    """(자리, 이름, 글)을 차례로 낸다. 글이 딸린 이름은 '이름=글'로 붙여, 이름과 값으로 나뉘어 적힌 키도 잡는다."""
    if isinstance(obj, dict):
        for k, v in obj.items():
            at = "{}.{}".format(path, k)
            yield at, k, k + "=" + v if isinstance(v, str) else k
            yield from walk(v, at)
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            yield from walk(v, "{}[{}]".format(path, i))
    elif isinstance(obj, str):
        yield path, None, obj


def hits(text):
    return [n for n, p in FORBIDDEN_PATTERNS if p.search(text)]


def check_json(name, text):
    try:
        obj = strict_json(text)
    except ValueError as ex:
        return ["{} JSON 오류: {}".format(name, str(ex)[:80])]
    if not isinstance(obj, dict):
        return ["{} 맨 위가 묶음이 아님".format(name)]
    errs = []
    extra = set(obj) - ALLOWED_TOP_KEYS.get(name, set(obj))
    if extra:
        errs.append("{} 미허용 최상위 키 {}개".format(name, len(extra)))
    for at, key, s in walk(obj):
        if key is not None and key.lower() in FORBIDDEN_KEYS_DEEP:
            errs.append("{} 금지 키 발견: {}".format(name, key))
        for n in hits(s):      # 걸린 내용은 공개 기록에 남기지 않고 자리만 적는다
            errs.append("{} 금지 패턴 감지: {} ({})".format(name, n, "이름" if hits(at) else at[:80]))
    return errs


def check_site_dir(site_dir):
    if not os.path.isdir(site_dir):
        return ["폴더가 없음: {}".format(site_dir)]
    errs, names = [], []
    for e in sorted(os.scandir(site_dir), key=lambda e: e.name):
        if e.name not in ALLOWED or e.is_symlink() or not e.is_file(follow_symlinks=False):
            errs.append("허용하지 않은 파일이나 폴더: {}".format(e.name))
        elif not e.stat().st_size:
            errs.append("{} 빈 파일".format(e.name))
        else:
            names.append(e.name)
    errs += ["{} 필수 파일 없음".format(n) for n in REQUIRED if not os.path.lexists(os.path.join(site_dir, n))]
    for name in names:
        with open(os.path.join(site_dir, name), "rb") as f:
            raw = f.read()
        if name == "data.json":
            size = len(gzip.compress(raw, compresslevel=9))
            if size > GZIP_LIMIT:
                errs.append("data.json gzip 초과: {:,} B > {:,} B".format(size, GZIP_LIMIT))
        if len(raw) > BUDGET_BYTES.get(name, len(raw)):
            errs.append("{} 용량 초과: {:,} B > {:,} B".format(name, len(raw), BUDGET_BYTES[name]))
        if name.endswith(".png"):
            if not raw.startswith(b"\x89PNG\r\n\x1a\n"):
                errs.append("{} PNG가 아님".format(name))
            continue
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            errs.append("{} UTF-8이 아님".format(name))
            continue
        errs += ["{} 금지 패턴 감지: {}".format(name, n) for n in hits(text)]
        if name.endswith((".json", ".webmanifest")):
            errs += check_json(name, text)
    return errs


def self_test():
    import base64, random, tempfile
    with tempfile.TemporaryDirectory() as td:
        n = [0]

        def case(want, change=None):
            """멀쩡한 사이트를 만들어 change로 망가뜨린 뒤, want가 든 문제만 나오는지 본다(None이면 문제가 없어야 한다)."""
            n[0] += 1
            d = os.path.join(td, str(n[0]))
            os.mkdir(d)

            def put(name, v):
                with open(os.path.join(d, name), "wb") as f:
                    f.write(v if isinstance(v, bytes) else (v if isinstance(v, str) else json.dumps(v)).encode("utf-8"))
            for name in REQUIRED:
                put(name, b"\x89PNG\r\n\x1a\n" if name.endswith(".png") else {"name": "x"} if name.endswith(".webmanifest") else {"stamp": "1"} if name == "version.json" else {"stocks": []} if name.endswith(".json") else "<p>x</p>")
            for name in BUDGET_BYTES:
                put(name, {k: "" for k in ALLOWED_TOP_KEYS[name]})
            if change:
                change(d, put)
            errs = check_site_dir(d)
            assert (not errs) if want is None else errs and all(want in e for e in errs), (n[0], want, errs)
        case(None)
        for name in BUDGET_BYTES:      # 보조 파일은 받지 못한 날이 있다
            case(None, lambda d, put: os.remove(os.path.join(d, name)))
        for name in REQUIRED:
            case("필수 파일 없음", lambda d, put: os.remove(os.path.join(d, name)))
            case("빈 파일", lambda d, put: put(name, b""))
        case("필수 파일 없음", lambda d, put: [os.remove(os.path.join(d, x)) for x in os.listdir(d)])      # 빈 폴더
        for name in ("sync.json", "notes.txt", ".hidden", "data.js", "index.html.bak"):
            case("허용하지 않은 파일", lambda d, put: put(name, "x"))
        case("허용하지 않은 파일", lambda d, put: os.mkdir(os.path.join(d, "snapshots")))
        home, mail, key = "C:" + "\\Users\\someone\\x", "someone" + "@example.com", "0" * 40
        for name in ("data.json", "links.json", "version.json", "manifest.webmanifest"):
            top = "stocks" if name == "data.json" else sorted(ALLOWED_TOP_KEYS[name])[0]
            for v in ({top: [{"t": home}]}, {top: {home: 1}}, {top: [["x", mail]]}, {top: "?crtfc_key=" + key}, {top: {"dart_key": key}}):
                case("금지 패턴 감지", lambda d, put: put(name, v))
            hidden = json.dumps({top: [mail, home]}).replace("@", "\\u0040").replace("Users", "\\u0055sers")      # 원문만 보아서는 보이지 않는다
            assert not hits(hidden)
            case("금지 패턴 감지", lambda d, put: put(name, hidden))
            for k in ("targetPrice", "EPS", "osc5d", "gaugeMarks", "token"):
                case("금지 키 발견", lambda d, put: put(name, {top: [{"a": {k: 1}}]}))
            for bad in ('{"TOP":1,"TOP":2}', '{"TOP":[{"a":1,"\\u0061":2}]}', '{"TOP":NaN}', '{"TOP":1'):
                case("JSON 오류", lambda d, put: put(name, bad.replace("TOP", top)))
            case("맨 위가 묶음이 아님", lambda d, put: put(name, [1]))
            case("UTF-8이 아님", lambda d, put: put(name, b'{"x":"\xff"}'))
            if name != "data.json":
                case("미허용 최상위 키", lambda d, put: put(name, {"memo": 1}))
        for name in ("index.html", "404.html", "icon.svg"):
            case("금지 패턴 감지", lambda d, put: put(name, "<p>{}</p>".format(mail)))
        case("PNG가 아님", lambda d, put: put("icon-180.png", "x"))
        case("용량 초과", lambda d, put: put("links.json", {"groups": "x" * 40_000}))
        big = base64.b64encode(random.Random(7).randbytes(480_000)).decode()      # 잘 눌리지 않는 글로 한도의 바로 안팎을 만든다
        lo, hi = 500_000, 640_000
        while hi - lo > 1:
            mid = (lo + hi) // 2
            lo, hi = (mid, hi) if len(gzip.compress(json.dumps({"stocks": big[:mid]}).encode(), compresslevel=9)) <= GZIP_LIMIT else (lo, mid)
        case(None, lambda d, put: put("data.json", {"stocks": big[:lo]}))
        case("gzip 초과", lambda d, put: put("data.json", {"stocks": big[:hi]}))
        assert check_site_dir(os.path.join(td, "없음"))
    print("leak_v7 self-test OK ({}가지)".format(n[0]))


def main():
    for s in (sys.stdout, sys.stderr):
        s.reconfigure(encoding="utf-8", errors="replace")
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--site", help="공개 site 디렉터리 경로")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    if not args.site:
        ap.error("--site 또는 --self-test가 필요합니다")
    errs = check_site_dir(args.site)
    for e in errs:
        print("LEAK_V7_FAIL:", e, file=sys.stderr)
    if errs:
        sys.exit(1)
    print("LEAK_V7_OK: {} (파일 {}개)".format(args.site, len(os.listdir(args.site))))


if __name__ == "__main__":
    main()
