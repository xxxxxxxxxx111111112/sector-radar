#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""links.json 과 사이트의 종목·테마 링크 템플릿을 실제로 열어 보는 점검기(표준 라이브러리만).

판정
  FAIL   : 404/410, DNS 실패, 깊은 주소가 첫 화면으로 튕김, '페이지 없음' 화면, 이동 뒤 종목 번호가 사라짐
  MANUAL : 401/403/412/429/451 같은 자동 접속 차단, 5xx, 시간초과, TLS 오류. 사람이 확인한다(CI는 통과).
  SKIP   : KRX 계열(*.krx.co.kr). 코드에서 요청 자체를 보내지 않는다. 이동 대상이 KRX여도 따라가지 않는다.
  OK     : 나머지

한계: 서버가 보내는 이동(3xx, meta refresh)만 본다. 화면이 스크립트로 이동하거나 내용이 비는 경우는 잡지 못한다.

사용
  python check_links.py --self-test
  python check_links.py --links links.json --report report.md [--json report.json] [--strict]
  python check_links.py --url https://example.org/a --url https://example.org/b
종료 코드: 0 실패 없음, 1 실패 있음(--strict 이면 MANUAL 도), 2 설정·형식 오류
"""
import argparse
import concurrent.futures as futures
import datetime
import gzip
import http.client
import http.cookiejar
import json
import os
import re
import socket
import ssl
import sys
import threading
import time
import urllib.error
import urllib.request
import zlib
from urllib.parse import quote, urljoin, urlsplit

HERE = os.path.dirname(os.path.abspath(__file__))

UA = {
    'pc': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/140.0.0.0 Safari/537.36',
    'android': 'Mozilla/5.0 (Linux; Android 14; SM-S918N) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/140.0.0.0 Mobile Safari/537.36',
    'iphone': 'Mozilla/5.0 (iPhone; CPU iPhone OS 18_0 like Mac OS X) AppleWebKit/605.1.15 (KHTML, like Gecko) Version/18.0 Mobile/15E148 Safari/604.1',
}
DEVICES = ('pc', 'android', 'iphone')
MOBILE = ('android', 'iphone')
# 브라우저 UA를 흉내 낸 요청만 무응답인 곳(FRED 등)을 위한 2차 확인. 개인정보를 담지 않은 일반 이름.
PLAIN_UA = 'link-check/1.0'

OK, MANUAL, FAIL, SKIP = 'OK', 'MANUAL', 'FAIL', 'SKIP'
RANK = {OK: 0, SKIP: 1, MANUAL: 2, FAIL: 3}
MAX_HOPS = 10
MAX_BODY = 200_000

# 네이버 업종 79개와 화면 대분류(sector_muse.py SECTOR_GROUPS 와 같아야 한다. test_v7_ui.py 가 대조한다)
SECTOR_GROUPS = {
    '반도체·전자': ['반도체와반도체장비', '전자장비와기기', '전자제품', '핸드셋', '통신장비', '디스플레이장비및부품', '디스플레이패널', '컴퓨터와주변기기', '사무용전자제품'],
    '인터넷·소프트웨어': ['IT서비스', '양방향미디어와서비스', '게임엔터테인먼트', '소프트웨어'],
    '바이오·헬스케어': ['제약', '생물공학', '건강관리장비와용품', '생명과학도구및서비스', '건강관리기술', '건강관리업체및서비스'],
    '이차전지·전력': ['전기제품', '전기장비', '에너지장비및서비스'],
    '조선·방산·기계': ['조선', '우주항공과국방', '기계'],
    '자동차': ['자동차', '자동차부품'],
    '금융': ['은행', '증권', '생명보험', '손해보험', '카드', '창업투자', '기타금융'],
    '소재': ['화학', '철강', '비철금속', '포장재', '종이와목재'],
    '에너지·유틸리티': ['석유와가스', '전기유틸리티', '가스유틸리티', '복합유틸리티'],
    '건설·부동산': ['건설', '건축자재', '건축제품', '부동산'],
    '운송': ['해운사', '항공사', '항공화물운송과물류', '운송인프라', '도로와철도운송'],
    '소비재': ['화장품', '식품', '섬유,의류,신발,호화품', '담배', '가정용기기와용품', '음료', '가구', '레저용장비와제품', '가정용품', '문구류'],
    '유통·서비스': ['백화점과일반상점', '무역회사와판매업체', '상업서비스와공급품', '호텔,레스토랑,레저', '인터넷과카탈로그소매', '교육서비스', '식품과기본식료품소매', '판매업체', '전문소매', '다각화된소비자서비스'],
    '통신·미디어': ['무선통신서비스', '방송과엔터테인먼트', '다각화된통신서비스', '광고', '출판'],
    '지주·복합': ['복합기업'],
}
SECTOR_NAMES = {n for v in SECTOR_GROUPS.values() for n in v}
TAGS = {'영문', '일부유료'}
BANNED_WORDS = ('사기', '팔기', '주식 비중', '매수하', '매도하', '할 일', '추천')
MACRO_COUNT = 7
MAX_PER_LIST = 3


def is_krx(url):
    host = (urlsplit(url).hostname or '').rstrip('.').lower()
    return host == 'krx.co.kr' or host.endswith('.krx.co.kr')


def templates(code='005930', theme='467'):
    """화면이 만드는 링크 모양(v7_ui.js 와 같아야 한다. test_v7_ui.py 가 대조한다)."""
    rep = lambda name: ('https://dart.fss.or.kr/dsab007/main.do?option=report&reportName={}&textCrpNm={}'
                        .format(quote(name, safe=''), code))
    return [
        # (이름, 주소, 점검할 기기, 이동 뒤에도 주소에 남아 있어야 하는 글자)
        ('네이버 시세', 'https://stock.naver.com/domestic/stock/{}/price'.format(code), DEVICES, code),
        ('네이버 뉴스', 'https://stock.naver.com/domestic/stock/{}/news'.format(code), DEVICES, code),
        ('네이버 공시 목록', 'https://m.stock.naver.com/domestic/stock/{}/notice'.format(code), DEVICES, code),
        ('기업개요', 'https://navercomp.wisereport.co.kr/v2/company/c1010001.aspx?cmp_cd={}'.format(code), DEVICES, code),
        ('네이버 테마(PC)', 'https://stock.naver.com/market/stock/kr/theme/{}'.format(theme), ('pc',), '/theme/' + theme),
        ('네이버 테마(모바일)', 'https://m.stock.naver.com/domestic/home/theme/{}'.format(theme), MOBILE, '/theme/' + theme),
        ('DART 회사검색', 'https://dart.fss.or.kr/html/search/SearchCompany_M2.html?textCrpNM={}'.format(code), DEVICES, code),
        ('DART 신규시설투자', rep('신규시설투자'), DEVICES, code),
        ('DART 단일판매·공급계약', rep('단일판매'), DEVICES, code),
    ]


# ---------------------------------------------------------------- links.json 형식
def validate(doc):
    """links.json 형식 오류 목록(비면 통과)."""
    out = []
    if not isinstance(doc, dict):
        return ['최상위가 객체가 아닙니다']
    extra = set(doc) - {'v', 'checked', 'groups', 'sectors', 'macro'}
    if extra:
        out.append('모르는 최상위 항목: ' + ', '.join(sorted(extra)))
    if doc.get('v') != 1:
        out.append('v 는 1 이어야 합니다')
    try:
        datetime.date.fromisoformat(doc.get('checked', ''))
    except (TypeError, ValueError):
        out.append('checked 가 YYYY-MM-DD 가 아닙니다')
    groups, sectors, macro = doc.get('groups'), doc.get('sectors'), doc.get('macro')
    if not isinstance(groups, dict) or not isinstance(sectors, dict) or not isinstance(macro, list):
        return out + ['groups/sectors 는 객체, macro 는 배열이어야 합니다']
    missing = set(SECTOR_GROUPS) - set(groups)
    if missing:
        out.append('빠진 그룹: ' + ', '.join(sorted(missing)))
    out += ['모르는 그룹: ' + k for k in groups if k not in SECTOR_GROUPS]
    out += ['모르는 업종 이름: ' + k for k in sectors if k not in SECTOR_NAMES]
    if len(macro) != MACRO_COUNT:
        out.append('macro 는 {}개여야 합니다(현재 {}개)'.format(MACRO_COUNT, len(macro)))
    titles = {}

    def items(where, lst, limit):
        if not isinstance(lst, list):
            out.append(where + ': 배열이 아닙니다')
            return
        if len(lst) > limit:
            out.append('{}: {}개를 넘습니다'.format(where, limit))
        seen = set()
        for i, x in enumerate(lst):
            w = '{}[{}]'.format(where, i)
            if not isinstance(x, dict) or set(x) != {'t', 'u', 'see', 'tag'}:
                out.append(w + ': 항목은 t,u,see,tag 네 개만 가집니다')
                continue
            for k, n in (('t', 24), ('see', 40)):
                if not isinstance(x[k], str) or not x[k].strip() or len(x[k]) > n:
                    out.append('{}: {} 가 비었거나 {}자를 넘습니다'.format(w, k, n))
                elif any(b in x[k] for b in BANNED_WORDS):
                    out.append('{}: {} 에 금지어가 있습니다'.format(w, k))
            u = x['u']
            if not isinstance(u, str) or not u.startswith('https://') or not u.isascii() or re.search(r'[\s"\'<>`\\]', u):
                out.append(w + ': u 는 공백·따옴표 없이 인코딩한 https 주소여야 합니다')
                continue
            p = urlsplit(u)
            if not p.hostname or p.username or p.password or '.' not in p.hostname:
                out.append(w + ': 호스트가 올바르지 않습니다')
            if is_krx(u):
                out.append(w + ': KRX 계열 주소는 넣지 않습니다')
            if u in seen:
                out.append(w + ': 같은 목록에 주소가 겹칩니다')
            seen.add(u)
            if isinstance(x['t'], str) and titles.setdefault(u, x['t']) != x['t']:
                out.append(w + ': 같은 주소에 다른 제목이 붙었습니다')
            if not isinstance(x['tag'], list) or len(set(x['tag'])) != len(x['tag']) or not set(x['tag']) <= TAGS:
                out.append(w + ': tag 는 영문/일부유료 배열입니다')

    for k, v in groups.items():
        items('groups.' + k, v, MAX_PER_LIST)
    for k, v in sectors.items():
        items('sectors.' + k, v, MAX_PER_LIST)
        if v == []:
            out.append('sectors.{}: 빈 덮어쓰기는 두지 않습니다'.format(k))
    items('macro', macro, MACRO_COUNT)
    return out


def doc_entries(doc):
    """같은 주소는 한 번만 점검하고 쓰인 곳을 모아 둔다."""
    where = {}
    for sec, mapping in (('groups', doc['groups']), ('sectors', doc['sectors']), ('macro', {'': doc['macro']})):
        for key, lst in mapping.items():
            for x in lst:
                e = where.setdefault(x['u'], {'name': x['t'], 'url': x['u'], 'devices': DEVICES, 'must': None, 'where': []})
                e['where'].append(sec + ('.' + key if key else ''))
    return list(where.values())


# ---------------------------------------------------------------- 한 번의 요청
class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k):
        return None


def _context():
    c = ssl.create_default_context()
    # Python 3.13의 엄격 모드는 브라우저가 여는 일부 공공기관 인증서를 거절한다. 체인·이름 검증은 그대로 둔다.
    c.verify_flags &= ~getattr(ssl, 'VERIFY_X509_STRICT', 0)
    return c


def _opener(proxy=True):
    h = [_NoRedirect, urllib.request.HTTPSHandler(context=_context()), urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar())]
    if not proxy:
        h.append(urllib.request.ProxyHandler({}))
    return urllib.request.build_opener(*h)


def _safe(url):
    """Location 헤더의 한글·공백을 인코딩한다(이미 인코딩한 것은 그대로)."""
    return quote(url, safe=":/?#[]@!$&'()*+,;=%-._~")


def _open(opener, url, ua, timeout):
    req = urllib.request.Request(url, method='GET', headers={
        'User-Agent': ua, 'Accept': 'text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8',
        'Accept-Language': 'ko-KR,ko;q=0.9,en;q=0.7', 'Accept-Encoding': 'gzip, deflate'})
    try:
        r = opener.open(req, timeout=timeout)
    except urllib.error.HTTPError as e:
        r = e
    with r:
        code, headers = r.code, r.headers
        body = b''
        if code == 200:
            try:
                end, parts, size = time.monotonic() + timeout, [], 0
                while size < MAX_BODY and time.monotonic() < end:       # 조금씩 흘려보내는 서버에 붙잡히지 않게 전체 시한을 둔다
                    chunk = r.read1(min(65536, MAX_BODY - size)) if hasattr(r, 'read1') else r.read(MAX_BODY - size)
                    if not chunk:
                        break
                    parts.append(chunk)
                    size += len(chunk)
                body = b''.join(parts)
                enc = (headers.get('Content-Encoding') or '').lower()
                if enc in ('gzip', 'deflate'):
                    body = zlib.decompressobj(47 if enc == 'gzip' else 15).decompress(body, MAX_BODY * 4)
            except (http.client.HTTPException, zlib.error, OSError):
                pass
    return code, headers, body


HOME_PATHS = {'', '/index.html', '/index.htm', '/index.do', '/index.jsp', '/index.php', '/index.asp', '/index.aspx',
              '/main', '/main.do', '/main.html', '/main.jsp', '/main.php', '/home', '/ko', '/kr', '/en', '/kor', '/eng'}


def is_home(url):
    return urlsplit(url).path.rstrip('/').lower() in HOME_PATHS


def bounced_home(start, final):
    """깊은 주소가 첫 화면으로 튕겼는가. 원래 첫 화면인 주소는 해당하지 않는다."""
    if start == final or not is_home(final):
        return False
    a, b = urlsplit(start), urlsplit(final)
    if not is_home(start):
        return True
    return bool(a.query) and not b.query        # 첫 화면 주소라도 화면을 고르는 값이 사라지면 튕긴 것


def _meta_refresh(body):
    s = re.sub(rb'(?is)<noscript\b.*?</noscript>|<!--.*?-->|<script\b.*?</script>', b'', body[:20000])
    m = re.search(rb'(?is)<meta[^>]+http-equiv\s*=\s*["\']?refresh["\']?[^>]*?content\s*=\s*(["\'])\s*(\d+)\s*;\s*url\s*=\s*["\']?([^"\'>]+)', s)
    return m.group(3).decode('utf-8', 'replace').strip() if m and int(m.group(2)) <= 5 else None


def _title(body, headers):
    m = re.search(rb'(?is)<title[^>]*>(.*?)</title>', body)
    if not m:
        return ''
    cs = headers.get_content_charset() if headers else None
    if not cs:
        c = re.search(rb'(?i)charset\s*=\s*["\']?([\w-]+)', body[:4000])
        cs = c.group(1).decode() if c else 'utf-8'
    try:
        return ' '.join(m.group(1).decode(cs, 'replace').split())[:120]
    except LookupError:
        return ''


GONE_TITLE = re.compile(r'(?i)(\b404\b|page not found|not found|페이지를 찾을 수 없|존재하지 않는 페이지|없는 페이지)')
# 200으로 답하지만 실제로는 사람 확인 화면인 경우. 내용까지 봤다고 말할 수 없으므로 수동 확인으로 둔다
GATE_TITLE = re.compile(r'(?i)(captcha|just a moment|attention required|access denied|verify you are human|security check|pardon our interruption|브라우저 확인|접근이 (차단|제한))')


def _error_kind(e):
    r = getattr(e, 'reason', e)
    if isinstance(r, socket.gaierror):
        return FAIL, 'DNS 실패'
    if isinstance(r, ssl.SSLError):
        return MANUAL, 'TLS 오류: {}'.format(getattr(r, 'verify_message', '') or getattr(r, 'reason', '') or 'SSL')
    if isinstance(r, (socket.timeout, TimeoutError)):
        return MANUAL, '시간초과'
    return MANUAL, '연결 실패: {}'.format(type(r).__name__)


def visit(url, ua, timeout=20, proxy=True):
    """이동을 한 단계씩 따라가며 (판정, 사유, 최종 주소, 상태 코드)를 돌려준다."""
    opener, cur, code = _opener(proxy), url, 0
    for _ in range(MAX_HOPS):
        if is_krx(cur):
            if cur == url:
                return SKIP, 'KRX 계열: 자동 점검 안 함', cur, 0
            return MANUAL, 'KRX 계열로 이동: 따라가지 않음', cur, code
        try:
            code, headers, body = _open(opener, cur, ua, timeout)
        except (urllib.error.URLError, OSError, http.client.HTTPException, ValueError) as e:
            s, why = _error_kind(e)
            return s, why, cur, 0
        nxt = headers.get('Location') if code in (301, 302, 303, 307, 308) else None
        if code == 200:
            nxt = _meta_refresh(body)
            if nxt and _safe(urljoin(cur, nxt)) == cur:
                nxt = None
        if nxt:
            cur = _safe(urljoin(cur, nxt))
            if bounced_home(url, cur):
                return FAIL, '첫 화면으로 튕김', cur, code
            continue
        if code in (404, 410):
            return FAIL, 'HTTP {}'.format(code), cur, code
        if code in (401, 403, 412, 429, 451):
            return MANUAL, 'HTTP {} 자동 접속 차단'.format(code), cur, code
        if not 200 <= code < 300:
            return MANUAL, 'HTTP {}'.format(code), cur, code
        path = urlsplit(cur).path.lower()
        if cur != url and re.search(r'(404|not[-_]?found)', path):
            return FAIL, '오류 화면으로 이동', cur, code
        title = _title(body, headers)
        if GONE_TITLE.search(title):
            return FAIL, '페이지 없음 화면', cur, code
        if GATE_TITLE.search(title):
            return MANUAL, '사람 확인 화면(자동 접속 차단)', cur, code
        if cur != url and re.search(r'/(log|sign)[-_]?in\b', path):
            return MANUAL, '로그인 화면으로 이동', cur, code
        return OK, '', cur, code
    return MANUAL, '이동이 {}번을 넘음'.format(MAX_HOPS), cur, code


def check_one(entry, device, timeout=20, proxy=True, pause=1.0):
    url = entry['url']
    res = visit(url, UA[device], timeout, proxy)
    transient = res[0] == MANUAL and (res[3] >= 500 or res[3] == 0) and res[1] != '시간초과'
    if transient or res[1] == 'DNS 실패':                                               # 일시 장애는 한 번 더
        time.sleep(pause)
        res = visit(url, UA[device], timeout, proxy)
    note = ''
    if res[1] == '시간초과':
        alt = visit(url, PLAIN_UA, timeout, proxy)
        if alt[0] == OK:
            res, note = alt, '브라우저 UA는 무응답, 일반 UA로 확인'
    status, why, final, code = res
    must = entry.get('must')
    if status == OK and must and must not in final:
        status, why = FAIL, '이동 뒤 "{}" 가 주소에서 사라짐'.format(must)
    return {'device': device, 'status': status, 'why': why or note, 'final': final, 'code': code}


def run(entries, timeout=12, proxy=True, workers=16, pause=1.0):
    """entries 를 기기별로 점검한다. 같은 호스트에는 기기(UA)마다 동시에 하나만 보낸다(호스트당 최대 3개)."""
    locks, guard = {}, threading.Lock()

    def one(job):
        i, d = job
        host = urlsplit(entries[i]['url']).hostname or ''
        with guard:
            lock = locks.setdefault((host, d), threading.Lock())
        with lock:
            return i, check_one(entries[i], d, timeout, proxy, pause)

    out = [dict(e, results=[]) for e in entries]
    jobs = [(i, d) for i, e in enumerate(entries) for d in e['devices']]
    with futures.ThreadPoolExecutor(max_workers=workers) as ex:
        for i, r in ex.map(one, jobs):
            out[i]['results'].append(r)
    for e in out:
        e['status'] = max((r['status'] for r in e['results']), key=RANK.get)
    return out


def summarize(rows):
    n = {k: sum(1 for r in rows if r['status'] == k) for k in (OK, MANUAL, FAIL, SKIP)}
    n['total'] = len(rows)
    return n


def markdown(sections):
    now = datetime.datetime.now(datetime.timezone(datetime.timedelta(hours=9))).strftime('%Y-%m-%d %H:%M KST')
    out = ['# 링크 점검 결과', '', now, '']
    for title, rows in sections:
        if not rows:
            continue
        n = summarize(rows)
        out += ['## ' + title, '', '주소 {total}개 · 정상 {OK} · 수동 확인 {MANUAL} · 실패 {FAIL} · 제외 {SKIP}'.format(**n), '',
                '| 판정 | 이름 | 주소 | 기기별 | 비고 |', '|---|---|---|---|---|']
        for r in sorted(rows, key=lambda r: -RANK[r['status']]):
            per = ' '.join('{}:{}'.format(x['device'], x['code'] or x['status']) for x in sorted(r['results'], key=lambda x: DEVICES.index(x['device'])))
            notes = []
            for x in r['results']:
                if x['why']:
                    t = x['why'] + (' → ' + x['final'] if x['final'] != r['url'] else '')
                    if t not in notes:
                        notes.append(t)
            cell = lambda s: s.replace('|', '%7C')
            out.append('| {} | {} | {} | {} | {} |'.format(r['status'], cell(r['name']), cell(r['url']), per, cell('; '.join(notes))))
        out.append('')
    return '\n'.join(out)


# ---------------------------------------------------------------- 자체 시험
def self_test():
    import unittest
    from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

    hits = []

    class H(BaseHTTPRequestHandler):
        def log_message(self, *a):
            pass

        def send(self, code, body=b'<title>ok</title>', loc=None, extra=()):
            self.send_response(code)
            if loc:
                self.send_header('Location', loc)
            for k, v in extra:
                self.send_header(k, v)
            self.send_header('Content-Type', 'text/html; charset=utf-8')
            self.send_header('Content-Length', str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self):
            hits.append(self.path)
            p = self.path.split('?')[0]
            mobile = 'Mobile' in self.headers.get('User-Agent', '')
            if p in ('/', '/main.do', '/item/ok', '/stock/005930/price', '/sub/page', '/login'):
                return self.send(200)
            if p == '/gzip':
                return self.send(200, gzip.compress(b'<title>404 Not Found</title>'), extra=[('Content-Encoding', 'gzip')])
            if p == '/gate':
                return self.send(200, '<title>브라우저 확인 중 - reCAPTCHA</title>'.encode())
            if p == '/softtitle':
                return self.send(200, '<title>페이지를 찾을 수 없습니다</title>'.encode())
            if p == '/meta-home':
                return self.send(200, b'<meta http-equiv="refresh" content="0;url=/">')
            if p == '/noscript-meta':
                return self.send(200, b'<title>ok</title><noscript><meta http-equiv="refresh" content="0;url=/"></noscript>')
            if p == '/to-home':
                return self.send(302, b'', '/')
            if p == '/to-main':
                return self.send(301, b'', '/main.do')
            if p == '/moved':
                return self.send(301, b'', '/item/ok')
            if p == '/mobile-home':                              # PC는 정상, 휴대폰만 첫 화면(네이버 옛 주소와 같은 모양)
                return self.send(302, b'', '/') if mobile else self.send(200)
            if p == '/stock/005930/lost':
                return self.send(302, b'', '/sub/page')
            if p == '/auth':
                return self.send(302, b'', '/login')
            if p == '/loop':
                return self.send(302, b'', '/loop')
            if p == '/cookie':                                   # 쿠키를 돌려줘야 열리는 곳
                if 'a=1' in self.headers.get('Cookie', ''):
                    return self.send(200)
                return self.send(302, b'', '/cookie', [('Set-Cookie', 'a=1; Path=/')])
            if p == '/to-krx':
                return self.send(302, b'', 'https://data.krx.co.kr/contents/MDC/MAIN/main.cmd')
            if p == '/hangul':
                return self.send(302, b'', '/item/ok?q=%EA%B0%80 b')
            codes = {'/403': 403, '/412': 412, '/429': 429, '/500': 500, '/410': 410}
            return self.send(codes.get(p, 404), b'no')

    class T(unittest.TestCase):
        @classmethod
        def setUpClass(c):
            c.srv = ThreadingHTTPServer(('127.0.0.1', 0), H)
            c.t = threading.Thread(target=c.srv.serve_forever, daemon=True)
            c.t.start()
            c.base = 'http://127.0.0.1:{}'.format(c.srv.server_port)

        @classmethod
        def tearDownClass(c):
            c.srv.shutdown()
            c.srv.server_close()

        def st(self, path, device='pc', must=None):
            e = {'url': self.base + path, 'must': must}
            return check_one(e, device, timeout=5, proxy=False, pause=0)

        def test_ok_and_redirects(self):
            for p in ('/', '/item/ok', '/moved', '/cookie', '/noscript-meta', '/hangul', '/main.do'):
                self.assertEqual(self.st(p)['status'], OK, p)

        def test_gone(self):
            for p in ('/nothing', '/410', '/softtitle', '/gzip'):
                self.assertEqual(self.st(p)['status'], FAIL, p)

        def test_bounced_home(self):
            for p in ('/to-home', '/to-main', '/meta-home'):
                r = self.st(p)
                self.assertEqual((r['status'], r['why']), (FAIL, '첫 화면으로 튕김'), p)

        def test_mobile_only_bounce(self):
            self.assertEqual(self.st('/mobile-home', 'pc')['status'], OK)
            for d in MOBILE:
                self.assertEqual(self.st('/mobile-home', d)['status'], FAIL, d)
            rows = run([{'name': 'x', 'url': self.base + '/mobile-home', 'devices': DEVICES, 'must': None}], timeout=5, proxy=False, pause=0)
            self.assertEqual(rows[0]['status'], FAIL)
            self.assertEqual(len(rows[0]['results']), 3)

        def test_blocked_is_manual(self):
            for p in ('/403', '/412', '/429', '/500', '/loop', '/auth', '/gate'):
                self.assertEqual(self.st(p)['status'], MANUAL, p)

        def test_must_keep_code(self):
            self.assertEqual(self.st('/stock/005930/price', must='005930')['status'], OK)
            self.assertEqual(self.st('/stock/005930/lost', must='005930')['status'], FAIL)

        def test_dns(self):
            r = check_one({'url': 'https://no-such-host.invalid/a'}, 'pc', timeout=5, proxy=False, pause=0)
            self.assertEqual((r['status'], r['why']), (FAIL, 'DNS 실패'))

        def test_krx_never_requested(self):
            real = socket.create_connection, socket.getaddrinfo
            asked = []

            def spy_conn(addr, *a, **k):
                asked.append(addr[0])
                return real[0](addr, *a, **k)

            def spy_dns(host, *a, **k):
                asked.append(host)
                return real[1](host, *a, **k)

            socket.create_connection, socket.getaddrinfo = spy_conn, spy_dns
            try:
                for u in ('https://data.krx.co.kr/x', 'https://KIND.KRX.CO.KR./y', 'https://krx.co.kr/'):
                    self.assertEqual(check_one({'url': u}, 'pc', proxy=False)['status'], SKIP, u)
                r = self.st('/to-krx')
            finally:
                socket.create_connection, socket.getaddrinfo = real
            self.assertEqual(r['status'], MANUAL)
            self.assertFalse([h for h in asked if 'krx' in str(h).lower()])
            self.assertFalse(is_krx('https://notkrx.co.kr/'))

        def test_home_rule(self):
            self.assertFalse(bounced_home('https://a.com/', 'https://a.com/ko/index.do' if False else 'https://a.com/ko'))
            self.assertFalse(bounced_home('https://a.com/x', 'https://a.com/y'))
            self.assertTrue(bounced_home('https://a.com/item/main.naver?code=1', 'https://m.a.com/'))
            self.assertTrue(bounced_home('https://a.com/?menu=3', 'https://a.com/'))

        def test_validate(self):
            item = {'t': '가', 'u': 'https://a.example.com/x', 'see': '무엇', 'tag': []}
            doc = {'v': 1, 'checked': '2027-01-02', 'groups': {g: [] for g in SECTOR_GROUPS}, 'sectors': {},
                   'macro': [dict(item, u='https://a.example.com/{}'.format(i)) for i in range(7)]}
            self.assertEqual(validate(doc), [])
            for bad in (dict(item, u='http://a.example.com/'), dict(item, u='https://data.krx.co.kr/x'), dict(item, u='https://a.example.com/가'),
                        dict(item, u='https://a.example.com/" onclick="x'), dict(item, tag=['무료']), dict(item, see='지금 매수하세요'), dict(item, extra=1)):
                d = json.loads(json.dumps(doc))
                d['groups']['금융'] = [bad]
                self.assertTrue(validate(d), bad)
            d = json.loads(json.dumps(doc))
            d['groups']['금융'] = [dict(item, u='https://a.example.com/{}'.format(i)) for i in range(4)]
            self.assertTrue(validate(d))
            d['groups']['금융'] = [item, item]
            self.assertTrue(validate(d))
            d['groups']['금융'], d['sectors'] = [], {'없는업종': [item]}
            self.assertTrue(validate(d))

        def test_templates(self):
            for name, url, devices, must in templates():
                self.assertTrue(url.startswith('https://') and url.isascii() and not is_krx(url) and devices and must in url, name)

        def test_report_and_exit(self):
            rows = run([{'name': 'a|b', 'url': self.base + p, 'devices': ('pc',), 'must': None} for p in ('/', '/403', '/nothing')], timeout=5, proxy=False, pause=0)
            n = summarize(rows)
            self.assertEqual((n[OK], n[MANUAL], n[FAIL]), (1, 1, 1))
            self.assertIn('실패 1', markdown([('시험', rows)]))

    return 0 if unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(T)).wasSuccessful() else 1


# ---------------------------------------------------------------- 실행
def main(argv=None):
    ap = argparse.ArgumentParser(description='링크 점검')
    ap.add_argument('--self-test', action='store_true')
    ap.add_argument('--links', default=os.path.join(HERE, 'links.json'))
    ap.add_argument('--url', action='append', help='이 주소만 점검(여러 번 가능)')
    ap.add_argument('--no-templates', action='store_true')
    ap.add_argument('--no-links', action='store_true')
    ap.add_argument('--code', default='005930')
    ap.add_argument('--theme', default='467')
    ap.add_argument('--report', help='마크다운 보고서 경로')
    ap.add_argument('--json', dest='json_out', help='기계가 읽는 결과 경로')
    ap.add_argument('--timeout', type=float, default=12)
    ap.add_argument('--strict', action='store_true', help='수동 확인도 실패로 본다')
    a = ap.parse_args(argv)
    for s in (sys.stdout, sys.stderr):
        if hasattr(s, 'reconfigure'):
            s.reconfigure(encoding='utf-8', errors='replace')
    if a.self_test:
        return self_test()
    if not re.fullmatch(r'[0-9A-Z]{6}', a.code) or not re.fullmatch(r'\d{1,6}', a.theme):
        print('code/theme 형식이 다릅니다', file=sys.stderr)
        return 2
    sections = []
    if a.url:
        sections.append(('지정 주소', [{'name': urlsplit(u).hostname or u, 'url': u, 'devices': DEVICES, 'must': None} for u in a.url]))
    else:
        if not a.no_links:
            try:
                with open(a.links, encoding='utf-8') as f:
                    doc = json.load(f)
            except (OSError, ValueError) as e:
                print('links.json 을 읽지 못했습니다: {}'.format(e), file=sys.stderr)
                return 2
            bad = validate(doc)
            if bad:
                print('links.json 형식 오류:\n- ' + '\n- '.join(bad), file=sys.stderr)
                return 2
            sections.append(('links.json', doc_entries(doc)))
        if not a.no_templates:
            sections.append(('화면 링크 템플릿', [{'name': n, 'url': u, 'devices': d, 'must': m} for n, u, d, m in templates(a.code, a.theme)]))
    started = time.monotonic()
    sections = [(t, run(e, timeout=a.timeout)) for t, e in sections]
    print('점검 시간 {:.0f}초'.format(time.monotonic() - started), file=sys.stderr)
    text = markdown(sections)
    print(text)
    if a.report:
        with open(a.report, 'w', encoding='utf-8') as f:
            f.write(text + '\n')
    if a.json_out:
        with open(a.json_out, 'w', encoding='utf-8') as f:
            json.dump({t: r for t, r in sections}, f, ensure_ascii=False, indent=1)
    rows = [r for _, v in sections for r in v]
    n = summarize(rows)
    print('합계: 주소 {total} · 정상 {OK} · 수동 확인 {MANUAL} · 실패 {FAIL} · 제외 {SKIP}'.format(**n))
    for r in rows:
        if r['status'] == FAIL and os.environ.get('GITHUB_ACTIONS'):
            print('::error title=링크 실패::{} {}'.format(r['name'], r['url']))
        elif r['status'] == MANUAL and os.environ.get('GITHUB_ACTIONS'):
            print('::warning title=수동 확인::{} {}'.format(r['name'], r['url']))
    return 1 if n[FAIL] or (a.strict and n[MANUAL]) else 0


if __name__ == '__main__':
    sys.exit(main())
