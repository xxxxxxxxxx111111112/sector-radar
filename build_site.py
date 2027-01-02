#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""계산 결과를 GitHub Pages용 정적 사이트로 만든다 (Python 3.8+, 표준 라이브러리만 사용).

  python3 build_site.py --data data/dashboard_data.json --out site     # 사이트 만들기
  python3 build_site.py --trading-day                                  # 오늘이 거래일인지 출력(예약 실행용)
  python3 build_site.py --self-test

GitHub Actions 안에서는 GITHUB_REPOSITORY로 사이트 주소와 저장소 링크를 정한다.
"""
import argparse
import base64
import hashlib
import io
import json
import os
import re
import struct
import sys
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)      # 휴대용(embeddable) 파이썬은 스크립트 폴더를 자동으로 찾지 않는다
import sector_muse as sm  # noqa: E402

WORKFLOW = 'update.yml'
NAME = '주도업종 레이더'
DESC = '시황, 추세가 있는 섹터, 기업의 수급과 이동평균선, 주도업종과 테마, 종가 후보와 상한가 목록을 한 화면에서 봅니다. 공개 데이터로 계산합니다.'
# 공개 파일에 있으면 안 되는 항목: 증권사 추정치·목표주가·리포트, 재무 금액, 테마 전체 구성, 내부 진단값, 로컬 전용 칸
BANNED = {'fy', 'target', 'opinion', 'analysts', 'brokers', 'targetUps30d', 'targetDowns30d', 'reports', 'summary', 'op', 'ni', 'debtRatio', 'reserveRatio', 'm', 'ic', 'top', 'byHost', 'failedSamples', 'samples', *sm.LOCAL_ONLY}
CORE, MAX_CORE_FAIL = 'm.stock.naver.com', 0.08
MAX_FAIL = 0.10            # 조회 실패가 이보다 많으면 올리지 않고 기존 화면을 둔다
BG, GRAY, RED = (20, 23, 27), (138, 147, 158), (226, 87, 93)
BARS = [(8, 18, 12, 24, GRAY), (14, 13, 18, 24, GRAY), (20, 8, 24, 24, RED)]   # 32칸 눈금의 (왼쪽, 위, 오른쪽, 아래, 색)


def schedule(text):
    """워크플로의 예약 시각(한국 시각)을 화면에 보여 줄 'HH:MM' 목록으로 바꾼다."""
    out = {'{:02d}:{:02d}'.format(int(h), int(m)) for m, h in re.findall(r"cron:\s*'(\d+) (\d+) ", text)}
    return sorted(out)


def png(n):
    """막대 세 개짜리 아이콘. 배경을 끝까지 채워 휴대폰이 어떤 모양으로 잘라도 된다."""
    rows, kinds = [], {}
    for y in range(n):
        v = (y + 0.5) * 32 / n
        on = tuple(i for i, b in enumerate(BARS) if b[1] <= v < b[3])
        if on not in kinds:
            px = [BG] * n
            for i in on:
                for x in range(round(BARS[i][0] * n / 32), round(BARS[i][2] * n / 32)):
                    px[x] = BARS[i][4]
            kinds[on] = b'\0' + b''.join(bytes(p) for p in px)
        rows.append(kinds[on])

    def chunk(tag, body):
        return struct.pack('>I', len(body)) + tag + body + struct.pack('>I', zlib.crc32(tag + body))
    return b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', struct.pack('>IIBBBBB', n, n, 8, 2, 0, 0, 0)) + chunk(b'IDAT', zlib.compress(b''.join(rows), 9)) + chunk(b'IEND', b'')


def svg():
    c = '#{:02x}{:02x}{:02x}'.format
    return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32"><rect width="32" height="32" rx="6" fill="{}"/>{}</svg>'.format(
        c(*BG), ''.join('<rect x="{}" y="{}" width="{}" height="{}" fill="{}"/>'.format(a, b, x - a, y - b, c(*k)) for a, b, x, y, k in BARS))


# 관심 목록 연동에 쓰는 구글 주소. 설정이 없으면 보안 정책에도 넣지 않는다
SYNC_HOSTS = ['https://identitytoolkit.googleapis.com', 'https://securetoken.googleapis.com', 'https://firestore.googleapis.com']
SYNC_FORM = {'key': r'AIza[\w-]{35}', 'project': r'[a-z][a-z0-9-]{4,40}', 'client': r'\d+-[a-z0-9]+\.apps\.googleusercontent\.com'}


def sync_conf(text):
    """관심 목록 연동 설정(Firebase 웹 설정 가운데 공개해도 되는 세 값). 비었거나 형식이 다르면 None이고, 그때는 연동 없이 만든다."""
    try:
        v = json.loads(text) if text and text.strip() else None
    except ValueError:
        v = {}
    if v is None:
        return None
    if not isinstance(v, dict) or any(not re.fullmatch(f, str(v.get(k, ''))) for k, f in SYNC_FORM.items()):
        print('[주의] 관심 목록 연동 설정의 형식이 달라 연동 없이 만듭니다', file=sys.stderr)
        return None
    return {k: v[k] for k in SYNC_FORM}


def with_csp(page, hosts=()):
    """페이지 안 스크립트의 지문을 적은 보안 정책을 넣는다. 지문이 다른 스크립트는 브라우저가 실행하지 않는다."""
    s = ' '.join("'sha256-{}'".format(base64.b64encode(hashlib.sha256(x.encode('utf-8')).digest()).decode()) for x in re.findall(r'<script>(.*?)</script>', page, re.S))
    policy = "default-src 'none'; script-src {}; style-src 'unsafe-inline'; img-src 'self' data:; connect-src {}; manifest-src 'self'; base-uri 'none'; form-action 'none'".format(s or "'none'", ' '.join(["'self'", *hosts]))
    return page.replace('<!--CSP-->', '<meta http-equiv="Content-Security-Policy" content="{}">'.format(policy), 1)


def index_page(page, cfg, url):
    page = page.replace('\r\n', '\n')
    if page.count('<!--HEAD-->') != 1:
        raise ValueError('dashboard.html에 <!--HEAD--> 자리가 없습니다')
    e = sm.html.escape
    head = ['<!--CSP-->', '<link rel="icon" href="icon.svg" type="image/svg+xml">', '<link rel="apple-touch-icon" href="icon-180.png">', '<link rel="manifest" href="manifest.webmanifest">',
            '<meta name="apple-mobile-web-app-title" content="주도업종">', '<meta property="og:type" content="website">', '<meta property="og:title" content="{}">'.format(e(NAME)), '<meta property="og:description" content="{}">'.format(e(DESC))]
    if url:
        head += ['<link rel="canonical" href="{}">'.format(e(url)), '<meta property="og:url" content="{}">'.format(e(url)), '<meta property="og:image" content="{}icon-512.png">'.format(e(url))]
    head.append('<script>window.SECTOR_MUSE_CONFIG={};</script>'.format(sm.js_embed(cfg)))
    return with_csp(page.replace('<!--HEAD-->', '\n'.join(head), 1), SYNC_HOSTS if cfg.get('sync') else ())


def not_found(url):
    return with_csp('<!DOCTYPE html>\n<html lang="ko"><head><meta charset="utf-8"><!--CSP--><meta name="viewport" content="width=device-width,initial-scale=1"><title>페이지를 찾을 수 없습니다 · {}</title>'
                    '<style>:root{{color-scheme:light dark}}body{{margin:0;padding:18vh 20px;text-align:center;font:16px/1.6 -apple-system,"Segoe UI","Apple SD Gothic Neo","Malgun Gothic",sans-serif}}h1{{font-size:22px}}</style></head>'
                    '<body><h1>페이지를 찾을 수 없습니다</h1><p><a href="{}">{} 첫 화면으로 가기</a></p></body></html>\n'.format(NAME, sm.html.escape(url or './'), NAME))


def banned_keys(o, path=''):
    if isinstance(o, dict):
        for k, v in o.items():
            if k in BANNED:
                yield path + '/' + k
            yield from banned_keys(v, path + '/' + k)
    elif isinstance(o, list):
        for x in o:
            yield from banned_keys(x, path)


def policy(d):
    """약속한 모양이 아니거나 서로 어긋나는 자료를 걸러 낸다. 얼마나 모였는지와 상관없는 검사라 --force로도 지나갈 수 없다."""
    out, m, f = [], d.get('market'), d.get('flow')
    if d.get('schemaVersion') != sm.SCHEMA_VERSION:
        out.append('데이터 형식 버전이 다릅니다')
    if m:
        why = sm.universe_problem(m.get('universe'))
        if why:
            return out + [why]      # 목록이 깨졌으면 수급과 견줄 수 없다
    if f is not None:      # 수급 묶음이 통째로 없으면 화면이 예전 방식으로 보여 주므로 막지 않는다. 깨진 채로는 올리지 않는다
        p = (d.get('params') or {}).get('oscPct')
        why = '시장 목록이 없습니다' if not m else '계산 기준이 없습니다' if p is None else sm.flow_problem(f, [x[0] for x in m['universe']['rows']], p)
        if not why and f['asOf'] != d.get('flowDate'):
            why = '기준일이 다릅니다({}, {})'.format(f['asOf'], d.get('flowDate'))
        if why:
            out.append('모든 기업 수급: ' + why)
    if not out:      # 7판 칸(5일합, 기준일, 확산도, 테마 묶음, 3단계 상태)도 모양이 다르면 올리지 않는다
        try:
            why = sm.v7_problem(d)
        except (AttributeError, IndexError, KeyError, TypeError, ValueError) as ex:
            why = '칸이 빠졌거나 종류가 다름({})'.format(type(ex).__name__)
        if why:
            out.append('7판 자료: ' + why)
    return out


def problems(d, prev=None):
    """올리면 안 되는 까닭 모두. 모양이 깨졌으면 그것만 알린다. 하나라도 있으면 기존 사이트를 그대로 둔다."""
    return policy(d) or quality(d, prev)


def quality(d, prev=None):
    """올리면 안 될 만큼 비어 있거나 직전 배포본보다 오래된 결과를 걸러 낸다."""
    c, f = d['counts'], d['fetch']
    out = []
    if not d.get('market'):
        out.append('시장·테마 자료가 없습니다')
    r = d.get('rotation') or {}
    if not r.get('sectors') or not r.get('lineDates') or not isinstance(r.get('rows'), list) or (r.get('rules') or {}).get('ver') != sm.ROT_RULES['ver']:
        out.append('로테이션 자료가 없거나 형식이 다릅니다')
    if c['sectorsCompared'] < 40 or c['stage2Analyzed'] < 20:
        out.append('비교한 업종 {}개, 분석한 종목 {}개로 너무 적습니다'.format(c['sectorsCompared'], c['stage2Analyzed']))
    if f['failures'] > f['requests'] * MAX_FAIL:
        out.append('조회 {}건 중 {}건 실패'.format(f['requests'], f['failures']))
    h = (f.get('byHost') or {}).get(CORE) or {}
    if h.get('failures', 0) > h.get('requests', 0) * MAX_CORE_FAIL:      # 수급·업종·테마가 모두 여기서 온다
        out.append('{} 조회 {}건 중 {}건 실패'.format(CORE, h['requests'], h['failures']))
    n = len((d.get('market') or {}).get('themes') or [])
    if d.get('market') and n < sm.MIN_THEMES:
        out.append('테마가 {}개뿐입니다'.format(n))
    if prev and prev.get('schemaVersion') == d.get('schemaVersion'):
        for k, name in (('tradeDay', '시세 기준일'), ('flowDate', '수급 기준일')):
            if (d.get(k) or '') < (prev.get(k) or ''):
                out.append('{}이 직전 배포본보다 오래됐습니다({} < {})'.format(name, d.get(k), prev[k]))
        a, b = (len((((x.get('market') or {}).get('universe') or {}).get('rows')) or []) for x in (d, prev))
        if a < b * 0.9:
            out.append('전 종목 수가 직전 배포본 {}개에서 {}개로 줄었습니다'.format(b, a))
    return out


V7_AUX_FILES = ('links.json', 'calendar.json', 'disclosures.json', 'taiwan-monthly.json')


def build(data, out, repo='', force=False, prev=None, sync=None, aux=''):
    bad = policy(data) or ([] if force else quality(data, prev))
    if bad:
        raise SystemExit('사이트를 만들지 않았습니다: ' + ' / '.join(bad))
    pub = sm.public_copy(data)
    bad = policy(pub) + (['모든 기업 수급이 공개본에서 빠졌습니다'] if data.get('flow') is not None and pub.get('flow') is None else []) + ['7판 자료가 공개본에서 빠지거나 바뀌었습니다({})'.format(k) for k in sm.v7_lost(data, pub)]
    if bad:
        raise SystemExit('공개본이 약속한 모양이 아닙니다: ' + ' / '.join(bad))
    left = sorted(set(banned_keys(pub)))
    if left:
        raise SystemExit('공개하면 안 되는 항목이 남아 있습니다: ' + ', '.join(left[:10]))
    with open(os.path.join(HERE, '.github', 'workflows', WORKFLOW), encoding='utf-8') as f:
        times = schedule(f.read())
    with open(os.path.join(HERE, 'dashboard.html'), encoding='utf-8') as f:
        page = f.read()
    url, git = '', ''
    if repo:
        owner, name = repo.split('/')
        url, git = 'https://{}.github.io/{}/'.format(owner.lower(), name), 'https://github.com/' + repo
    stamp = re.sub(r'\D', '', data['generatedAtKst'])
    today, app = sm.ymd(sm.now_kst()), hashlib.sha256(page.encode('utf-8')).hexdigest()[:10]      # app: 화면 코드의 판. 바뀌면 열어 둔 화면이 다시 연다
    cfg = {'static': True, 'stamp': stamp, 'app': app, 'schedule': times, 'holidays': sorted(h for h in sm.KRX_HOLIDAYS if h >= today)}
    if git:
        cfg.update(repoUrl=git, workflowUrl='{}/actions/workflows/{}'.format(git, WORKFLOW))
    if sync:
        cfg['sync'] = sync
    files = {'index.html': index_page(page, cfg, url), '404.html': not_found(url), 'data.json': sm.dump_json(pub), 'icon.svg': svg(),
             'version.json': json.dumps({'generatedAtKst': data['generatedAtKst'], 'tradeDay': data['tradeDay'], 'stamp': stamp, 'app': app}),
             'manifest.webmanifest': json.dumps({'name': NAME, 'short_name': '주도업종', 'description': DESC, 'lang': 'ko', 'start_url': './', 'scope': './', 'display': 'standalone', 'background_color': '#ffffff', 'theme_color': '#ffffff',
                                                 'icons': [{'src': 'icon-{}.png'.format(n), 'sizes': '{0}x{0}'.format(n), 'type': 'image/png', 'purpose': p} for n in (192, 512) for p in ('any', 'maskable')]}, ensure_ascii=False)}
    files.update({'icon-{}.png'.format(n): png(n) for n in (180, 192, 512)})
    os.makedirs(out, exist_ok=True)
    for k, v in files.items():
        with open(os.path.join(out, k), 'wb') as f:
            f.write(v if isinstance(v, bytes) else v.encode('utf-8'))
    sizes = {k: len(v if isinstance(v, bytes) else v.encode('utf-8')) for k, v in files.items()}
    for name in V7_AUX_FILES:
        for cand in [os.path.join(aux, name) if aux else '', os.path.join(HERE, name)]:
            if cand and os.path.isfile(cand):
                raw = open(cand, 'rb').read()
                with open(os.path.join(out, name), 'wb') as f:
                    f.write(raw)
                sizes[name] = len(raw)
                break
    return sizes


def self_test():
    import unittest

    class T(unittest.TestCase):
        def test_schedule(self):
            self.assertEqual(schedule("- cron: '47 14 * * 1-5'\n  timezone: Asia/Seoul\n - cron: '7 9 * * 1-5'"), ['09:07', '14:47'])

        def test_workflow_uses_korean_time(self):
            with open(os.path.join(HERE, '.github', 'workflows', WORKFLOW), encoding='utf-8') as f:
                t = f.read()
            n = len(re.findall(r'^\s*- cron:', t, re.M))
            self.assertTrue(n and n == len(schedule(t)) == len(re.findall(r"^\s*timezone: '?Asia/Seoul'?", t, re.M)))

        def test_csp_matches_scripts(self):
            p = index_page('<head><!--HEAD--></head><script>\r\nlet a=1;\r\n</script>', {'x': '</script><b>'}, 'https://a.github.io/b/')
            s = re.findall(r'<script>(.*?)</script>', p, re.S)
            self.assertEqual(len(s), 2)
            for x in s:
                self.assertIn(base64.b64encode(hashlib.sha256(x.encode()).digest()).decode(), p.split('script-src')[1].split(';')[0])
            self.assertNotIn('\r', p)

        def test_sync_conf(self):
            v = {'key': 'AIza' + 'x' * 35, 'project': 'radar-1a2b', 'client': '123-abc.apps.googleusercontent.com'}
            self.assertEqual(sync_conf(json.dumps(dict(v, appId='버림'))), v)
            self.assertEqual([sync_conf(x) for x in (None, '', ' ')], [None] * 3)
            old, sys.stderr = sys.stderr, io.StringIO()
            try:
                self.assertEqual([sync_conf(x) for x in ('{', '[]', '{}', json.dumps(dict(v, client='evil.example.com')), json.dumps(dict(v, project='a/../b')))], [None] * 5)
                self.assertEqual(sys.stderr.getvalue().count('주의'), 5)
            finally:
                sys.stderr = old
            on, off = [index_page('<head><!--HEAD--></head>', c, '').split('connect-src ')[1].split(';')[0] for c in ({'sync': v}, {})]
            self.assertEqual((on, off), (' '.join(["'self'"] + SYNC_HOSTS), "'self'"))

        def test_png(self):
            b = png(180)
            self.assertEqual(struct.unpack('>II', b[16:24]), (180, 180))
            raw = zlib.decompress(b[b.index(b'IDAT') + 4:-16])
            self.assertEqual(len(raw), 180 * (180 * 3 + 1))
            self.assertEqual(tuple(raw[100 * 541 + 1 + 22 * 180 // 32 * 3:][:3]), RED)

        def test_banned(self):
            self.assertEqual(list(banned_keys({'a': [{'target': 1}, {'b': {'fy': []}}]})), ['/a/target', '/a/b/fy'])

        def test_problems(self):
            def uni(codes):
                return {'cols': list(sm.UNI_COLS), 'rows': [[c] + [None] * (len(sm.UNI_COLS) - 1) for c in codes]}
            many = ['{:05d}0'.format(i) for i in range(2100)]
            d = {'schemaVersion': sm.SCHEMA_VERSION, 'params': {'oscPct': 25.0}, 'rotation': {'sectors': [0], 'rows': [], 'lineDates': [0], 'rules': sm.ROT_RULES}, 'market': {}, 'counts': {'sectorsCompared': 70, 'stage2Analyzed': 120}, 'fetch': {'requests': 100, 'failures': 11}}
            self.assertEqual(len(problems(d)), 2)
            d['market'], d['fetch']['failures'] = {'themes': [0] * 260, 'universe': uni(many[:1800])}, 10
            d.update(tradeDay='2027-01-04', flowDate='2026-12-30')
            self.assertEqual(problems(d), [])
            self.assertEqual(problems(d, d), [])
            self.assertEqual([len(problems(dict(d, rotation=r))) for r in (None, {'sectors': []}, dict(d['rotation'], rules={'ver': 4}), dict(d['rotation'], rows=None), dict(d['rotation'], lineDates=[]))], [1] * 5)
            self.assertEqual(problems(d, {'schemaVersion': -1, 'tradeDay': '2099-01-01'}), [])      # 형식이 바뀐 배포본과는 견주지 않는다
            p = dict(d, tradeDay='2027-01-05', flowDate='2027-01-04', market={'universe': uni(many)})
            self.assertEqual(len(problems(d, p)), 3)
            # 모든 기업 수급: 없으면 지나가고, 있으면 시장 목록과 한 곳도 빠짐없이 맞아야 한다
            ok = [42, 41.7, 38.3, 0, 1, 0, 6, -0.35, 3, 2, -3, 0.051, 0.123, 0.312, 0.441, None, 0.02145, '.' * 20 + 'A3w' * 13 + 'b']
            codes = ['000010', '0147B0', '000030']
            f = {'ver': sm.FLOW_VER, 'asOf': '2026-12-30', 'oscPct': 25.0, 'need': sm.FLOW_NEED, 'days': sm.SERIES_DAYS, 'asked': 3, 'missed': 0, 'reused': 0, 'cols': list(sm.FLOW_COLS), 'rows': {'000010': ok, '0147B0': ['short', 41], '000030': ['halt']}}
            e = dict(d, flow=f, market={'themes': [0] * 260, 'universe': uni(codes)})
            self.assertEqual((problems(e), problems(dict(d, flow=None))), ([], []))
            less = {k: v for k, v in f['rows'].items() if k != '000030'}
            row = lambda v: dict(f, rows=dict(less, **{'000030': v}))
            broken = [dict(e, flow=x) for x in (
                dict(f, ver=2), dict(f, ver=True), dict(f, cols=f['cols'][1:]), dict(f, rows=less), dict(f, rows=dict(f['rows'], x=['halt'])), row(['왜']), row(['date', '2026-02-31']), row(ok[:-1]), row(ok[:-1] + ['<' * 60]), row(ok[:-2] + [0, ok[-1]]),
                row(ok[:8] + [None] + ok[9:]), dict(f, asOf='2026-12-29'), dict(f, extra=1), dict(f, oscPct=30.0), dict(f, oscPct=float('nan')), dict(f, reused=4), {}, [])]
            broken += [dict(e, market=None), dict(e, params={}), dict(e, params={'oscPct': 20.0}), dict(e, schemaVersion=-1)]
            broken += [dict(e, market=dict(e['market'], universe=x)) for x in (uni(codes + codes[:1]), uni(codes[:2] + ['INVALID-CODE']), dict(uni(codes), extra=1), {'cols': sm.UNI_COLS + ['closeBy'], 'rows': [r + [1] for r in uni(codes)['rows']]}, None)]
            # 7판 칸: 없으면 지나가고, 있으면 시장 목록·기준일과 맞아야 한다
            day, f5 = {'date': '2026-12-30', 'final': True}, {'ver': 1, 'asOf': '2026-12-30', 'rows': {'000010': [55, None, 0]}}
            month, sold = {'date': '2026-12-30', 'open': False, 'rows': [['2026-12', 0.1, 0.1]]}, {'freq': '월간 통계', 'asOf': '2026-11', 'period': '2026-11', 'late': False}
            body = dict(e, live=False, consensusAsOf='2026-12-30', exports=[sold], rotation=dict(d['rotation'], mood={'months': {'TIP': month, 'QQQ': None}}))
            at = {'kr': {'price': {'date': '2027-01-04', 'final': True}, 'flow': day, 'consensus': day}, 'us': {'index': None, 'months': {'TIP': dict(day, month='2026-12')}}, 'export': {'monthly': {'date': '2026-11', 'period': '2026-11', 'final': True, 'late': False, 'mixed': False}}}
            seven = dict(body, flow5=f5, asOf=at)
            self.assertEqual(problems(seven), [])
            broken += [dict(seven, flow5=x) for x in (dict(f5, ver=True), dict(f5, raw=1), dict(f5, asOf='2026-12-29'), dict(f5, asOf='2026-02-31'), dict(f5, rows={'999990': [1, 0, 0]}), dict(f5, rows={'0147B0': [1, 0, 0]}), dict(f5, rows={'000030': [1, 0, 0]}),
                                                     dict(f5, rows={'000010': [101, 0, 0]}), dict(f5, rows={'000010': [1, True, 0]}), dict(f5, rows={'000010': [1.0, 0, 0]}), dict(f5, rows=[]), {}, [])]
            broken += [dict(seven, asOf=x) for x in (dict(at, memo=1), dict(at, kr=dict(at['kr'], flow=dict(day, date='2026-12-29'))), dict(at, us={'index': day, 'months': {'TIP': day}}), dict(at, export={'비밀': day}), dict(at, kr=dict(at['kr'], price=dict(day, final=1))), [], '비밀',
                                                     dict(at, kr=dict(at['kr'], flow=dict(day, final=False))), dict(at, kr=dict(at['kr'], consensus=dict(day, date='1900-01-01'))), dict(at, us=dict(at['us'], months=dict(at['us']['months'], SPY=dict(day, month='2026-12')))),
                                                     dict(at, us=dict(at['us'], months={'TIP': dict(day, month='[1234,5678]')})), dict(at, export={'monthly': dict(at['export']['monthly'], period='RAW_678')}), dict(at, export={'monthly': dict(at['export']['monthly'], late=0)}))]
            # 본문과 기준일 묶음이 함께 틀린 것도 막는다
            broken += [dict(x, asOf=sm.asof_meta(x)) for x in (dict(seven, consensusAsOf='2026-02-31'), dict(seven, exports=[dict(sold, period='RAW_678')]), dict(seven, exports=[dict(sold, asOf='2026-13', period='2026-13')]),
                                                              dict(seven, rotation=dict(seven['rotation'], mood={'months': {'SPY': month}})), dict(seven, rotation=dict(seven['rotation'], mood={'months': {'TIP': dict(month, rows=[['[1234,5678]', 0, 0]])}})))]
            broken += [dict(e, market=dict(e['market'], industries=[{'id': '1', 'name': '가', 'n': 3, 'above60': [1, 2, 3, 4]}])), dict(e, market=dict(e['market'], themeGroups=[['보안', ['55']]]))]
            thin = dict(e, counts={'sectorsCompared': 1, 'stage2Analyzed': 0})
            keep = sm.public_copy
            try:
                for force in (False, True):      # 모양이 깨진 자료는 --force로도 지나가지 못한다
                    for bad in broken:
                        self.assertEqual(len(problems(bad)), 1, bad)
                        with self.assertRaisesRegex(SystemExit, '사이트를 만들지 않았습니다'):
                            build(bad, '/없는 폴더', force=force)
                    for spoil in (lambda x: dict(x, flow=None), lambda x: dict(x, flow=dict(f, rows=less)), lambda x: dict(x, market=dict(e['market'], universe=uni(codes[:2])))):
                        sm.public_copy = spoil      # 공개본을 만드는 사이에 수급이 사라지거나 줄었다
                        with self.assertRaisesRegex(SystemExit, '공개본이 약속한 모양이 아닙니다'):
                            build(e, '/없는 폴더', force=force)
                    for k, v in (('flow5', None), ('flow5', dict(f5, rows={})), ('asOf', None)):
                        sm.public_copy = lambda x: dict(x, **{k: v})      # 7판 칸이 조용히 사라지거나 줄었다
                        with self.assertRaisesRegex(SystemExit, '공개본이 약속한 모양이 아닙니다.*7판 자료가 공개본에서'):
                            build(seven, '/없는 폴더', force=force)
                    for k in ('target', 'gaugeMarks', 'osc5d'):
                        sm.public_copy = lambda x: dict(x, market=dict(x['market'], **{k: {}}))
                        with self.assertRaisesRegex(SystemExit, '공개하면 안 되는 항목'):
                            build(e, '/없는 폴더', force=force)
                    with self.assertRaisesRegex(SystemExit, '공개하면 안 되는 항목' if force else '너무 적습니다'):      # 수집이 모자란 것만 --force로 지나간다
                        build(thin, '/없는 폴더', force=force)
            finally:
                sm.public_copy = keep
            d['market'] = {'themes': [0] * 9, 'universe': uni(codes)}
            d['fetch']['byHost'] = {CORE: {'requests': 100, 'failures': 9}}
            self.assertEqual(len(problems(d)), 2)
    r = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(T))
    return 0 if r.wasSuccessful() else 1


def main():
    for s in (sys.stdout, sys.stderr):
        if hasattr(s, 'reconfigure'):
            s.reconfigure(encoding='utf-8', errors='replace')
    p = argparse.ArgumentParser(description='계산 결과로 공개용 정적 사이트를 만든다')
    p.add_argument('--data', default=os.path.join(HERE, 'data', 'dashboard_data.json'))
    p.add_argument('--out', default=os.path.join(HERE, 'site'))
    p.add_argument('--repo', default=os.environ.get('GITHUB_REPOSITORY', ''), help='소유자/저장소 이름')
    p.add_argument('--prev', default='', help='직전 배포본 data.json. 이보다 오래되거나 크게 줄었으면 만들지 않는다')
    p.add_argument('--aux', default='', help='7판 보조 JSON(calendar/disclosures/taiwan-monthly/links) 폴더')
    p.add_argument('--force', action='store_true', help='자료가 부족해도 만든다(시험용). 모양이 깨진 자료와 공개하면 안 되는 항목은 그래도 막는다')
    p.add_argument('--trading-day', action='store_true')
    p.add_argument('--self-test', action='store_true')
    a = p.parse_args()
    if a.self_test:
        return self_test()
    if a.trading_day:
        n = sm.now_kst()
        print('run=' + ('false' if n.weekday() > 4 or sm.ymd(n) in sm.KRX_HOLIDAYS else 'true'))
        return 0
    with open(a.data, encoding='utf-8') as f:
        try:
            data = sm.strict_json(f.read())
        except ValueError as ex:
            raise SystemExit('사이트를 만들지 않았습니다: 계산 결과를 읽지 못했습니다({})'.format(ex))
    conf, p = os.environ.get('SYNC_CONFIG', ''), os.path.join(HERE, 'sync.json')      # 깃허브에서는 저장소 변수, 내 컴퓨터에서는 올리지 않는 sync.json
    if not conf and os.path.exists(p):
        with open(p, encoding='utf-8-sig') as f:
            conf = f.read()
    size = build(data, a.out, a.repo, a.force, sm.read_json(a.prev) if a.prev else None, sync_conf(conf), a.aux)
    print('{} 계산분으로 사이트를 만들었습니다: {}'.format(data['generatedAtKst'], ', '.join('{} {:,}B'.format(k, v) for k, v in size.items())))
    return 0


if __name__ == '__main__':
    sys.exit(main())
