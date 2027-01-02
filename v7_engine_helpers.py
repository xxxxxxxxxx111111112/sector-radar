#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""7판 엔진 모듈 (Claude Opus 5.6): 3단계 결측 구분, 조업일수 보정, 시점 메타, 테마 16묶음, 업종 60일선 확산도와 수급 요약.

  python -B -X utf8 v7_engine_helpers.py --self-test            # 단위 시험(test_v7_engine.py)
  python -B -X utf8 v7_engine_helpers.py --patch IN.py OUT.py   # 감사 수정이 끝난 6판 sector_muse.py에 합친 사본을 OUT.py로 쓴다(IN은 고치지 않는다)
  python -B -X utf8 v7_engine_helpers.py --leak LOCAL.json PUBLIC.json   # 공개본 누출 검사(tests/leak.py 뒤에 이어 부른다)

'V7 시작'과 'V7 끝' 사이가 엔진에 그대로 들어가는 부분이다. 새 조회는 없고 표준 라이브러리만 쓴다.
그 위의 몇 줄은 이 파일만 따로 돌릴 때 쓰는 엔진 함수의 사본이며, 시험에서 엔진 원본과 같은지 확인한다.
"""
import hashlib
import json
import math
import os
import re
import sys
from datetime import date, datetime, timedelta

FINANCIAL_SECTORS = {'은행', '증권', '생명보험', '손해보험', '카드', '기타금융', '창업투자'}
OSC_WINDOW, OSC_PARAMS, THEME_OPEN = 60, (12, 26, 9), 10
FLOW_COLS = ['fill', 'pct', 'p3', 'st', 'up', 'flip', 'rsn', 'z', 'run', 'runF', 'runI', 'f5', 'i5', 'f20', 'i20', 'm120', 'max', 'osc']


def mean(v):
    return sum(v) / len(v)


def rnd(x, d=2):
    return None if x is None or not math.isfinite(x) else round(float(x), d)


def dash(n):
    return '{:04d}-{:02d}-{:02d}'.format(n // 10000, n // 100 % 100, n % 100) if n else None


def real_date(v):
    """'2026-12-30'처럼 적힌 실제 달력 날짜인가."""
    if not isinstance(v, str) or not re.fullmatch('[0-9]{4}-[0-9]{2}-[0-9]{2}', v):
        return False
    try:
        return bool(datetime(int(v[:4]), int(v[5:7]), int(v[8:])))
    except ValueError:
        return False


def ema(v, n):
    k = 2.0 / (n + 1)
    out, e = [], None
    for x in v:
        e = x if e is None else e + k * (x - e)
        out.append(e)
    return out


def pct_rank(window, x):
    less = sum(1 for v in window if v < x)
    eq = sum(1 for v in window if v == x)
    return (less + 0.5 * eq) / len(window) * 100


# >>> V7 시작
# =====================================================================
# 7판: 결측 구분, 조업일수, 시점, 테마 묶음, 업종 확산도
# =====================================================================
# --- 조업일수: 평일 1일, 토요일 0.5일, 일요일과 공휴일 0일. 관세청이 10일·20일 보도자료에 적는 조업일수와 같은 셈이다
# 해마다 공휴일(대체공휴일, 선거일, 임시공휴일, 근로자의 날 포함)을 월일로 적는다. 표에 없는 해는 추정하지 않고 비운다
CUSTOMS_OFF = {
    2025: '0101 0127 0128 0129 0130 0301 0303 0501 0505 0506 0603 0606 0815 1003 1005 1006 1007 1008 1009 1225',
    2026: '0101 0216 0217 0218 0301 0302 0501 0505 0524 0525 0603 0606 0717 0815 0817 0924 0925 0926 1003 1005 1009 1225',
    2027: '0101 0206 0207 0208 0209 0301 0501 0503 0505 0513 0606 0717 0719 0815 0816 0914 0915 0916 1003 1004 1009 1011 1225 1227'}
DAILY_WHY = {'noyoy': '전년 같은 기간 값이 없음', 'nocal': '조업일수 표에 없는 해', 'nodate': '기간을 읽지 못함'}


def customs_days(ym, end=None):
    """연월(202612)의 1일부터 end일까지(비우면 말일까지) 조업일수. 공휴일 표에 없는 해는 None."""
    y, m = ym // 100, ym % 100
    if y not in CUSTOMS_OFF:
        return None
    off, last = set(CUSTOMS_OFF[y].split()), (date(y + m // 12, m % 12 + 1, 1) - timedelta(days=1)).day
    n = 0.0
    for k in range(1, min(end or last, last) + 1):
        w = date(y, m, k).weekday()
        n += 0 if w == 6 or '{:02d}{:02d}'.format(m, k) in off else 0.5 if w == 5 else 1
    return n


def export_daily(x):
    """수출 품목 하나의 하루 평균 기준 증감률 칸. 보도자료의 공식 조업일수(workDays)가 이미 있으면 그것을, 없으면 달력으로 센 값을 쓴다.

    yoyDailyPct: 조업일수를 맞춘 전년 대비 %, workDays: {prev, now}, workSrc: official | calendar, dailyWhy: 비어 있으면 그 이유.
    """
    g = re.fullmatch(r'(\d{4})-(\d\d)(?:-(\d\d))?', str(x.get('asOf') or ''))
    out = {'yoyDailyPct': None, 'workDays': None, 'workSrc': None, 'dailyWhy': None}
    if not g:
        return dict(out, dailyWhy='nodate')
    ym, end = int(g.group(1) + g.group(2)), int(g.group(3) or 0)
    whole = not end or (date(ym // 100, ym % 100, end) + timedelta(days=1)).day == 1      # 말일까지면 윤년의 2월도 말일끼리 견준다
    w, src = x.get('workDays') if x.get('workSrc') != 'calendar' else None, 'official'
    if not w:
        a, b = [customs_days(k, None if whole else end) for k in (ym - 100, ym)]
        w, src = {'prev': a, 'now': b} if a and b else None, 'calendar'
    if not w:
        return dict(out, dailyWhy='nocal')
    out.update(workDays=w, workSrc=src)
    if x.get('yoyPct') is None:
        return dict(out, dailyWhy='noyoy')
    return dict(out, yoyDailyPct=rnd(((1 + x['yoyPct'] / 100) * w['prev'] / w['now'] - 1) * 100, 1))


def fill_daily_yoy(items):
    """모든 수출 품목에 하루 평균 기준 증감률을 채운다. items를 고치고 돌려준다. '수출 증가' 판정은 지금처럼 원래 증감률로 한다."""
    for k, x in items.items():
        items[k] = dict(x, **export_daily(x))
    return items


# --- 3단계: 해당 없음, 미확인, 나빠짐을 나눠 적는다. 점수와 등급의 셈은 바꾸지 않는다
STAGE3_FULL = {'consensus': 35, 'export': 25, 'turn': 20, 'fin': 20}
EXP_TEXT = {'na': '해당 없음(통관 수출이 아닌 업종)', 'missing': '미확인', 'up': '증가', 'down': '감소'}
CS_TEXT = {'missing': '미확인', 'up': '상향', 'flat': '변화 없음', 'down': '하향'}


def stage3_states(r):
    """3단계 기업 하나의 상태. 점수 0점이 '나쁨'인지 '모름'인지 '해당 없음'인지 가른다.

    expState: na(내수·서비스 업종) | missing(품목을 못 정했거나 통계를 못 받음) | up | down(0% 포함)
    csState: missing(추정치나 추이가 없음) | up | flat(엇갈림 포함) | down
    weights: 항목마다 실제로 채점한 배점. gradedWeight: 그 합. gradedCount: [채점한 항목 수, 해당하는 항목 수]
    peer: 같은 잣대로 견줄 수 있는 묶음. note: 등급 옆에 붙일 한 줄
    """
    c, e, fi = r['consensus'], r['export'], r['financials']
    x = e.get('primary')
    exp = 'na' if e.get('kind') in ('domestic', 'service') else 'missing' if not x or x.get('yoyPct') is None else 'up' if x['yoyPct'] > 0 else 'down'
    cs = {'up': 'up', 'down': 'down', 'flat': 'flat', 'mixed': 'flat'}.get(c.get('status'), 'missing') if c.get('covered') else 'missing'
    w = {'consensus': 0, 'export': 25 if exp in ('up', 'down') else 0, 'turn': 20 if r.get('status') in ('turn', 'deep') else 0, 'fin': 0}
    if c.get('covered'):
        p = next((v for v in c.get('fy') or [] if v.get('year') == c.get('primaryYear')), None) or {}
        w['consensus'] = (14 if p.get('opRev3m') is not None or p.get('opRev3mNote') else 0) + (9 if p.get('opRev1m') is not None or p.get('opRev1mNote') else 0) \
            + (6 if p.get('opYoY') is not None else 0) + (6 if (c.get('target') or {}).get('chg3m') is not None else 0)
    w['fin'] = (8 if fi.get('op') is not None else 0) + (6 if fi.get('ni') is not None else 0) + (6 if r.get('sector') in FINANCIAL_SECTORS or fi.get('debtRatio') is not None else 0)
    count = [cs != 'missing', exp in ('up', 'down'), fi.get('ok') is not None] + ([True] if w['turn'] else [])
    lack = [n for n, bad in (('컨센서스', cs == 'missing'), ('수출', exp == 'missing'), ('재무', fi.get('ok') is None)) if bad]
    note = ', '.join((['수출 해당 없음'] if exp == 'na' else []) + ([' · '.join(lack) + ' 미확인'] if lack else []))
    return {'expState': exp, 'csState': cs, 'weights': w, 'gradedWeight': sum(w.values()), 'gradedCount': [sum(count), len(count) - (exp == 'na')],
            'peer': ('c' if cs != 'missing' else '-') + {'na': 'n', 'missing': '-'}.get(exp, 'e'), 'missing': lack, 'note': note or None}


PEER_TEXT = {'ce': '컨센서스와 수출을 모두 확인한 기업', 'cn': '컨센서스를 확인했고 수출은 해당 없는 기업', 'c-': '컨센서스만 확인한 기업', '-e': '수출만 확인한 기업', '-n': '수출이 해당 없고 컨센서스가 없는 기업', '--': '컨센서스와 수출을 모두 확인하지 못한 기업'}


def stage3_peers(rows):
    """목록 안에서 같은 잣대로 채점한 기업끼리의 점수 순위 [몇 위, 몇 곳 가운데]. 목록 순서와 등급은 그대로 둔다."""
    for p in {r['state3']['peer'] for r in rows}:
        v = [r for r in rows if r['state3']['peer'] == p]
        for r in v:
            r['state3']['peerRank'] = [1 + sum(1 for q in v if (q['score3'] or 0) > (r['score3'] or 0)), len(v)]


def rank_peers(rows, picks, alts):
    """목록에서 늦게 빠진 기업이 있어도 비교 순위가 남은 목록과 맞게 다시 낸다. rows: 2단계 기업, picks·alts: 종목 코드."""
    by = {r['code']: r for r in rows if r.get('state3')}
    for v in (picks, alts):
        stage3_peers([by[c] for c in v if c in by])
    return True


# --- 시점: 국내 시세, 국내 수급, 미국, 수출이 서로 다른 날의 자료임을 나눠 적는다
def asof_meta(d):
    """화면 머리에 쓸 기준일 묶음. 이미 계산한 결과(d)만 읽는다. final이 False면 진행 중이거나 잠정치다."""
    m, mood, ex = d.get('market') or {}, (d.get('rotation') or {}).get('mood') or {}, d.get('exports') or []
    us = [x for x in m.get('us') or [] if x.get('date')]
    out = {'kr': {'price': {'date': d.get('tradeDay'), 'final': not d.get('live')}, 'flow': {'date': d.get('flowDate'), 'final': True}, 'consensus': {'date': d.get('consensusAsOf'), 'final': True}},
           'us': {'index': {'date': max(x['date'] for x in us), 'final': not any(x.get('live') for x in us)} if us else None, 'months': {}}, 'export': {}}
    for k, v in (mood.get('months') or {}).items():
        if v and v.get('rows'):
            out['us']['months'][k] = {'date': v['date'], 'month': v['rows'][-1][0], 'final': not v.get('open')}
    for k, pick in (('tenDay', lambda x: '잠정' in x['freq']), ('monthly', lambda x: '잠정' not in x['freq'])):
        v = [x for x in ex if pick(x)]
        if v:
            new = max(v, key=lambda x: x['asOf'])
            out['export'][k] = {'date': new['asOf'], 'period': new['period'], 'final': k == 'monthly', 'late': any(x.get('late') for x in v), 'mixed': len({x['period'] for x in v}) > 1}
    return out


ASOF_MONTHS = ('TIP', 'QQQ')      # 시황에서 월봉을 보는 두 종목(mood_view)


def strict_json(text):
    """JSON을 읽되 한 묶음 안에 같은 이름이 두 번 있거나 NaN·Infinity가 있으면 ValueError. 기본 해석기는 앞의 값을 말없이 버려서, 읽은 뒤의 검사로는 파일에 적힌 것을 다 볼 수 없다."""
    def once(pairs):
        d = dict(pairs)
        if len(d) != len(pairs):
            raise ValueError('같은 이름의 칸이 두 번 있습니다')
        return d

    def number(x):
        raise ValueError('JSON에 없는 수({})'.format(x))
    return json.loads(text, object_pairs_hook=once, parse_constant=number)


def same_json(a, b):
    """자료형까지 같은가. 파이썬은 True와 1, 1과 1.0을 같다고 하므로 따로 견준다."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(same_json(v, b[k]) for k, v in a.items())
    return len(a) == len(b) and all(map(same_json, a, b)) if isinstance(a, list) else a == b


def asof_source_problem(d):
    """기준일 묶음의 바탕이 되는 본문의 날짜와 기간이 실제로 있는 것인가. 원본과 묶음이 함께 틀리면 둘을 견주는 것만으로는 잡지 못한다."""
    m, mood = d.get('market') or {}, (d.get('rotation') or {}).get('mood') or {}
    if type(d.get('live')) is not bool or not real_date(d.get('tradeDay')) or not real_date(d.get('flowDate')) or d.get('consensusAsOf') is not None and not real_date(d['consensusAsOf']):
        return '국내 시세·수급·컨센서스 기준일'
    if not all(real_date(x['date']) for x in m.get('us') or [] if x.get('date')):
        return '미국 지수 날짜'
    for k, v in (mood.get('months') or {}).items():
        if k not in ASOF_MONTHS or v and v.get('rows') and not (real_date(v['date']) and v['rows'][-1][0] == v['date'][:7]):
            return '월봉({})'.format(str(k)[:20])
    for x in d.get('exports') or []:
        day = x['asOf'] if '잠정' in x['freq'] else str(x['asOf']) + '-01'
        if not real_date(day) or x['period'] != ('{} 1~{}일'.format(day[:7], int(day[8:])) if '잠정' in x['freq'] else x['asOf']):
            return '수출 기간({})'.format(str(x['period'])[:20])
    return None


def asof_problem(a, d):
    """기준일 묶음이 본문에서 다시 만든 것(asof_meta)과 내용과 자료형까지 모두 같은가. 다르면 그 이유 한 줄."""
    try:
        why, want = asof_source_problem(d), asof_meta(d)
    except (AttributeError, IndexError, KeyError, TypeError, ValueError) as ex:
        return '기준일 묶음을 본문에서 다시 만들 수 없음({})'.format(type(ex).__name__)
    return '기준일의 바탕 자료가 약속과 다름: ' + why if why else None if same_json(a, want) else '기준일 묶음이 본문과 다름'


# --- 실전 테마 16묶음: 네이버 테마 번호만으로 만든 이름표. 이름 조각이 맞지 않으면(번호가 다른 테마로 바뀌면) 그 테마를 뺀다
THEME_GROUPS_16 = [
    ('보안', [('55', '보안주(정보)')]), ('AI 소프트웨어', [('529', 'AI 챗봇'), ('276', '클라우드')]), ('의료 AI', [('543', '의료AI')]), ('로봇', [('505', '로봇'), ('587', '로봇')]),
    ('화장품·미용', [('110', '화장품'), ('513', '미용')]), ('태양광·ESS', [('191', '태양광'), ('329', 'ESS')]), ('AI 전력', [('123', '전력설비'), ('178', '전선')]), ('반도체 소재·부품', [('14', '반도체 재료')]),
    ('우주항공', [('200', '우주항공')]), ('방산', [('144', '방위산업')]), ('2차전지', [('64', '2차전지')]), ('원전', [('205', '원자력'), ('401', '원자력')]),
    ('조선·기자재', [('30', '조선'), ('94', '조선기자재')]), ('반도체 기판·MLCC', [('608', '기판'), ('287', 'PCB'), ('405', 'MLCC')]), ('반도체 장비', [('12', '반도체 장비')]), ('HBM', [('536', 'HBM')])]
# 업종의 성격을 말해 주지 않는 테마(지수·정책·자산·상장 시기·감염병·계절·행사). '이 섹터에 많은 테마'에서만 뺀다
THEME_SKIP = {'615', '567', '571', '568', '111', '592', '31', '436', '447', '448', '452', '467', '468', '546', '108', '285', '16', '417', '76', '266', '19', '82', '421', '422', '290', '121', '398', '591', '400'}
SECTOR_THEMES, THEME_SHARE = 3, 0.1      # 섹터마다 적는 테마 수, 섹터 기업의 이 비율(최소 3곳)은 속해 있어야 적는다


def theme_groups(themes):
    """[[묶음 이름, [테마 번호, …]], …]. 이미 있는 테마 줄을 묶기만 한다. 합집합 평균이나 기업 수를 새로 내지 않는다."""
    name = {t['id']: t['name'] for t in themes}
    return [[g, [i for i, key in v if key in name.get(i, '')]] for g, v in THEME_GROUPS_16]


def sector_themes(market):
    """{업종 id: [테마 번호 최대 3개]}. 섹터의 기업이 많이 속한 테마.

    공개판이 이미 알려 주는 쌍(테마에서 기업이 많은 업종 셋, 그 업종 기업이 THEME_OPEN곳 이상)에서만 고른다.
    고를 때만 소속 기업 수를 쓰고, 적는 순서는 이미 공개 중인 20일 등락률로 정해 어느 테마에 더 많은지는 알리지 않는다.
    """
    k20, pool = market['periods'].index(20), {}
    at = market['universe']['cols'].index('ind')
    for x in market['universe']['rows']:
        pool[x[at]] = pool.get(x[at], 0) + 1
    got = {}
    for t in market['themes']:
        for k, n, *_ in t.get('ic') or []:
            if t['id'] not in THEME_SKIP and pool.get(k, 0) >= THEME_OPEN and n >= max(3, pool[k] * THEME_SHARE):
                got.setdefault(k, []).append((-n, t['id'], t['r'][k20]))
    out = {}
    for k, v in got.items():
        top = sorted(v)[:SECTOR_THEMES]
        out[market['industries'][k]['id']] = [i for _, i, _ in sorted(top, key=lambda x: (x[2] is None, -rnd(x[2] or 0, 1), x[1]))]
    return out


def attach_themes(market, rotation):
    """market.themeGroups와 추세 섹터의 themes를 붙인다. 통과 여부 같은 판정은 붙이지 않는다."""
    market['themeGroups'] = theme_groups(market['themes'])
    by = sector_themes(market)
    for s in (rotation or {}).get('sectors') or []:
        s['themes'] = by.get(s['id'], [])
    return True


# --- 업종 안의 확산도: 이미 받아 둔 일봉과 모든 기업 수급만 쓴다
BREADTH_LINE, BREADTH_BACK, BREADTH_MIN = 60, 20, 10      # 평균선 길이, 견줄 과거(거래일), 이보다 적으면 화면에서 비율 없이 수만 적는다


def over_ma(c, e, n=BREADTH_LINE):
    """e번째 날 종가가 n일 평균선 위인가. 종가가 하루라도 비면(신규 상장, 거래정지) None."""
    w = c[e - n + 1:e + 1] if e - n + 1 >= 0 else []
    return w[-1] > mean(w) if len(w) == n and all(x and x > 0 for x in w) else None


def middle(v):
    v = sorted(v)
    n = len(v)
    return None if not n else v[n // 2] if n % 2 else (v[n // 2 - 1] + v[n // 2]) / 2.0


def sector_breadth(rows, closes, e, flow_rows=None):
    """업종 하나. rows: 기업 코드, closes: {코드: 달력에 맞춘 종가}, e: 기준일 번호, flow_rows: 6판 flow['rows'].

    above60: [60일선 위 기업, 유효 기업, 4주 전 위, 4주 전 유효], flowMed: 수급 채움의 가운데 값(0~100), flowPos5: [5일 외국인+기관 합계가 플러스인 기업, 유효 기업]
    """
    now, old = [[v for v in (over_ma(closes.get(c) or [], t) for c in rows) if v is not None] for t in (e, e - BREADTH_BACK)]
    f = [dict(zip(FLOW_COLS, r)) for r in ((flow_rows or {}).get(c) for c in rows) if isinstance(r, list) and len(r) == len(FLOW_COLS)]
    s5 = [x['f5'] + x['i5'] for x in f if x['f5'] is not None and x['i5'] is not None]
    med = middle([x['fill'] for x in f])
    return {'above60': [sum(now), len(now), sum(old), len(old)], 'flowMed': None if med is None else int(med + 0.5), 'flowPos5': [sum(1 for x in s5 if x > 0), len(s5)] if f else None}


def attach_breadth(market, uni, cal, flow_date, flow):
    """market.industries마다 확산도를 붙인다. 모든 기업 수급(flow)이 끝난 뒤에 부른다. 기준일은 수급 확정일이다."""
    cols = market['universe']['cols']
    at, e = cols.index('ind'), cal.index(flow_date)
    closes, mem = {s['code']: s.get('uc') or [] for s in uni}, {}
    for x in market['universe']['rows']:
        mem.setdefault(x[at], []).append(x[0])
    for k, x in enumerate(market['industries']):
        x.update(sector_breadth(mem.get(k, []), closes, e, (flow or {}).get('rows')))
    market['breadthAsOf'] = [dash(cal[e]), dash(cal[e - BREADTH_BACK]) if e >= BREADTH_BACK else None]
    return True


# --- 5일합식 오실레이터: 사전 등록 시험에서 추가 조건을 채우지 못해 판정에는 쓰지 않고 종목 상세의 참고 게이지로만 보여 준다
LOCAL_ONLY = ('osc5d', 'gaugeMarks')      # 공개 사본에서 어디에 있든 지우는 칸. gaugeMarks는 5일합을 낼 때 쓴 종가 이력의 식별값


def flow_osc_5d(days, flow, closes, shares, osc_pct):
    """5일 순매수 금액 ÷ 그날 시가총액(%)에 MACD를 적용한 값. {fill, up, low} 또는 None. 이어진 80거래일이 없으면 None.

    days: 수급 확정일로 끝나는 거래일, flow: {날짜: (외국인, 기관) 주식 수}, closes: {날짜: 종가}.
    """
    use = []
    for d in reversed(days[-120:]):
        if d not in (flow or {}) or not closes.get(d):
            break
        use.insert(0, d)
    if not shares or shares <= 0 or len(use) < OSC_WINDOW + 20:
        return None
    amt = [sum(flow[d]) * closes[d] for d in use]
    x = [sum(amt[i - 4:i + 1]) / (shares * closes[use[i]]) * 100 for i in range(4, len(use))]
    macd = [a - b for a, b in zip(ema(x, OSC_PARAMS[0]), ema(x, OSC_PARAMS[1]))]
    osc = [a - b for a, b in zip(macd, ema(macd, OSC_PARAMS[2]))]
    w = osc[-OSC_WINDOW:]
    return {'fill': int(round(pct_rank(w, w[-1]))), 'up': None if w[-1] == w[-2] else int(w[-1] > w[-2]), 'low': int(w[-1] < 0 and min(pct_rank(w, v) for v in w[-3:]) <= osc_pct)}


FLOW5_KEYS = ('ver', 'asOf', 'rows')


def gauge_closes(s, cal, end):
    """5일합에 쓰는 종가 [(날짜, 종가)]. 확정일부터 거꾸로 하루도 비지 않은 날만 최대 120거래일. 80거래일이 이어지지 않으면 값을 낼 수 없으므로 빈 목록이다."""
    c, e, out = s.get('uc') or [], cal.index(end), []
    for i in range(e, max(-1, e - 120), -1):
        if i >= len(c) or not c[i] or c[i] <= 0:
            break
        out.append((cal[i], c[i]))
    return out[::-1] if len(out) >= OSC_WINDOW + 20 else []


def close_mark(v):
    """종가 이력의 식별값. 하루라도 값이 고쳐지거나 빠지면 달라진다. 로컬 결과에만 둔다(LOCAL_ONLY)."""
    return hashlib.sha256(' '.join('{}:{:.4f}'.format(d, x) for d, x in v).encode()).hexdigest()[:16]


def gauge_before(P, old):
    """직전 결과에서 이어 쓸 수 있는 5일합 {코드: (줄, 종가 식별값)}. 기준일이나 과매도 기준이 다르거나 식별값이 없으면 넣지 않는다.

    공개본에는 식별값이 없으므로, 공개본을 직전 결과로 쓰는 깃허브 실행에서는 늘 비어 있고 그때는 원자료를 다시 받아 계산한다.
    """
    old = old if isinstance(old, dict) else {}
    f, was, marks = old.get('flow5'), old.get('flow'), (old.get('market') or {}).get('gaugeMarks')
    if not (isinstance(f, dict) and f.get('ver') == 1 and f.get('asOf') == dash(P['flowDate']) and isinstance(f.get('rows'), dict) and isinstance(was, dict) and was.get('oscPct') == P['osc_pct'] and isinstance(marks, dict)):
        return {}
    return {c: (v, marks[c]) for c, v in f['rows'].items() if c in marks and flow5_row_ok(v)}


def flow5_all(P, uni, market, old=None, flow=None):
    """5일합식 오실레이터를 모든 기업에 대해 계산(또는 같은 수급 기준일의 직전 값 재사용). 추가 네트워크 조회 0건.

    거래정지 기업, 모든 기업 수급(flow)이 값을 내지 못한 기업, 확정일까지 종가가 80거래일 이어지지 않는 기업에는 줄을 만들지 않는다.
    직전 값은 flow_all이 이번에 실제로 이어 쓴 기업(flowKept)이고 종가 이력이 그때와 같을 때만 쓴다. flow를 만들지 못했으면 이어 쓰지 않는다.
    계산에 쓴 종가의 식별값을 market.gaugeMarks에 적어 다음 계산이 견주게 한다.
    """
    if not market:
        return None
    days, past = [d for d in P['cal'] if d <= P['flowDate']], gauge_before(P, old)
    calc, by, stop = None if flow is None else flow['rows'], {s['code']: s for s in uni}, set(P.get('stop') or ())
    rows, marks = {}, {}
    for u in market['universe']['rows']:
        c, s = u[0], by.get(u[0])
        if not s or s.get('halt') or c in stop or calc is not None and len(calc.get(c) or ()) != len(FLOW_COLS):
            continue
        v = gauge_closes(s, P['cal'], P['flowDate'])
        if not v:
            continue
        mark = close_mark(v)
        if s.get('flow') and not s.get('flowFail') and (s.get('flowPages', 0) >= 2 or s.get('flowExhausted')):
            q = flow_osc_5d(days, s['flow'], dict(v), s.get('shares'), P['osc_pct'])
            if q:
                rows[c] = [q['fill'], q['up'], q['low']]
        elif calc is not None and s.get('flowKept') and past.get(c, (None, None))[1] == mark:
            rows[c] = list(past[c][0])
        if c in rows:
            marks[c] = mark
    market['gaugeMarks'] = marks
    return {'ver': 1, 'asOf': dash(P['flowDate']), 'rows': rows}


def flow5_row_ok(v):
    """[채움 0~100, 방향 0·1·없음, 낮은 구간 0·1]. 참·거짓이나 소수는 받지 않는다."""
    return isinstance(v, list) and len(v) == 3 and type(v[0]) is int and 0 <= v[0] <= 100 and (v[1] is None or type(v[1]) is int and v[1] in (0, 1)) and type(v[2]) is int and v[2] in (0, 1)


def flow5_problem(f, codes, flow_date=None):
    """5일합 수급 묶음이 깨졌으면 그 이유 한 줄. 멀쩡하면 None. 값을 낼 수 없는 기업은 줄이 없으므로 시장 목록보다 적을 수는 있어도 목록에 없는 기업이 있으면 안 된다."""
    if not isinstance(f, dict) or set(f) != set(FLOW5_KEYS) or type(f['ver']) is not int or f['ver'] != 1 or not isinstance(f['rows'], dict):
        return '5일합 수급 형식'
    if not real_date(f['asOf']) or flow_date is not None and f['asOf'] != flow_date:
        return '5일합 수급 기준일({})'.format(f['asOf'])
    over = set(f['rows']) - set(codes)
    if over:
        return '5일합 수급에 시장 목록에 없는 기업 {}곳'.format(len(over))
    return next(('5일합 수급 행({})'.format(c) for c, v in f['rows'].items() if not flow5_row_ok(v)), None)


def public_flow5(flow5, universe_codes, flow_date=None):
    """5일합식 참고 게이지의 공개용 사본 {ver:1, asOf, rows:{code:[fill,up,low]}}. 한 줄이라도 모양이 다르면 일부만 싣지 않고 None을 돌려준다(그러면 사이트 만들기가 멈춘다)."""
    codes = list(universe_codes)
    if not isinstance(flow5, dict):
        return None
    out = {k: flow5.get(k) for k in FLOW5_KEYS}
    if flow5_problem(out, codes, flow_date):
        return None
    return dict(out, rows={c: list(out['rows'][c]) for c in codes if c in out['rows']})


def strip_local_only(o):
    """로컬 전용 칸을 깊이와 관계없이 지운다."""
    if isinstance(o, dict):
        for k in LOCAL_ONLY:
            o.pop(k, None)
        for v in o.values():
            strip_local_only(v)
    elif isinstance(o, list):
        for v in o:
            strip_local_only(v)
    return o


def v7_problem(d):
    """7판에서 더한 칸의 모양이 약속과 다르면 그 이유 한 줄. 없거나 멀쩡하면 None(build_site.problems에서 쓴다)."""
    def pair(v, n):
        return isinstance(v, list) and len(v) == n and all(type(x) is int and x >= 0 for x in v) and all(a <= b for a, b in zip(v[::2], v[1::2]))
    m = d.get('market') or {}
    ids = {t['id'] for t in (m.get('themes') or []) if isinstance(t, dict) and 'id' in t}
    for x in m.get('industries') or []:
        if isinstance(x, dict) and 'above60' in x and not (pair(x['above60'], 4) and (x['flowMed'] is None or type(x['flowMed']) is int and 0 <= x['flowMed'] <= 100) and (x['flowPos5'] is None or pair(x['flowPos5'], 2)) and x['above60'][1] <= x['n']):
            return '업종 확산도({})'.format(x['name'])
    for g in m.get('themeGroups') or []:
        if not (isinstance(g, (list, tuple)) and len(g) == 2 and isinstance(g[0], str) and set(g[1]) <= ids):
            return '테마 묶음'
    for s in (d.get('rotation') or {}).get('sectors') or []:
        if isinstance(s, dict) and 'themes' in s and not (len(s['themes']) <= SECTOR_THEMES and set(s['themes']) <= ids):
            return '섹터 테마({})'.format(s['id'])
    for r in d.get('stocks') or []:
        s = r.get('state3') if isinstance(r, dict) else None
        if s and (s['expState'] not in EXP_TEXT or s['csState'] not in CS_TEXT or any((r['points'].get(k) or 0) > w + 1e-9 for k, w in s['weights'].items())):
            return '3단계 상태({})'.format(r['code'])
    f5, f = d.get('flow5'), d.get('flow')
    if f5 is not None:
        why = flow5_problem(f5, [x[0] for x in (m.get('universe') or {}).get('rows') or []], d.get('flowDate'))
        if why:
            return why
        if isinstance(f, dict) and any(len(f['rows'].get(c) or ()) != len(FLOW_COLS) for c in f5['rows']):
            return '5일합 수급에 모든 기업 수급을 계산하지 못한 기업이 있음'
    if d.get('asOf') is not None:
        return asof_problem(d['asOf'], d)
    return None


def v7_lost(d, pub):
    """공개본에서 사라졌거나 달라진 7판 칸의 이름. 7판 칸에는 숨길 것이 없으므로 원본 그대로 실려야 한다."""
    def part(v, *keys):
        return [[x.get(k) for k in keys] for x in v or [] if isinstance(x, dict)]

    def parts(x):
        m = x.get('market') or {}
        return {'5일합 수급': x.get('flow5'), '자료별 기준일': x.get('asOf'), '테마 묶음': m.get('themeGroups'), '업종 확산도': [m.get('breadthAsOf'), part(m.get('industries'), 'above60', 'flowMed', 'flowPos5')],
                '섹터 테마': part((x.get('rotation') or {}).get('sectors'), 'themes'), '3단계 상태': part(x.get('stocks'), 'state3', 'grade', 'gradeText'), '하루 평균 수출': part(x.get('exports'), 'yoyDailyPct', 'workDays', 'workSrc', 'dailyWhy')}
    a, b = parts(d), parts(pub)
    return [k for k in a if a[k] != b[k]]
# <<< V7 끝


# =====================================================================
# 누출 검사
# =====================================================================
def leak_v7(pub, local=None):
    """공개본에서 7판이 새로 알려 주는 것이 약속한 범위 안인가. 어긴 것의 목록을 돌려준다."""
    out, m = [], pub['market']
    T, ind = {t['id']: t for t in m['themes']}, [x['id'] for x in m['industries']]
    k20 = m['periods'].index(20)
    for s in (pub.get('rotation') or {}).get('sectors') or []:
        v = s.get('themes', [])
        if any(not isinstance(i, str) for i in v) or len(v) > 3 or len(set(v)) != len(v):
            out.append('섹터 {}: 테마 번호가 아닌 값이나 3개 초과'.format(s['id']))
        elif any(i not in T or ind.index(s['id']) not in T[i]['ind'] for i in v):
            out.append('섹터 {}: 아직 공개하지 않은 테마·업종 쌍'.format(s['id']))
        elif v != sorted(v, key=lambda i: (T[i]['r'][k20] is None, -(T[i]['r'][k20] or 0), i)):
            out.append('섹터 {}: 순서가 공개 등락률순이 아님(소속 수가 드러난다)'.format(s['id']))
        if set(s) & {'themeCount', 'themeN', 'themePass'}:
            out.append('섹터 {}: 소속 수나 통과 표시'.format(s['id']))
    for g in m.get('themeGroups') or []:
        if not (isinstance(g, list) and len(g) == 2 and isinstance(g[0], str) and isinstance(g[1], list) and all(i in T for i in g[1])):
            out.append('테마 묶음에 이름과 번호가 아닌 값: {}'.format(str(g)[:60]))
    text = json.dumps(pub, ensure_ascii=False)
    out += ['로컬 전용 칸 ' + k for k in LOCAL_ONLY if '"{}"'.format(k) in text]
    for x in m['industries']:
        if set(x) - {'id', 'name', 'group', 'n', 'rank', 'leader', 'r', 'up', 'c', 'above60', 'flowMed', 'flowPos5'}:
            out.append('업종 {}: 허용하지 않은 칸 {}'.format(x['name'], sorted(set(x))))
    for r in pub['stocks']:
        if set(r.get('state3') or {}) - {'expState', 'csState', 'weights', 'gradedWeight', 'gradedCount', 'peer', 'missing', 'note', 'peerRank'}:
            out.append('3단계 상태에 허용하지 않은 칸 ' + r['code'])
    if local is not None:
        a = {s['id']: s.get('themes') for s in local['rotation']['sectors']}
        if any(a[s['id']] != s.get('themes') for s in pub['rotation']['sectors']):
            out.append('로컬과 공개본의 섹터 테마가 다름')
    return out


# =====================================================================
# 6판 엔진에 합치기
# =====================================================================
PATCHES = [      # (찾을 글, 바꿀 글). 모두 정확히 한 번만 나와야 한다
    ("    reuse_exports(ctx, items, read_json(os.path.join(out_dir, 'dashboard_data.json')))\n",
     "    reuse_exports(ctx, items, read_json(os.path.join(out_dir, 'dashboard_data.json')))\n    fill_daily_yoy(items)\n"),
    ("    hits = sum(1 for k in ('consensus', 'export', 'turn') if ck[k])\n"
     "    if block:\n"
     "        g = 'X'\n"
     "    elif ck['fin'] and hits == 3:\n"
     "        g = 'A'\n"
     "    elif ck['fin'] and hits == 2:\n"
     "        g = 'B'\n"
     "    else:\n"
     "        g = 'C'\n"
     "    r['grade'] = g\n"
     "    r['gradeText'] = {'A': '세 조건 모두 충족', 'B': '세 조건 중 2개 충족', 'C': '1개 이하 충족 또는 재무 미달', 'X': '제외: KRX 경고·관리종목'}[g] + ('' if krx_ok or block else ' (KRX 경고 미확인)')\n",
     "    hits = sum(1 for k in ('consensus', 'export', 'turn') if ck[k])\n"
     "    exp_na = e.get('kind') in ('domestic', 'service')\n"
     "    if block:\n"
     "        g = 'X'\n"
     "    elif exp_na:\n"
     "        g = 'A' if ck['fin'] and hits == 2 else 'C'\n"
     "    elif ck['fin'] and hits == 3:\n"
     "        g = 'A'\n"
     "    elif ck['fin'] and hits == 2:\n"
     "        g = 'B'\n"
     "    else:\n"
     "        g = 'C'\n"
     "    r['grade'] = g\n"
     "    if exp_na and g == 'A':\n"
     "        r['gradeText'] = '적용 조건 모두 충족 (2/2 · 수출 해당 없음)' + ('' if krx_ok else ' (KRX 경고 미확인)')\n"
     "    else:\n"
     "        r['gradeText'] = {'A': '세 조건 모두 충족', 'B': '세 조건 중 2개 충족', 'C': '1개 이하 충족 또는 재무 미달', 'X': '제외: KRX 경고·관리종목'}[g] + ('' if krx_ok or block else ' (KRX 경고 미확인)')\n"),
    ("        score_stage3(r, r['status'] in ('turn', 'deep'), ctx.krx_ok and (r['disclosureOk'] or not ctx.krx_now_only))\n",
     "        score_stage3(r, r['status'] in ('turn', 'deep'), ctx.krx_ok and (r['disclosureOk'] or not ctx.krx_now_only))\n        r['state3'] = stage3_states(r)\n"),
    ("    show = picks + alt\n", "    stage3_peers(picks)\n    stage3_peers(alt)\n    show = picks + alt\n"),
    ("    flow = extra('모든 기업 수급 계산', lambda: flow_all(ctx, P, P['full'], market, old, must=reps), screen='수급 오실레이터') if market else None\n"
     "    extra('마지막 정지·수급 맞춤', settle, P, P.get('full'), rotation, rows2, exc2, picks, alts, screen='늦게 멈춘 기업을 뺀')\n",
     "    flow = extra('모든 기업 수급 계산', lambda: flow_all(ctx, P, P['full'], market, old, must=reps), screen='수급 오실레이터') if market else None\n"
     "    extra('마지막 정지·수급 맞춤', settle, P, P.get('full'), rotation, rows2, exc2, picks, alts, screen='늦게 멈춘 기업을 뺀')\n"
     "    extra('3단계 비교 순위 정리', rank_peers, rows2, picks, alts, screen='3단계 비교 순위')\n"
     "    flow5 = extra('5일합 수급 계산', flow5_all, P, P['full'], market, old, flow, screen='5일합 수급') if market else None\n"
     '    if market:\n'
     "        extra('업종 확산도 계산', attach_breadth, market, P['full'], P['cal'], P['flowDate'], flow, screen='업종 확산도')\n"
     "        extra('테마 묶음 정리', attach_themes, market, rotation, screen='테마 묶음')\n"),
    ("        'rotation': rotation, 'board': P.get('board'), 'market': market, 'flow': flow, 'sectors': rows1,",
     "        'rotation': rotation, 'board': P.get('board'), 'market': market, 'flow': flow, 'flow5': flow5, 'sectors': rows1,"),
    ("        'disclaimer': '공개 데이터 기반 정량 스크리닝 도구이며 매수 추천이 아닙니다.'}\n    return data\n",
     "        'disclaimer': '공개 데이터 기반 정량 스크리닝 도구이며 매수 추천이 아닙니다.'}\n    data['asOf'] = extra('기준일 정리', asof_meta, data, screen='기준일')\n    return data\n"),
    ("    d['flow'] = public_flow_all(d.get('flow'), [x[0] for x in m['universe']['rows']], (d.get('params') or {}).get('oscPct')) if m else None\n",
     "    d['flow'] = public_flow_all(d.get('flow'), [x[0] for x in m['universe']['rows']], (d.get('params') or {}).get('oscPct')) if m else None\n"
     "    if 'flow5' in d:\n"
     "        d['flow5'] = public_flow5(d['flow5'], [x[0] for x in m['universe']['rows']], d.get('flowDate')) if m else None\n"),
    ("'rotation', 'board', 'market', 'flow', 'sectors', 'excludedSectors',",
     "'rotation', 'board', 'market', 'flow', 'flow5', 'asOf', 'sectors', 'excludedSectors',"),
    ("    d['priceCheck'].pop('samples', None)\n    return d\n", "    d['priceCheck'].pop('samples', None)\n    return strip_local_only(d)\n")]
ANCHOR = '# =====================================================================\n# 전체 실행\n'


def v7_block():
    s = open(os.path.abspath(__file__), encoding='utf-8').read()
    return s[s.index('# >>> V7 시작\n') + len('# >>> V7 시작\n'):s.index('# <<< V7 끝\n')]


def patch_engine(src):
    """6판 sector_muse.py의 글을 받아 7판 블록을 끼운 글을 돌려준다. 자리가 하나라도 다르면 멈춘다."""
    src = src.replace('\r\n', '\n')
    if 'def flow_all(' not in src:
        raise SystemExit('6판 엔진이 아닙니다(flow_all 없음)')
    if 'def stage3_states(' in src:
        raise SystemExit('이미 합친 엔진입니다')
    for a, b in PATCHES + [(ANCHOR, v7_block() + '\n\n' + ANCHOR), ('from datetime import datetime, timedelta, timezone\n', 'from datetime import date, datetime, timedelta, timezone\n'), ('import html\n', 'import hashlib\nimport html\n')]:
        if src.count(a) != 1:
            raise SystemExit('합칠 자리를 찾지 못했습니다({}번 나옴): {}'.format(src.count(a), a.strip()[:90]))
        src = src.replace(a, b)
    return src


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[:1] == ['--self-test']:
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
        import test_v7_engine
        test_v7_engine.main(a[1:])
    elif a[:1] == ['--patch'] and len(a) == 3 and os.path.abspath(a[1]) != os.path.abspath(a[2]):
        out = patch_engine(open(a[1], encoding='utf-8', newline='').read())
        with open(a[2], 'w', encoding='utf-8', newline='\n') as f:
            f.write(out)
        print('썼습니다:', os.path.abspath(a[2]))
    elif a[:1] == ['--leak'] and len(a) == 3:
        try:
            L, P = [strict_json(open(p, encoding='utf-8').read()) for p in a[1:]]
        except (OSError, ValueError) as ex:
            sys.exit('7판 누출 검사: 파일을 읽지 못함({})'.format(ex))
        bad = leak_v7(P, L) + [x for x in [v7_problem(P)] if x]
        print('7판 누출 검사:', '이상 없음' if not bad else bad)
        sys.exit(bool(bad))
    else:
        print(__doc__)
        sys.exit(2)
