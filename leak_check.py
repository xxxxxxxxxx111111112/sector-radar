"""공개본에 테마 구성을 알려 주는 항목이 있는지, 수급(flow · flow5)과 기준일(asOf) 계약, 중첩된 칸의 이름, 역산 위험을 점검한다. 예약 실행(update.yml)이 배포 직전에 부른다.

사용: python leak_check.py LOCAL.json PUBLIC.json

테마에는 기간별·상황별 평균, 오른 종목 비율, 종목 수(10 이상일 때), 종목이 많은 업종의 이름만 있어야 한다.
업종 이름은 그 업종 기업이 10곳 이상일 때만 싣는다. 평균만으로 구성을 추측할 수 없다는 증명은 아니다.
엔진(sector_muse.py)의 검사를 부르지 않고 따로 적었다. 엔진의 검사가 틀려도 여기서 한 번 더 걸리게 하려는 것이다.
"""
import json, math, re, statistics as st, sys
from datetime import date
sys.stdout.reconfigure(encoding='utf-8')


def once(pairs):      # 기본 해석기는 겹친 이름의 앞의 값을 말없이 버린다. 파일에는 남으므로 거부한다
    d = dict(pairs)
    if len(d) != len(pairs):
        raise ValueError('같은 이름의 칸이 두 번 있음')
    return d


def number(x):
    raise ValueError('JSON에 없는 수 ' + x)


def same(a, b):      # 자료형까지 같은가. 파이썬은 True와 1을 같다고 한다
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(same(v, b[k]) for k, v in a.items())
    return len(a) == len(b) and all(map(same, a, b)) if isinstance(a, list) else a == b


try:
    L, P = [json.loads(open(p, encoding='utf-8').read(), object_pairs_hook=once, parse_constant=number) for p in sys.argv[1:3]]
except (OSError, ValueError) as ex:
    print('파일을 읽지 못함:', ex)
    sys.exit(1)
U, c = P['market']['universe']['rows'], {k: i for i, k in enumerate(P['market']['universe']['cols'])}
T = {t['id']: t['m'] for t in L['market']['themes']}
pool = [x[c['ind']] for x in U]
bad = [t['id'] for t in P['market']['themes'] if set(t) != {'id', 'name', 'r', 'up', 'c', 'n', 'ind'} or any(pool.count(k) < 10 for k in t['ind']) or any(not isinstance(k, int) for k in t['ind'])
       or (t['n'] is None) != (len(T.get(t['id'], [])) < 10) and t['id'] in T or t['n'] is None and any(x is not None for x in t['up']) or any(x is not None and round(x, 1) != x for x in t['r'])]
print('테마', len(P['market']['themes']), '| 허용하지 않은 항목이 있는 테마', len(bad), bad[:5], '| 업종 이름이 있는 테마', sum(bool(t['ind']) for t in P['market']['themes']), '| 이름이 실린 업종의 후보 기업 수 최소', min((pool.count(k) for t in P['market']['themes'] for k in t['ind']), default='없음'))


def err(name, v):
    if not v:
        return print(name, '견줄 값이 없음')
    a = [abs(x - y) / x * 100 for x, y in v]
    print(name, len(v), '개, 원 단위까지 맞은 것', sum(x == round(y) for x, y in v), '오차 중앙값 %.2f%%, 가장 작은 쪽 10%% %.3f%%' % (st.median(a), sorted(a)[len(a) // 10]))


A, B = [{r['code']: r for r in d['rotation']['rows']} for d in (L, P)]
q = [(k, A[k]['chart']['c'], B[k]) for k in A if A[k]['chart'] and A[k]['chart']['c'][-1] == A[k]['price']]
err('차트의 상대값 × 현재가', [(x, y * b['price'] / 100) for _, a, b in q for x, y in zip(a[:-1], b['chart']['c']) if x and y])
err('현재가 ÷ 기간 등락률', [(a[-1 - n], b['price'] / (1 + b['ret%d' % n] / 100)) for _, a, b in q for n in (1, 5, 20, 60) if a[-1 - n] and b['ret%d' % n] is not None])

# 모든 기업 수급(flow): 정해 둔 항목, 열, 글자, 길이만 있고 시장 목록과 기업이 1:1로 맞는가. 하루하루의 순매수 수량은 없어야 한다
COLS = ['fill', 'pct', 'p3', 'st', 'up', 'flip', 'rsn', 'z', 'run', 'runF', 'runI', 'f5', 'i5', 'f20', 'i20', 'm120', 'max', 'osc']
WIDE = {'fill': (0, 100), 'pct': (0, 100), 'p3': (0, 100), 'st': (0, 3), 'up': (0, 1), 'flip': (0, 3), 'rsn': (1, 7), 'run': (-20, 20), 'runF': (-20, 20), 'runI': (-20, 20),
        'z': (-8, 8), 'f5': (-1e4, 1e4), 'i5': (-1e4, 1e4), 'f20': (-1e4, 1e4), 'i20': (-1e4, 1e4), 'm120': (-100, 100000), 'max': (0, 1e5)}
INT = {'fill', 'st', 'up', 'flip', 'rsn', 'run', 'runF', 'runI', 'm120'}
DIG = {'pct': 1, 'p3': 1, 'z': 2, 'f5': 3, 'i5': 3, 'f20': 3, 'i20': 3, 'max': 5}
WHY = {'halt': 1, 'nodata': 1, 'fetch': 1, 'date': 2, 'short': 2, 'gap': 2}
UNI = ['code', 'name', 'ind', 'mkt', 'cap', 'price', 'r1', 'r5', 'r20', 'r60', 'hi52', 'rs', 'val', 'f5', 'f20']
num = lambda v: type(v) in (int, float) and math.isfinite(v)
count = lambda v: type(v) is int and v >= 0


def day(v):
    try:
        return bool(re.fullmatch(r'[0-9]{4}-[0-9]{2}-[0-9]{2}', v) and date.fromisoformat(v))
    except (TypeError, ValueError):
        return False


def uni_bad(u):      # 시장 목록: 약속한 15열, 모든 줄의 칸 수, 겹치지 않는 6자리 코드
    e = []
    if set(u) != {'cols', 'rows'} or u['cols'] != UNI:
        e.append('열이 다름')
    if any(len(r) != len(UNI) for r in u['rows']):
        e.append('칸 수가 다른 줄')
    k = [r[0] for r in u['rows']]
    if len(set(k)) != len(k) or not all(isinstance(c, str) and re.fullmatch('[0-9A-Z]{6}', c) for c in k):
        e.append('코드가 겹치거나 형식이 다름')
    return e


def flow_bad(f, codes):
    if f is None:
        return ['없음'] if L.get('flow') else []
    e = []
    if set(f) != {'ver', 'asOf', 'oscPct', 'need', 'days', 'asked', 'missed', 'reused', 'cols', 'rows'}:
        return ['허용하지 않은 항목이나 빠진 항목 %s' % sorted(f)]
    if f['cols'] != COLS or [type(f[k]) for k in ('ver', 'need', 'days')] != [int] * 3 or (f['ver'], f['need'], f['days']) != (1, 80, 60):
        return ['열이나 판 번호가 다름']
    if set(f['rows']) != set(codes) or len(codes) != len(set(codes)):
        e.append('시장 목록과 기업이 다름: %d / %d' % (len(f['rows']), len(codes)))
    if not day(f['asOf']) or f['asOf'] != P['flowDate']:
        e.append('기준일')
    if not num(f['oscPct']) or not 5 <= f['oscPct'] <= 50 or f['oscPct'] != P['params']['oscPct']:
        e.append(('과매도 기준', f['oscPct'], P['params']['oscPct']))
    if not all(count(f[k]) for k in ('asked', 'missed', 'reused')) or f['missed'] + f['reused'] > len(codes):
        e.append('조회 횟수')
    for c, v in f['rows'].items():
        if not re.fullmatch(r'[0-9A-Z]{6}', c):
            e.append((c, '번호'))
        if not isinstance(v, list) or not v:
            e.append((c, '줄의 모양'))
            continue
        if isinstance(v[0], str):
            if len(v) != WHY.get(v[0]) or len(v) == 2 and not (day(v[1]) if v[0] == 'date' else type(v[1]) is int and 0 < v[1] < f['need']):
                e.append((c, v[:2]))
            continue
        if len(v) != len(COLS):
            e.append((c, '칸 수', len(v)))
            continue
        r = dict(zip(COLS, v))
        bars = r['osc'].lstrip('.') if isinstance(r['osc'], str) else ''
        if not isinstance(r['osc'], str) or len(r['osc']) != 60 or not re.fullmatch('[A-Za-w0-9]{21,60}', bars):
            e.append((c, '그림 글자'))
        elif not r['max'] and set(bars) != {'3'}:
            e.append((c, '크기가 0인데 막대가 있음'))
        for k, x in r.items():
            if k == 'osc' or x is None and k in ('up', 'm120'):      # 80일 넘게 이어진 기업이라 나머지는 비어 있을 수 없다
                continue
            if not num(x) or k in INT and type(x) is not int or k in DIG and round(x, DIG[k]) != x or k in WIDE and not WIDE[k][0] <= x <= WIDE[k][1]:
                e.append((c, k, x))
    return e


def flow5_bad(f5, codes):      # 5일합 참고 게이지: 수급을 계산한 기업에만 [채움, 방향, 낮은 구간] 세 칸. 모자란 것은 괜찮지만 원본과 다르면 안 된다
    if f5 is None:
        return ['flow5 없음'] if L.get('flow5') else []
    if not isinstance(f5, dict) or set(f5) != {'ver', 'asOf', 'rows'} or type(f5['ver']) is not int or f5['ver'] != 1:
        return ['flow5 최상위 형식 오류']
    if not isinstance(f5['rows'], dict):
        return ['flow5 rows 형식 오류']
    e, uni, calc = [], set(codes), (P.get('flow') or {}).get('rows')
    if not day(f5['asOf']) or f5['asOf'] != P['flowDate']:
        e.append('flow5 기준일 불일치')
    for c, v in f5['rows'].items():
        if c not in uni or not re.fullmatch(r'[0-9A-Z]{6}', c):
            e.append(('flow5', c, '코드'))
        elif not (isinstance(v, list) and len(v) == 3 and type(v[0]) is int and 0 <= v[0] <= 100 and (v[1] is None or type(v[1]) is int and v[1] in (0, 1)) and type(v[2]) is int and v[2] in (0, 1)):
            e.append(('flow5', c, v))
        elif calc is not None and len(calc.get(c) or ()) != len(COLS):
            e.append(('flow5', c, '수급을 계산하지 못한 기업'))
    if not same(f5, L.get('flow5')):
        e.append('공개본의 5일합 수급이 원본과 다름')
    return e


def must(ok, what):
    if not ok:
        raise ValueError(what)


def asof_want(d):      # 본문의 날짜와 기간을 확인하면서 기준일 묶음을 다시 만든다. 없는 날짜나 약속과 다른 기간이 있으면 ValueError
    must(type(d['live']) is bool, '장중 여부')
    must(day(d['tradeDay']) and day(d['flowDate']) and (d['consensusAsOf'] is None or day(d['consensusAsOf'])), '국내 기준일')
    us = [x for x in (d.get('market') or {}).get('us') or [] if x.get('date')]
    must(all(day(x['date']) for x in us), '미국 지수 날짜')
    months, export = {}, {}
    for k, v in (((d.get('rotation') or {}).get('mood') or {}).get('months') or {}).items():
        must(k in ('TIP', 'QQQ'), '모르는 월봉')
        if v and v.get('rows'):
            must(day(v['date']) and v['rows'][-1][0] == v['date'][:7], '월봉의 달')
            months[k] = {'date': v['date'], 'month': v['date'][:7], 'final': not v.get('open')}
    for x in d.get('exports') or []:
        early = '잠정' in x['freq']
        must(day(x['asOf'] if early else x['asOf'] + '-01') and x['period'] == ('%s 1~%d일' % (x['asOf'][:7], int(x['asOf'][8:])) if early else x['asOf']), '수출 기간')
        export.setdefault('tenDay' if early else 'monthly', []).append(x)
    for k, v in export.items():
        new = max(x['asOf'] for x in v)
        export[k] = {'date': new, 'period': next(x['period'] for x in v if x['asOf'] == new), 'final': k == 'monthly', 'late': any(bool(x.get('late')) for x in v), 'mixed': len({x['period'] for x in v}) > 1}
    return {'kr': {'price': {'date': d['tradeDay'], 'final': not d['live']}, 'flow': {'date': d['flowDate'], 'final': True}, 'consensus': {'date': d['consensusAsOf'], 'final': True}},
            'us': {'index': {'date': max(x['date'] for x in us), 'final': not any(x.get('live') for x in us)} if us else None, 'months': months}, 'export': export}


def asof_bad(a):      # 자료별 기준일: 공개본의 본문에서 다시 만든 것, 그리고 원본의 것과 자료형까지 모두 같아야 한다
    if a is None:
        return ['asOf 없음'] if L.get('asOf') else []
    try:
        good = same(a, asof_want(P))
    except (AttributeError, IndexError, KeyError, TypeError, ValueError) as ex:
        return ['asOf의 바탕이 되는 본문이 약속과 다름(%s: %s)' % (type(ex).__name__, str(ex)[:40])]
    return ([] if good else ['asOf가 본문과 다름']) + ([] if same(a, L.get('asOf')) else ['공개본의 기준일 묶음이 원본과 다름'])


TOP = set('schemaVersion krxOk generatedAtKst elapsedSec tradeDay nextTradeDay live session flowDate consensusAsOf exportAsOf params benchmark counts rsDates oscDates histDates rotation board market flow flow5 asOf '
          'sectors excludedSectors stocks excludedStocks picks alternates exports priceCheck fetch warnings gaps oscCheck sources disclaimer public'.split())
real, text, flag = lambda v: v is None or num(v), lambda v: v is None or isinstance(v, str) and len(v) <= 200, lambda v: type(v) is bool
ROW = {k: real for k in ('n', 'excessPct', 'hitPct', 't')}
TEST = {'signals': count, 'h5': ROW, 'h10': ROW, 'h20': ROW}
# 중첩된 칸: 이름과 값의 종류. 없는 칸은 괜찮고 모르는 칸은 안 된다. 목록은 [한 줄의 모양]
SUB = {
    'params': {**{k: num for k in 'lookback rf topSectors oscPct deepPct minCapEok minValueEok oscWindow mansfieldDays weightCapPct indexMembers'.split()}, 'weights': {k: num for k in ('rs', 'sortino', 'flow')}, 'oscParams': [count]},
    'counts': {k: count for k in 'industries sectorsCompared sectorsExcluded leaders stage2Analyzed stage2Excluded turn deep gradeA gradeB consensusCovered'.split()},
    'exportAsOf': {'tenDay': text, 'monthly': text, 'officialApi': flag}, 'fetch': {'requests': count, 'failures': count}, 'priceCheck': {'checked': count, 'mismatched': count},
    'benchmark': {k: {x: real for x in ('close', 'ret1', 'ret5', 'ret20', 'ret60')} for k in ('KOSPI', 'KOSDAQ')}, 'sources': [{k: text for k in ('what', 'name', 'url')}],
    'oscCheck': {'generatedAtKst': text, 'stocks': count, 'from': text, 'to': text, 'used': text, 'note': text, 'rows': [{'params': text, 'signFlipPct': real, 'turn': TEST, 'deep': TEST}]}}


def sub_bad(v, want, path):
    if isinstance(want, dict):
        if not isinstance(v, dict):
            return [path + ' 모양이 다름']
        return [path + '에 허용하지 않은 칸 ' + str(k)[:30] for k in v if k not in want] + [x for k in v if k in want for x in sub_bad(v[k], want[k], path + '.' + k)]
    if isinstance(want, list):
        return [x for i, y in enumerate(v) for x in sub_bad(y, want[0], '%s[%d]' % (path, i))] if isinstance(v, list) else [path + ' 모양이 다름']
    return [] if want(v) else [path + ' 값의 종류가 다름']


f, f5 = P.get('flow'), P.get('flow5')
fb = uni_bad(P['market']['universe']) + flow_bad(f, [x[0] for x in U])
if L.get('flow') and f and any(not same(f['rows'].get(c), v) for c, v in L['flow']['rows'].items()):
    fb.append('공개본의 수급이 원본과 다름')
print('수급 묶음', '없음' if f is None else '%d곳(계산 %d, 못 함 %d)' % (len(f['rows']), sum(len(v) > 2 for v in f['rows'].values()), sum(len(v) < 3 for v in f['rows'].values())), '| 문제', len(fb), fb[:5])
f5b = flow5_bad(f5, [x[0] for x in U]) + asof_bad(P.get('asOf'))
print('5일합 수급과 기준일', '없음' if f5 is None else '%d곳' % len(f5.get('rows') or ()), '| 문제', len(f5b), f5b[:5])
nb = ['모르는 맨 위 항목 ' + str(k)[:30] for k in sorted(set(P) - TOP)] + [x for k, want in SUB.items() if P.get(k) is not None for x in sub_bad(P[k], want, k)]
print('중첩된 칸의 이름과 종류', len(SUB), '묶음 | 문제', len(nb), nb[:5])
extra = sorted(k for k in P if re.search('flow', k, re.I))
print('이름에 flow가 든 맨 위 항목', extra)
sys.exit(bool(bad or fb or f5b or nb or set(extra) - {'flow', 'flowDate', 'flow5'}))
