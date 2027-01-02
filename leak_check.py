"""공개본에 테마 구성을 알려 주는 항목이 있는지, 수급(flow · flow5) 계약과 역산 위험을 점검한다.

사용: python leak_check.py LOCAL.json PUBLIC.json
"""
import json, re, statistics as st, sys
sys.stdout.reconfigure(encoding='utf-8')
L, P = [json.load(open(p, encoding='utf-8')) for p in sys.argv[1:3]]
U, c = P['market']['universe']['rows'], {k: i for i, k in enumerate(P['market']['universe']['cols'])}
T = {t['id']: t['m'] for t in L['market']['themes']}
pool = [x[c['ind']] for x in U]
bad = [t['id'] for t in P['market']['themes'] if set(t) != {'id', 'name', 'r', 'up', 'c', 'n', 'ind'} or any(pool.count(k) < 10 for k in t['ind']) or any(not isinstance(k, int) for k in t['ind'])
       or (t['n'] is None) != (len(T.get(t['id'], [])) < 10) and t['id'] in T or t['n'] is None and any(x is not None for x in t['up']) or any(x is not None and round(x, 1) != x for x in t['r'])]
print('테마', len(P['market']['themes']), '| 허용하지 않은 항목이 있는 테마', len(bad), bad[:5], '| 업종 이름이 있는 테마', sum(bool(t['ind']) for t in P['market']['themes']), '| 이름이 실린 업종의 후보 기업 수 최소', min(pool.count(k) for t in P['market']['themes'] for k in t['ind']))


def err(name, v):
    if not v:
        print(name, '0 개')
        return
    a = [abs(x - y) / x * 100 for x, y in v]
    print(name, len(v), '개, 원 단위까지 맞은 것', sum(x == round(y) for x, y in v), '오차 중앙값 %.2f%%, 가장 작은 쪽 10%% %.3f%%' % (st.median(a), sorted(a)[len(a) // 10]))


A, B = [{r['code']: r for r in d['rotation']['rows']} for d in (L, P)]
q = [(k, A[k]['chart']['c'], B[k]) for k in A if A[k]['chart'] and A[k]['chart']['c'][-1] == A[k]['price']]
err('차트의 상대값 × 현재가', [(x, y * b['price'] / 100) for _, a, b in q for x, y in zip(a[:-1], b['chart']['c']) if x and y])
err('현재가 ÷ 기간 등락률', [(a[-1 - n], b['price'] / (1 + b['ret%d' % n] / 100)) for _, a, b in q for n in (1, 5, 20, 60) if a[-1 - n] and b['ret%d' % n] is not None])

COLS = ['fill', 'pct', 'p3', 'st', 'up', 'flip', 'rsn', 'z', 'run', 'runF', 'runI', 'f5', 'i5', 'f20', 'i20', 'm120', 'max', 'osc']
WIDE = {'fill': (0, 100), 'pct': (0, 100), 'p3': (0, 100), 'st': (0, 3), 'up': (0, 1), 'flip': (0, 3), 'rsn': (1, 7), 'run': (-20, 20), 'runF': (-20, 20), 'runI': (-20, 20)}
INT = {'fill', 'st', 'up', 'flip', 'rsn', 'run', 'runF', 'runI', 'm120'}
DIG = {'pct': 1, 'p3': 1, 'z': 2, 'f5': 3, 'i5': 3, 'f20': 3, 'i20': 3, 'max': 5}
WHY = {'halt': 1, 'nodata': 1, 'fetch': 1, 'date': 2, 'short': 2, 'gap': 2}
num = lambda v: isinstance(v, (int, float)) and not isinstance(v, bool)


def flow_bad(f, codes):
    if f is None:
        return ['없음'] if L.get('flow') else []
    e = []
    if set(f) != {'ver', 'asOf', 'oscPct', 'need', 'days', 'asked', 'missed', 'reused', 'cols', 'rows'}:
        e.append('허용하지 않은 항목 %s' % sorted(f))
    if f['cols'] != COLS or f['ver'] != 1:
        return e + ['열이나 판 번호가 다름']
    if set(f['rows']) != set(codes) or len(codes) != len(set(codes)):
        e.append('시장 목록과 기업이 다름: %d / %d' % (len(f['rows']), len(codes)))
    if not re.fullmatch(r'\d{4}-\d\d-\d\d', f['asOf']) or f['asOf'] != P['flowDate']:
        e.append('기준일')
    for c, v in f['rows'].items():
        if not re.fullmatch(r'[0-9A-Z]{6}', c):
            e.append((c, '번호'))
        if len(v) <= 2:
            if not v or v[0] not in WHY or len(v) != WHY[v[0]] or len(v) == 2 and not (re.fullmatch(r'\d{4}-\d\d-\d\d', str(v[1])) if v[0] == 'date' else type(v[1]) is int and 0 <= v[1] < f['need']):
                e.append((c, v))
            continue
        if len(v) != len(COLS):
            e.append((c, '칸 수', len(v)))
            continue
        r = dict(zip(COLS, v))
        if not isinstance(r['osc'], str) or not re.fullmatch(r'[.A-Za-w0-9]{60}', r['osc']) or r['osc'][-1] == '.':
            e.append((c, '그림 글자'))
        for k, x in r.items():
            if k == 'osc' or x is None and k in ('up', 'run', 'runF', 'runI', 'f5', 'i5', 'f20', 'i20', 'm120', 'z'):
                continue
            if not num(x) or k in INT and x != int(x) or k in DIG and round(x, DIG[k]) != x or k in WIDE and not WIDE[k][0] <= x <= WIDE[k][1]:
                e.append((c, k, x))
    return e


def flow5_bad(f5, codes):
    if f5 is None:
        return []
    e = []
    if not isinstance(f5, dict) or set(f5) != {'ver', 'asOf', 'rows'} or f5['ver'] != 1:
        return ['flow5 최상위 형식 오류']
    if not isinstance(f5['asOf'], str) or f5['asOf'] != P['flowDate']:
        e.append('flow5 기준일 불일치')
    uni = set(codes)
    if not isinstance(f5['rows'], dict):
        return e + ['flow5 rows 형식 오류']
    for code, v in f5['rows'].items():
        if code not in uni or not re.fullmatch(r'[0-9A-Z]{6}', code):
            e.append(('flow5', code, '코드'))
        elif not (isinstance(v, list) and len(v) == 3 and type(v[0]) is int and 0 <= v[0] <= 100 and v[1] in (None, 0, 1) and v[2] in (0, 1)):
            e.append(('flow5', code, v))
    return e


codes_all = [x[0] for x in U]
f = P.get('flow')
f5 = P.get('flow5')
fb = flow_bad(f, codes_all)
f5b = flow5_bad(f5, codes_all)
print('수급 묶음', '없음' if f is None else '%d곳(계산 %d, 못 함 %d)' % (len(f['rows']), sum(len(v) > 2 for v in f['rows'].values()), sum(len(v) < 3 for v in f['rows'].values())), '| 문제', len(fb), fb[:5])
print('5일합 수급', '없음' if f5 is None else '%d곳' % len(f5['rows']), '| 문제', len(f5b), f5b[:5])
extra = sorted(k for k in P if re.search('flow', k, re.I))
print('이름에 flow가 든 맨 위 항목', extra)
sys.exit(bool(bad or fb or f5b or set(extra) - {'flow', 'flowDate', 'flow5'}))
