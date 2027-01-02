#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""주도업종 → 수급 빈집 → 수출·컨센서스 3단계 스크리너 (Python 3.8+, 표준 라이브러리만 사용).

공개 시세·통계만 조회한다. 계좌 조회와 주문 기능은 없다.
  python3 sector_muse.py --mode scan  --out-dir DIR                 # 1→2→3단계 전체 계산 후 JSON/CSV 저장
  python3 sector_muse.py --mode serve --out-dir DIR --port 8765     # 대시보드 + 실시간 업데이트 버튼용 서버
  python3 sector_muse.py --mode osc-check --out-dir DIR             # 오실레이터 파라미터별 과거 신호 점검
  python3 sector_muse.py --self-test                                # 내장 단위 테스트
"""
import argparse
import contextlib
import csv
import gzip
import hashlib
import html
import http.client
import io
import json
import math
import os
import re
import socket
import ssl
import sys
import threading
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from datetime import date, datetime, timedelta, timezone
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

SCHEMA_VERSION = 2
HERE = os.path.dirname(os.path.abspath(__file__))
PRICE_GAP = 0.10           # 야후 종가가 네이버 값과 이보다 더 다르면 야후의 분할·권리락 처리가 틀린 것으로 본다(정상 종목의 차이는 5% 안팎이 최대)
DAILY_LIMIT = 0.305        # 가격제한폭(30%)을 넘는 일간 변화는 권리락·병합 등으로 보고 지수 계산에서 제외
NXT_START = 20260914       # 이날부터 네이버 일봉 종가에 20시까지의 NXT 가격이 섞인다
WEIGHT_CAP = 0.30          # 업종지수에서 한 종목의 최대 비중
INDEX_MEMBERS = 12         # 1단계 업종지수·수급에 쓰는 업종별 시총 상위 종목 수
OSC_WINDOW = 60            # 오실레이터 백분위·Z 산출 구간
OSC_PARAMS = (12, 26, 9)
REV_MIN = 0.01             # 컨센서스가 이 비율(1%) 넘게 움직여야 상향·하향으로 본다
STAGE2_MAX_PER_SECTOR = 40
UNI_MIN_CAP = 500.0        # 억원. 업종 지도·테마·종목 목록에 넣는 최소 시총
GROUP_MIN = 3              # 테마·업종 평균을 낼 때 필요한 최소 종목 수
COND_DAYS = 120            # '시장 상황별' 성과를 재는 거래일 수
COND_MIN = 5               # 이보다 적은 날만 해당하는 상황은 평균을 내지 않는다
HIST_DAYS = 20             # 주도업종 순위를 되짚는 거래일 수
SERIES_DAYS = 60           # 종목 상세 화면의 주가·오실레이터 그림 길이
# 로테이션 화면
PASS, PASS_DAYS = 1.0, 60      # 추세가 있다고 보는 섹터 소르티노, 며칠째인지 되짚는 거래일 수
SECTOR_LINES, BREADTH_LINES = (10, 20, 50), (10, 20, 50, 120)      # 섹터지수를 견주는 이동평균선, 시황의 업종 폭에 쓰는 이동평균선
TARGETS, TARGET_VALUE = 5, 50.0      # 섹터마다 대표 기업 수, 20일 평균 거래대금 하한(억원)
LINE_DAYS, LINE_LOOK = (5, 8, 15, 20, 33, 45, 60, 120), 120      # 기업마다 그려 볼 이동평균선, 그리고 세는 거래일 수
FLOW_FINAL_HM = 1850      # 당일 기관·외국인 확정 수급을 쓰기 시작하는 시각
# 주말이 아닌 KRX 휴장일(2027년까지). 목록이 끝나면 주말만 건너뛴다.
KRX_HOLIDAYS = {20261225, 20261231, 20270101, 20270208, 20270209, 20270301, 20270503, 20270505, 20270513, 20270719,
                20270816, 20270914, 20270915, 20270916, 20271004, 20271011, 20271227, 20271231}

DEFAULTS = {
    'lookback': 60, 'rf': 3.0, 'top_sectors': 6, 'osc_pct': 25.0,
    'min_cap': 1000.0,     # 억원
    'min_value': 20.0,     # 억원, 20일 평균 정규장 거래대금
    'w_rs': 1.0, 'w_sortino': 1.0, 'w_flow': 1.0}
LIMITS = {
    'lookback': (20, 120), 'rf': (0.0, 20.0), 'top_sectors': (1, 15), 'osc_pct': (5.0, 50.0),
    'min_cap': (100.0, 100000.0), 'min_value': (1.0, 1000.0),
    'w_rs': (0.0, 10.0), 'w_sortino': (0.0, 10.0), 'w_flow': (0.0, 10.0)}
INT_PARAMS = ('lookback', 'top_sectors')


# =====================================================================
# 수출 품목과 업종·종목 매핑
# =====================================================================
# 관세청 10일 단위 잠정치: itemUsdAmtNN 순서 (공식 OpenAPI와 무역통계 누리집이 같은 필드를 쓴다)
TEN_DAY = [
    ('total', '전체 수출'), ('semi', '반도체'), ('steel', '철강제품'), ('car', '승용차'), ('petroleum', '석유제품'),
    ('mobile', '무선통신기기'), ('ship', '선박'), ('autoparts', '자동차부품'), ('computer', '컴퓨터 주변기기'),
    ('precision', '정밀기기'), ('appliance', '가전제품')]
# 관세청 월간 HS 통계: (키, 표시 이름, 더할 HS 코드, 뺄 HS 코드)
HS_ITEMS = [
    ('semiequip', '반도체 제조장비', ['8486'], []),
    ('display', '디스플레이 모듈', ['8524'], []),
    ('telecom', '통신기기', ['8517'], []),
    ('pcb', '인쇄회로기판', ['8534'], []),
    ('mlcc', '축전기(MLCC 포함)', ['8532'], []),
    ('battery', '이차전지(축전지)', ['8507'], []),
    ('cathode', '양극재 계열(산화금속산염)', ['2841'], []),
    ('transformer', '변압기·전력변환기', ['8504'], []),
    ('switchgear', '개폐기·배전반', ['8535', '8536', '8537'], []),
    ('cable', '전선·케이블', ['8544'], []),
    ('solar', '태양광 셀·모듈', ['854142', '854143'], []),
    ('genset', '발전설비(원자로·보일러·터빈·발전기)', ['8401', '8402', '8404', '8406', '8411', '8502'], []),
    ('machinery', '일반기계(컴퓨터·반도체장비 제외)', ['84'], ['8471', '8473', '8486']),
    ('construction', '건설기계·부품', ['8429', '8430', '8431'], []),
    ('robot', '산업용 로봇', ['842870', '847950'], []),
    ('defense', '무기·전차', ['93', '8710'], []),
    ('aero', '항공기·부품', ['88'], []),
    ('pharma', '의약품(바이오 포함)', ['3002', '3003', '3004'], []),
    ('medical', '의료기기', ['9018', '9019', '9021', '9022'], []),
    ('cosmetics', '화장품', ['3303', '3304', '3305', '3307'], []),
    ('chem', '석유화학(유기화학품·플라스틱)', ['29', '39'], []),
    ('nonferrous', '비철금속(구리·니켈·알루미늄·납·아연)', ['74', '75', '76', '78', '79'], []),
    ('food', '가공식품', ['16', '17', '18', '19', '20', '21'], []),
    ('ramen', '라면 등 파스타류', ['190230'], []),
    ('beverage', '음료·주류', ['22'], []),
    ('tobacco', '담배', ['24'], []),
    ('textile', '섬유·의류·신발', [str(x) for x in range(50, 65)], []),
    ('tire', '타이어', ['4011'], []),
    ('paper', '종이', ['48'], []),
    ('leisure', '완구·운동용품', ['95'], [])]

SECTOR_EXPORT = {
    '반도체와반도체장비': ['semi', 'semiequip'], '자동차': ['car'], '자동차부품': ['autoparts', 'tire'], '조선': ['ship'],
    '철강': ['steel'], '석유와가스': ['petroleum'], '화학': ['chem'], '비철금속': ['nonferrous'],
    '디스플레이장비및부품': ['display'], '디스플레이패널': ['display'], '핸드셋': ['mobile'], '통신장비': ['telecom'],
    '전자장비와기기': ['pcb', 'mlcc'], '전자제품': ['appliance'], '가정용기기와용품': ['appliance'],
    '컴퓨터와주변기기': ['computer'], '사무용전자제품': ['computer'], '전기제품': ['battery', 'cathode'],
    '전기장비': ['transformer', 'switchgear', 'cable'], '에너지장비및서비스': ['solar', 'genset'],
    '기계': ['machinery', 'construction', 'robot'], '우주항공과국방': ['defense', 'aero'],
    '제약': ['pharma'], '생물공학': ['pharma'], '생명과학도구및서비스': ['pharma'], '건강관리장비와용품': ['medical'],
    '화장품': ['cosmetics'], '가정용품': ['cosmetics'], '식품': ['food', 'ramen'], '음료': ['beverage'], '담배': ['tobacco'],
    '섬유,의류,신발,호화품': ['textile'], '종이와목재': ['paper'], '레저용장비와제품': ['leisure']}
SECTOR_DOMESTIC = {
    '은행', '증권', '생명보험', '손해보험', '카드', '기타금융', '창업투자', '건설', '부동산', '건축자재', '건축제품',
    '백화점과일반상점', '식품과기본식료품소매', '전문소매', '인터넷과카탈로그소매', '전기유틸리티', '가스유틸리티', '복합유틸리티',
    '무선통신서비스', '다각화된통신서비스', '광고', '교육서비스', '출판', '호텔,레스토랑,레저', '건강관리업체및서비스',
    '건강관리기술', '도로와철도운송', '운송인프라', '상업서비스와공급품', '다각화된소비자서비스', '문구류', '가구'}
SECTOR_SERVICE = {
    '게임엔터테인먼트', '방송과엔터테인먼트', '소프트웨어', 'IT서비스', '양방향미디어와서비스', '항공사', '해운사', '항공화물운송과물류'}
FINANCIAL_SECTORS = {'은행', '증권', '생명보험', '손해보험', '카드', '기타금융', '창업투자'}
# 업종 기본값보다 구체적인 종목별 품목. 이름이 현재 상장명과 다르면 쓰지 않고 로그를 남긴다.
STOCK_EXPORT = {
    '005930': ('삼성전자', ['semi', 'mobile']), '000660': ('SK하이닉스', ['semi']),
    '042700': ('한미반도체', ['semiequip', 'semi']), '240810': ('원익IPS', ['semiequip', 'semi']),
    '036930': ('주성엔지니어링', ['semiequip', 'semi']), '403870': ('HPSP', ['semiequip', 'semi']),
    '039030': ('이오테크닉스', ['semiequip', 'semi']), '319660': ('피에스케이', ['semiequip', 'semi']),
    '084370': ('유진테크', ['semiequip', 'semi']),
    '009150': ('삼성전기', ['mlcc', 'pcb']), '011070': ('LG이노텍', ['mobile']), '353200': ('대덕전자', ['pcb']),
    '007810': ('코리아써키트', ['pcb']), '007660': ('이수페타시스', ['pcb']),
    '373220': ('LG에너지솔루션', ['battery']), '006400': ('삼성SDI', ['battery']),
    '247540': ('에코프로비엠', ['cathode', 'battery']), '066970': ('엘앤에프', ['cathode', 'battery']),
    '003670': ('포스코퓨처엠', ['cathode', 'battery']), '450080': ('에코프로머티', ['cathode', 'battery']),
    '267260': ('HD현대일렉트릭', ['transformer', 'switchgear']), '298040': ('효성중공업', ['transformer', 'switchgear']),
    '010120': ('LS ELECTRIC', ['switchgear', 'transformer']), '062040': ('산일전기', ['transformer']),
    '103590': ('일진전기', ['transformer', 'cable']), '033100': ('제룡전기', ['transformer']),
    '001440': ('대한전선', ['cable']), '000500': ('가온전선', ['cable']), '006340': ('대원전선', ['cable']),
    '229640': ('LS에코에너지', ['cable']), '006260': ('LS', ['cable']),
    '034020': ('두산에너빌리티', ['genset']), '083650': ('비에이치아이', ['genset']),
    '241560': ('두산밥캣', ['construction']), '267270': ('HD건설기계', ['construction']),
    '277810': ('레인보우로보틱스', ['robot']), '454910': ('두산로보틱스', ['robot']), '108490': ('로보티즈', ['robot']),
    '009830': ('한화솔루션', ['solar', 'chem']), '322000': ('HD현대에너지솔루션', ['solar']),
    '012450': ('한화에어로스페이스', ['defense', 'aero']), '064350': ('현대로템', ['defense']),
    '047810': ('한국항공우주', ['aero', 'defense']),
    '003230': ('삼양식품', ['ramen']), '004370': ('농심', ['ramen']), '033780': ('KT&G', ['tobacco']),
    '161390': ('한국타이어앤테크놀로지', ['tire']), '073240': ('금호타이어', ['tire']), '010130': ('고려아연', ['nonferrous'])}

# 네이버 업종 79개를 화면에서 묶어 보는 대분류. 목록에 없는 업종은 '기타 업종'으로 간다.
SECTOR_GROUPS = [
    ('반도체·전자', ['반도체와반도체장비', '전자장비와기기', '전자제품', '핸드셋', '통신장비', '디스플레이장비및부품', '디스플레이패널', '컴퓨터와주변기기', '사무용전자제품']),
    ('인터넷·소프트웨어', ['IT서비스', '양방향미디어와서비스', '게임엔터테인먼트', '소프트웨어']),
    ('바이오·헬스케어', ['제약', '생물공학', '건강관리장비와용품', '생명과학도구및서비스', '건강관리기술', '건강관리업체및서비스']),
    ('이차전지·전력', ['전기제품', '전기장비', '에너지장비및서비스']),
    ('조선·방산·기계', ['조선', '우주항공과국방', '기계']),
    ('자동차', ['자동차', '자동차부품']),
    ('금융', ['은행', '증권', '생명보험', '손해보험', '카드', '창업투자', '기타금융']),
    ('소재', ['화학', '철강', '비철금속', '포장재', '종이와목재']),
    ('에너지·유틸리티', ['석유와가스', '전기유틸리티', '가스유틸리티', '복합유틸리티']),
    ('건설·부동산', ['건설', '건축자재', '건축제품', '부동산']),
    ('운송', ['해운사', '항공사', '항공화물운송과물류', '운송인프라', '도로와철도운송']),
    ('소비재', ['화장품', '식품', '섬유,의류,신발,호화품', '담배', '가정용기기와용품', '음료', '가구', '레저용장비와제품', '가정용품', '문구류']),
    ('유통·서비스', ['백화점과일반상점', '무역회사와판매업체', '상업서비스와공급품', '호텔,레스토랑,레저', '인터넷과카탈로그소매', '교육서비스', '식품과기본식료품소매', '판매업체', '전문소매', '다각화된소비자서비스']),
    ('통신·미디어', ['무선통신서비스', '방송과엔터테인먼트', '다각화된통신서비스', '광고', '출판']),
    ('지주·복합', ['복합기업'])]
GROUP_OF = {n: g for g, names in SECTOR_GROUPS for n in names}

# '시장 상황별' 조건. f(day)는 그날의 {k: KOSPI%, q: KOSDAQ%, f: 외국인 순매수 억원, x: 원/달러%, s: 직전 미국 반도체지수%}를 받는다.
CONDITIONS = [
    ('up', '코스피 오른 날', '코스피 +0.5% 이상', lambda d: d['k'] >= 0.5),
    ('down', '코스피 내린 날', '코스피 -0.5% 이하', lambda d: d['k'] <= -0.5),
    ('crash', '코스피 급락한 날', '코스피 -2% 이하', lambda d: d['k'] <= -2),
    ('kq', '코스닥이 더 강한 날', '코스닥이 코스피보다 1%p 이상 강함', lambda d: d['q'] - d['k'] >= 1),
    ('ks', '코스피가 더 강한 날', '코스피가 코스닥보다 1%p 이상 강함', lambda d: d['k'] - d['q'] >= 1),
    ('fb', '외국인이 산 날', '코스피에서 외국인 순매수', lambda d: d['f'] > 0),
    ('fs', '외국인이 판 날', '코스피에서 외국인 순매도', lambda d: d['f'] < 0),
    ('ww', '원화 약세인 날', '원/달러 +0.3% 이상', lambda d: d['x'] >= 0.3),
    ('wg', '원화 강세인 날', '원/달러 -0.3% 이하', lambda d: d['x'] <= -0.3),
    ('su', '미국 반도체 오른 다음 날', '직전 필라델피아 반도체지수 +1.5% 이상', lambda d: d['s'] >= 1.5),
    ('sd', '미국 반도체 내린 다음 날', '직전 필라델피아 반도체지수 -1.5% 이하', lambda d: d['s'] <= -1.5)]


# =====================================================================
# 기본 도구
# =====================================================================
class ScanError(Exception):
    pass


def now_kst():
    return datetime.now(timezone.utc).replace(tzinfo=None) + timedelta(hours=9)


def ymd(d):
    return d.year * 10000 + d.month * 100 + d.day


def dash(n):
    return '{:04d}-{:02d}-{:02d}'.format(n // 10000, n // 100 % 100, n % 100) if n else None


def next_trade_day(n):
    d = datetime(n // 10000, n // 100 % 100, n % 100) + timedelta(days=1)
    while d.weekday() >= 5 or ymd(d) in KRX_HOLIDAYS:
        d += timedelta(days=1)
    return ymd(d)


def num(s):
    """'+1,234' → 1234.0, 숫자가 아니면 None."""
    if s is None:
        return None
    if isinstance(s, (int, float)):
        return float(s) if math.isfinite(s) else None
    t = re.sub(r'<[^>]*>', '', str(s)).replace(',', '').replace('+', '').replace('%', '').strip()
    try:
        v = float(t)
    except ValueError:
        return None
    return v if math.isfinite(v) else None


def rnd(x, d=2):
    return None if x is None or not math.isfinite(x) else round(float(x), d)


def clean(s):
    return re.sub(r'\s+', ' ', html.unescape(re.sub(r'<[^>]*>', ' ', str(s or '')))).strip()


def clip(x, lo, hi):
    return lo if x < lo else hi if x > hi else x


def sanitize(o):
    """NaN·무한대를 null로 바꾼다. 브라우저 JSON.parse가 NaN을 받지 못한다."""
    if isinstance(o, float):
        return o if math.isfinite(o) else None
    if isinstance(o, dict):
        return {str(k): sanitize(v) for k, v in o.items()}
    if isinstance(o, (list, tuple, set)):
        return [sanitize(v) for v in o]
    return o


def dump_json(o):
    return json.dumps(sanitize(o), ensure_ascii=False, allow_nan=False, separators=(',', ':'))


def js_embed(o):
    """<script> 안이나 .js 파일에 넣어도 안전한 JSON."""
    s = dump_json(o)
    for a, b in (('<', '\\u003c'), ('>', '\\u003e'), ('&', '\\u0026'), ('\u2028', '\\u2028'), ('\u2029', '\\u2029')):
        s = s.replace(a, b)
    return s


def atomic_write(path, data):
    if isinstance(data, str):
        data = data.encode('utf-8')
    tmp = '{}.{}.{}.tmp'.format(path, os.getpid(), threading.get_ident())
    with open(tmp, 'wb') as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    for i in range(20):
        try:
            os.replace(tmp, path)
            return
        except PermissionError:   # Windows: 다른 프로그램이 읽는 중
            if i == 19:
                os.remove(tmp)
                raise
            time.sleep(0.1)


class Ctx:
    """한 번의 스캔이 공유하는 진행률·경고·조회 통계."""

    def __init__(self, on_progress=None):
        self.t0 = time.time()
        self.warnings = []
        self.stats = {}
        self.failed = []
        self.row = {}              # 사이트별로 잇달아 실패한 횟수
        self.krx_now_only = False      # 현재 지정 목록만 확인했는가(예정은 모름)
        self.krx_ok, self.krx_src = True, 'KRX KIND'
        self.lock = threading.Lock()
        self.local = threading.local()
        self.tls = ssl.create_default_context()
        self.tls.set_alpn_protocols(['http/1.1'])
        self.proxy = bool(urllib.request.getproxies())
        self.on_progress = on_progress
        self.stage, self.pct, self.msg = 0, 0.0, ''

    def warn(self, msg):
        with self.lock:
            if msg not in self.warnings:
                self.warnings.append(msg)

    def progress(self, stage, pct, msg):
        self.stage, self.pct, self.msg = stage, pct, msg
        if self.on_progress:
            self.on_progress(stage, pct, msg)

    def count(self, host, ok, label='', alive=False):
        with self.lock:
            s = self.stats.setdefault(host, {'requests': 0, 'failures': 0})
            s['requests'] += 1
            self.row[host] = 0 if ok or alive else self.row.get(host, 0) + 1
            if not ok:
                s['failures'] += 1
                if len(self.failed) < 60:
                    self.failed.append(label)

    def reach(self, url):
        """접속조차 안 되는 사이트인지 짧게 확인한다. 막힌 곳에서 긴 제한 시간을 여러 번 기다리지 않기 위해서다."""
        p = urllib.parse.urlsplit(url)
        for _ in range(0 if self.proxy else 2):
            try:
                socket.create_connection((p.hostname, p.port or 443), 6).close()
                return True
            except OSError:
                pass
        if self.proxy:
            return True
        self.count(p.netloc, False, p.netloc + ' (접속 안 됨)')
        return False

    def read(self, url, data, headers, timeout):
        """응답 본문(bytes). 같은 사이트에 이어서 물을 때는 연결을 다시 쓴다(요청마다 새로 맺으면 몇 배 느리다)."""
        def plain():
            with urllib.request.urlopen(urllib.request.Request(url, data=data, headers=headers), timeout=timeout) as r:
                return r.read()
        p = urllib.parse.urlsplit(url)
        if p.scheme != 'https' or self.proxy:
            return plain()
        h = dict(headers, **{'Accept-Encoding': 'gzip'})
        if data is not None:
            h.setdefault('Content-Type', 'application/x-www-form-urlencoded')
        pool = self.local.__dict__.setdefault('pool', {})
        old = pool.pop(p.netloc, None)
        while True:
            c = old or http.client.HTTPSConnection(p.hostname, p.port, timeout=timeout, context=self.tls)
            try:
                if old and old.sock:
                    old.sock.settimeout(timeout)
                c.request('GET' if data is None else 'POST', (p.path or '/') + ('?' + p.query if p.query else ''), data, h)
                r = c.getresponse()
                body = r.read()
                break
            except (OSError, http.client.HTTPException) as ex:
                c.close()
                if not old or isinstance(ex, (TimeoutError, socket.timeout)):
                    raise
                old = None      # 쉬는 동안 서버가 끊은 연결일 수 있으니 새 연결로 한 번 더 묻는다
        if r.will_close:
            c.close()
        else:
            pool[p.netloc] = c
        if r.status in (301, 302, 303, 307, 308):
            return plain()
        if r.status >= 400:
            raise urllib.error.HTTPError(url, r.status, r.reason, r.headers, None)
        return gzip.decompress(body) if r.headers.get('Content-Encoding') == 'gzip' else body

    def fetch(self, url, post=None, headers=None, tries=3, timeout=15, label=None, quiet=False, check=None, left=None):
        """본문 문자열, 실패하면 None. 오류 문구에는 URL의 질의문(인증키 포함 가능)을 남기지 않는다."""
        p = urllib.parse.urlsplit(url)
        label = label or p.netloc + p.path
        h = {'User-Agent': 'Mozilla/5.0', 'Accept-Language': 'ko-KR,ko;q=0.9'}
        h.update(headers or {})
        why = ''
        if self.row.get(p.netloc, 0) >= 20:   # 사이트가 막혔거나 조회를 제한하는 경우 재시도로 시간을 쓰지 않는다
            self.count(p.netloc, False, label + ' (사이트 차단으로 건너뜀)')
            self.warn('{}이(가) 응답하지 않아 나머지 조회를 건너뛰었습니다'.format(p.netloc))
            return None
        for a in range(tries):
            if a:
                if left and left() <= pause * a:
                    why += ', 시간이 다 됨'
                    break
                time.sleep(pause * a)
                if left and left() <= 0:      # 쉼이 예정보다 길어질 수 있다
                    why += ', 시간이 다 됨'
                    break
            pause = 0.6
            try:
                body = self.read(url, post.encode('utf-8') if post is not None else None, h, min(timeout, max(1.0, left())) if left else timeout).decode('utf-8', 'replace')
                if check:
                    check(body)
                self.count(p.netloc, True)
                return body
            except urllib.error.HTTPError as ex:
                why = 'HTTP {}'.format(ex.code)
                if ex.code in (400, 401, 403, 404):
                    break
                pause = 3.0 if ex.code == 429 else 0.6
            except Exception as ex:   # 연결 실패, 시간 초과, 끊긴 응답
                why = 'JSON 아님' if check and isinstance(ex, ValueError) else type(ex).__name__
        self.count(p.netloc, bool(quiet), '{} ({})'.format(label, why), why in ('HTTP 400', 'HTTP 404'))
        return None

    def fetch_json(self, url, **kw):
        s = self.fetch(url, check=json.loads, **kw)
        return None if s is None else json.loads(s)

    def pmap(self, fn, items, threads, stage=None, lo=0.0, hi=0.0, msg=''):
        """순서를 지키는 병렬 실행. 한 항목의 예외는 그 항목만 None으로 만든다."""
        items = list(items)
        if not items:
            return []
        done = [0]

        def run(x):
            try:
                return fn(x)
            except Exception as ex:
                self.warn('해석 오류({}): {}'.format(getattr(fn, '__name__', '작업'), type(ex).__name__ + ' ' + str(ex)[:80]))
                return None
            finally:
                with self.lock:
                    done[0] += 1
                    n = done[0]
                if stage is not None and (n % 10 == 0 or n == len(items)):
                    self.progress(stage, lo + (hi - lo) * n / len(items), '{} {}/{}'.format(msg, n, len(items)))
        with ThreadPoolExecutor(max_workers=min(threads, len(items))) as ex:
            return list(ex.map(run, items))


# =====================================================================
# 계산식
# =====================================================================
def mean(v):
    return sum(v) / len(v)


def compound(rets):
    p = 1.0
    for r in rets:
        p *= 1 + r
    return p - 1


def rel_strength(r_sector, r_bench):
    """상대강도(%) = ((1+업종수익률)/(1+벤치마크수익률) - 1) × 100."""
    if r_sector is None or r_bench is None or r_bench <= -1:
        return None
    return ((1 + r_sector) / (1 + r_bench) - 1) * 100


def mansfield(sector_idx, bench_idx, n):
    """Mansfield RS = (RP / RP의 n일 평균 - 1) × 100, RP = 업종지수/벤치마크."""
    m = min(len(sector_idx), len(bench_idx))
    if m < n:
        return None
    rp = [a / b for a, b in zip(sector_idx[-n:], bench_idx[-n:])]
    return (rp[-1] / mean(rp) - 1) * 100


def sortino(rets, rf_pct):
    """소르티노 = (연율화 수익률 - 무위험수익률) / 연율화 하방표준편차.

    연율화 수익률 = 평균일수익률×252, 하방표준편차 = sqrt(Σ min(0, r-rf/252)² / N) × sqrt(252). N은 전체 관측일수.
    하방표준편차가 0에 가까우면 비율은 None(정의 불가)이고 note에 사유를 남긴다.
    """
    n = len(rets)
    if n < 15:
        return {'ratio': None, 'annRet': None, 'downDev': None, 'n': n, 'note': '관측일 부족'}
    rf_d = rf_pct / 100.0 / 252
    ann = mean(rets) * 252
    dd = math.sqrt(sum(min(0.0, r - rf_d) ** 2 for r in rets) / n) * math.sqrt(252)
    if dd < 1e-6:
        return {'ratio': None, 'annRet': ann * 100, 'downDev': dd * 100, 'n': n, 'note': '하방변동 없음(비율 정의 불가)'}
    return {'ratio': (ann - rf_pct / 100.0) / dd, 'annRet': ann * 100, 'downDev': dd * 100, 'n': n, 'note': ''}


def quantile(v, q):
    s = sorted(v)
    k = (len(s) - 1) * q
    i = int(k)
    return s[i] if i + 1 >= len(s) else s[i] + (s[i + 1] - s[i]) * (k - i)


def winsor_z(vals, p=0.05):
    """5~95% 밖의 값을 경계로 눌러 담은 뒤 Z점수. None은 None으로 둔다."""
    v = [x for x in vals if x is not None]
    if len(v) < 3:
        return [None if x is None else 0.0 for x in vals]
    lo, hi = quantile(v, p), quantile(v, 1 - p)
    w = [clip(x, lo, hi) for x in v]
    m = mean(w)
    sd = math.sqrt(mean([(x - m) ** 2 for x in w]))
    if sd < 1e-12:
        return [None if x is None else 0.0 for x in vals]
    return [None if x is None else (clip(x, lo, hi) - m) / sd for x in vals]


def capped_weights(caps, limit):
    """시총 비중. 한 종목이 limit(또는 1/n)을 넘지 않게 초과분을 나머지에 비례 배분한다."""
    n = len(caps)
    tot = float(sum(caps))
    if n == 0 or tot <= 0:
        return []
    lim = max(limit, 1.0 / n)
    w = [c / tot for c in caps]
    fixed = [False] * n
    for _ in range(n):
        over = [i for i in range(n) if not fixed[i] and w[i] > lim + 1e-12]
        if not over:
            break
        for i in over:
            w[i], fixed[i] = lim, True
        free = sum(caps[i] for i in range(n) if not fixed[i])
        left = 1 - lim * sum(fixed)
        if free <= 0:
            break
        for i in range(n):
            if not fixed[i]:
                w[i] = caps[i] / free * left
    s = sum(w)
    return [x / s for x in w]


def sector_returns(members, n_days):
    """전일 시총(전일 종가×상장주식수) 가중 일간수익률. members = [(shares, closes)], closes는 달력에 맞춘 목록.

    거래정지 등으로 빈 날은 직전 종가를 유지한다. 그래야 거래가 재개된 날의 등락이 지수에서 빠지지 않는다.
    """
    held = []
    for sh, c in members:
        v, last = [], None
        for x in c:
            last = x or last
            v.append(last)
        held.append((sh, v))
    out = []
    for i in range(1, n_days):
        caps, rets = [], []
        for sh, c in held:
            a, b = c[i - 1], c[i]
            if a and b and abs(b / a - 1) <= DAILY_LIMIT:
                caps.append(sh * a)
                rets.append(b / a - 1)
        if not caps:
            out.append(None)
            continue
        out.append(sum(w * r for w, r in zip(capped_weights(caps, WEIGHT_CAP), rets)))
    return out


def ema(v, n):
    k = 2.0 / (n + 1)
    out, e = [], None
    for x in v:
        e = x if e is None else e + k * (x - e)
        out.append(e)
    return out


def flow_oscillator(f, params=OSC_PARAMS):
    """f: 일별 (외국인+기관) 순매수 / 상장주식수 × 100. 누적값의 MACD - Signal을 돌려준다."""
    cum, s = [], 0.0
    for x in f:
        s += x
        cum.append(s)
    a, b, c = params
    macd = [x - y for x, y in zip(ema(cum, a), ema(cum, b))]
    sig = ema(macd, c)
    return macd, sig, [x - y for x, y in zip(macd, sig)]


def pct_rank(window, x):
    """0 = 구간 최저, 100 = 구간 최고."""
    less = sum(1 for v in window if v < x)
    eq = sum(1 for v in window if v == x)
    return (less + 0.5 * eq) / len(window) * 100


def ret_n(c, n, back=None):
    """달력에 맞춘 종가 목록의 최근 n거래일 수익률(%).

    마지막 날 시세가 없거나(거래정지) 구간 안에 가격제한폭을 넘는 변화(병합·분할·재상장)가 있으면 None.
    """
    i = len(c) - 1 - n
    if i < 0 or not c[-1]:
        return None
    while i >= 0 and not c[i]:
        i -= 1
    if i < 0 or back is not None and len(c) - 1 - n - i > back:      # 자료가 길게 빈 종목은 엉뚱하게 먼 날과 견주지 않는다
        return None
    p = c[i]
    for x in c[i + 1:]:
        if x:
            if abs(x / p - 1) > DAILY_LIMIT:
                return None
            p = x
    return (c[-1] / c[i] - 1) * 100


def streak(v):
    """마지막 날부터 같은 부호가 이어진 일수. 순매수면 +, 순매도면 -, 마지막 날이 0이면 0."""
    n = 0
    for x in reversed(v):
        s = (x > 0) - (x < 0)
        if s == 0 or n * s < 0:
            break
        n += s
    return n


def trend_state(c):
    """20일·60일 평균선으로 나눈 네 가지 추세."""
    a, b = mean(c[-20:]), mean(c[-60:])
    if c[-1] >= a:
        return '상승 추세' if a >= b else '하락 추세 속 반등'
    return '상승 추세 속 조정' if a >= b else '하락 추세'


def percentiles(v):
    """값마다 전체에서의 백분위(0~100, 동점은 평균). None은 None으로 둔다."""
    s = sorted(x for x in v if x is not None)
    if not s:
        return [None] * len(v)
    first, last = {}, {}
    for i, x in enumerate(s):
        first.setdefault(x, i)
        last[x] = i
    return [None if x is None else ((first[x] + last[x]) / 2.0 + 0.5) / len(s) * 100 for x in v]


def rs_scores(pairs):
    """[(20일 수익률, 60일 수익률)] → 1~99. 두 수익률의 전 종목 백분위를 평균한 뒤 다시 순위를 매긴다."""
    a, b = percentiles([p[0] for p in pairs]), percentiles([p[1] for p in pairs])
    m = percentiles([None if x is None or y is None else (x + y) / 2 for x, y in zip(a, b)])
    return [None if x is None else int(clip(round(x), 1, 99)) for x in m]


def cond_stats(rets, bench, days):
    """조건에 맞는 날들의 [평균 수익률 %, 코스피 대비 초과 %p, 코스피를 이긴 날 비율 %].

    자료가 COND_MIN일 미만이거나 해당 일수의 절반이 안 되면(신규 상장 테마 등) 다른 묶음과 견줄 수 없어 None.
    """
    v = [(rets[i], bench[i]) for i in days if rets[i] is not None]
    if len(v) < max(COND_MIN, len(days) / 2.0):
        return None
    return [rnd(mean([a for a, _ in v]) * 100), rnd(mean([a - b for a, b in v]) * 100), int(round(sum(1 for a, b in v if a > b) / len(v) * 100))]


def us_moves(us, cal):
    """거래일마다 '직전 거래일 마감 뒤 ~ 그날 개장 전'에 열린 미국장의 누적 등락률(%). 마지막 값은 다음 거래일에 해당한다.

    미국 D일 장은 한국 시간 D일 밤에 열리므로 KRX D일 종가에는 반영되지 않고 다음 거래일부터 반영된다.
    """
    ds = sorted(us)

    def before(day):
        i = len(ds)
        while i and day is not None and ds[i - 1] >= day:
            i -= 1
        return us[ds[i - 1]] if i else None
    lv = [before(d) for d in cal] + [before(None)]
    return [(b / a - 1) * 100 if a and b else None for a, b in zip(lv, lv[1:])]


def market_headline(k, up, down, live=False):
    """코스피 등락률과 오른·내린 종목 수로 그날을 한 문장으로 적는다."""
    tot = up + down
    if k is None or not tot:
        return '시장 요약에 필요한 시세가 부족합니다'
    a = up / float(tot)
    rise, fall, still = ('오르고 있고', '내리고 있고', '제자리이고') if live else ('올랐고', '내렸고', '제자리였고')
    but = {rise: '오르고 있지만' if live else '올랐지만', fall: '내리고 있지만' if live else '내렸지만', still: '제자리이지만' if live else '제자리였지만'}
    v = rise if k >= 0.3 else fall if k <= -0.3 else still
    more_up, more_down = ('오른 종목이 더 많습니다', '내린 종목이 더 많습니다') if live else ('오른 종목이 더 많았습니다', '내린 종목이 더 많았습니다')
    if a >= 0.55:
        return '코스피는 {} {}'.format(v if v == rise else but[v], more_up)
    if a <= 0.45:
        return '코스피는 {} {}'.format(v if v == fall else but[v], more_down)
    return '코스피는 {} 종목별로는 {}'.format(v, '엇갈립니다' if live else '엇갈렸습니다')


def flip_days(f):
    """최근 1~3거래일 안에 순매도에서 순매수로 바뀌고 이후 합계도 순매수면 며칠 전인지(1~3), 아니면 None."""
    return next((k + 1 for k in range(3) if f[-1 - k] > 0 and f[-2 - k] <= 0 and sum(f[len(f) - 1 - k:]) > 0), None)


def classify_osc(osc, f, osc_pct):
    """2단계 판정: turn(빈집 변곡), deep(깊은 빈집), zone(과매도권이지만 두 조건 미달), none."""
    w = osc[-OSC_WINDOW:]
    t = osc[-1]
    p = pct_rank(w, t)
    m = mean(w)
    sd = math.sqrt(mean([(x - m) ** 2 for x in w]))
    p3 = min(pct_rank(w, x) for x in osc[-3:])
    rising = osc[-1] > osc[-2]
    flip = flip_days(f)
    deep_pct = max(0.0, osc_pct - 5)
    bottom = t < 0 and p3 <= osc_pct
    reasons, fails = [], []
    if bottom and rising:
        reasons.append('오실레이터가 전날보다 상승')
    if bottom and flip:
        reasons.append('기관+외국인 순매수 전환({}거래일 전 이내)'.format(flip) if flip > 1 else '기관+외국인 순매수 전환(최근 확정일)')
    if reasons:
        status = 'turn'
    elif t < 0 and p <= deep_pct:
        status = 'deep'
        fails.append('아직 반전 신호 없음')
    elif bottom:
        status = 'zone'
        fails.append('과매도권이나 반전 신호가 없고 하위 {:g}% 밖'.format(deep_pct))
    else:
        status = 'none'
        if t >= 0:
            fails.append('오실레이터가 0 이상')
        else:
            fails.append('최근 3일 최저 백분위 {:.0f}% > 기준 {:g}%'.format(p3, osc_pct))
    return {'status': status, 'osc': t, 'pct': p, 'pct3': p3, 'z': (t - m) / sd if sd > 1e-12 else 0.0,
            'rising': rising, 'flipDays': flip, 'reasons': reasons, 'fails': fails}


def revision(new, old):
    """컨센서스 변화. 이전 값이 0 이하이면 변화율은 의미가 없어 방향만 남긴다."""
    if new is None or old is None:
        return {'pct': None, 'dir': None, 'note': None}
    d = 0 if abs(new - old) <= abs(old) * REV_MIN else (1 if new > old else -1)
    if old <= 0:
        note = '흑자전환' if new > 0 else '적자 축소' if d > 0 else '적자 확대' if d < 0 else '적자 유지'
        return {'pct': None, 'dir': d, 'note': note}
    return {'pct': (new / old - 1) * 100, 'dir': d, 'note': '적자전환' if new <= 0 else None}


def consensus_status(r1, r3):
    a, b = r1['dir'], r3['dir']
    if a is None and b is None:
        return 'none'
    s = [x for x in (a, b) if x is not None]
    if 1 in s and -1 in s:
        return 'mixed'
    return 'up' if 1 in s else 'down' if -1 in s else 'flat'


# =====================================================================
# 조회: 업종, 시세, 수급
# =====================================================================
NAVER = 'https://m.stock.naver.com/api/'


def load_index(ctx, code):
    n = now_kst()
    u = 'https://api.stock.naver.com/chart/domestic/index/{}/day?startDateTime={}0000&endDateTime={}2359'.format(
        code, ymd(n - timedelta(days=430)), ymd(n))
    j = ctx.fetch_json(u, label='네이버 {} 지수'.format(code))
    out = {}
    for b in j or []:
        c = num(b.get('closePrice'))
        if c and c > 0:
            out[int(b['localDate'])] = c
    return out


def load_industries(ctx):
    j = ctx.fetch_json(NAVER + 'stocks/industry?page=1&pageSize=100', label='네이버 업종 목록')
    groups = (j or {}).get('groups') or []
    if not groups:
        raise ScanError('네이버 업종 목록을 받지 못했습니다')
    tot = int(j.get('totalCount') or len(groups))
    for pg in range(2, (tot + 99) // 100 + 1):
        k = ctx.fetch_json(NAVER + 'stocks/industry?page={}&pageSize=100'.format(pg), label='네이버 업종 목록')
        groups += (k or {}).get('groups') or []
    jobs = [(g, pg) for g in groups if g['name'] != '기타' for pg in range(1, (int(g['totalCount']) + 99) // 100 + 1)]

    def page(x):
        g, pg = x
        return ctx.fetch_json(NAVER + 'stocks/industry/{}?page={}&pageSize=100'.format(g['no'], pg), label='네이버 업종 구성종목 ' + g['name'])
    pages = ctx.pmap(page, jobs, 8, 1, 2, 10, '업종 구성종목 조회')
    miss = [i for i, p in enumerate(pages) if not isinstance((p or {}).get('stocks'), list)]
    for i, p in zip(miss, ctx.pmap(page, [jobs[i] for i in miss], 2)):
        pages[i] = p
    lost = [jobs[i][0]['name'] for i in miss if not isinstance((pages[i] or {}).get('stocks'), list)]
    if lost:      # 일부 업종만 빠져도 업종 순위와 주도업종이 달라진다. 틀린 순위를 내느니 이전 결과를 둔다
        raise ScanError('업종 구성종목을 받지 못했습니다({}{})'.format(', '.join(lost[:5]), ' 외 {}'.format(len(lost) - 5) if len(lost) > 5 else ''))
    every = [s for p in pages for s in p['stocks'] if s.get('stockEndType') == 'stock']
    blank = sum(1 for s in every if not num(s.get('marketValueRaw')) or not num(s.get('closePriceRaw')))
    if blank > len(every) * 0.05:
        raise ScanError('업종 구성종목 {}개 중 {}개의 시가총액이나 현재가가 비어 있습니다'.format(len(every), blank))
    secs = {g['no']: {'id': str(g['no']), 'name': g['name'], 'count': int(g['totalCount']), 'chgPct': num(g.get('changeRate')), 'stocks': []} for g in groups}
    seen = set()
    for (g, _), p in zip(jobs, pages):
        for s in p['stocks']:
            code = s.get('itemCode') or ''
            cap, px = num(s.get('marketValueRaw')), num(s.get('closePriceRaw'))
            if s.get('stockEndType') != 'stock' or code in seen or not cap or not px:
                continue
            seen.add(code)
            secs[g['no']]['stocks'].append({
                'code': code, 'name': s.get('stockName') or code, 'market': 'KOSPI' if s.get('sosok') == '0' else 'KOSDAQ',
                'shares': round(cap / px), 'cap': cap / 1e8, 'quote': px, 'indId': str(g['no']), 'val': (num(s.get('accumulatedTradingValueRaw')) or 0.0) / 1e8,
                'halt': (s.get('tradeStopType') or {}).get('name') not in ('TRADING', None),
                'spac': '스팩' in (s.get('stockName') or ''), 'pref': not code.endswith('0')})
    return list(secs.values())


def parse_yahoo(j):
    """{날짜: (정규장 종가, 거래량)}"""
    out = {}
    try:
        r = j['chart']['result'][0]
        q, p = r['indicators']['quote'][0], None
        for ts, c, v in zip(r['timestamp'], q['close'], q['volume']):
            if c and c > 0 and (v or c != p):      # 거래가 없던 날은 거래량 0에 직전 값을 채워서 준다. 실제 시세가 아니므로 버린다
                out[ymd(datetime(1970, 1, 1) + timedelta(seconds=ts, hours=9))] = (float(c), float(v or 0))
            p = c or p
    except (KeyError, IndexError, TypeError):
        pass
    return out


def naver_bars(ctx, st, cal):
    """네이버 일봉 {날짜: (종가, 거래량)}. 2026-09-14 이후 종가에는 NXT 가격이 섞일 수 있어 보완용으로만 쓴다."""
    s = ctx.fetch('https://api.finance.naver.com/siseJson.naver?symbol={}&requestType=1&startTime={}&endTime={}&timeframe=day'.format(
        st['code'], cal[0], cal[-1]), label='네이버 일봉 ' + st['name'])
    out = {}
    for g in re.findall(r'\["(\d{8})",\s*[\d.]+,\s*[\d.]+,\s*[\d.]+,\s*([\d.]+),\s*([\d.]+)', s or ''):
        if float(g[1]) > 0 and float(g[2]) > 0:
            out[int(g[0])] = (float(g[1]), float(g[2]))
    return out


def weak_bars(c, quote):
    """최근 60일 시세를 그대로 쓰기 어려운가: 마지막 날이 비었거나, 자료가 80%가 안 되거나, 가격제한폭을 넘게 튀거나, 네이버 현재가와 크게 다르다."""
    w = c[-61:]
    v = [x for x in w if x]
    return not w[-1] or abs(w[-1] / quote - 1) > PRICE_GAP or len(v) < len(w) * 0.8 or any(abs(b / a - 1) > DAILY_LIMIT for a, b in zip(v, v[1:]))


def mend(y, n):
    """야후 일봉의 빈 날을 네이버 일봉으로 채운다. 같은 날 값이 하루라도 크게 다르면 야후가 틀린 것으로 보고 네이버만 쓴다.

    그때 네이버 이력이 짧으면 모자란 기간의 수익률은 비게 된다. 어느 쪽이 맞는지 알 수 없는 값을 이어 붙이는 것보다 낫다.
    """
    if any(d in n and abs(y[d][0] / n[d][0] - 1) > PRICE_GAP for d in y):
        return n
    return {**n, **y}


FILL_MAX = 1500


def load_universe(ctx, secs, cal, live):
    """시총 UNI_MIN_CAP 이상 보통주 전체의 종가(st['uc'])를 20종목씩 묶어 받는다. 야후가 막히면 네이버 일봉으로 바꾼다."""
    pool = [s for x in secs if x['name'] != '기타' for s in x['stocks'] if s['cap'] >= UNI_MIN_CAP and not s['spac'] and not s['pref']]
    sym = {s['code'] + ('.KS' if s['market'] == 'KOSPI' else '.KQ'): s for s in pool}
    keys = list(sym)

    def part(b):
        return ctx.fetch_json('https://query1.finance.yahoo.com/v8/finance/spark?symbols={}&range=1y&interval=1d'.format(','.join(b)), label='야후 일괄 시세')
    batches = [keys[i:i + 20] for i in range(0, len(keys), 20)]
    for b, j in zip(batches, ctx.pmap(part, batches, 6, 1, 11, 17, '전 종목 시세 조회')):
        for k in b:
            r = (j or {}).get(k) or {}
            d = {}
            for ts, c in zip(r.get('timestamp') or [], r.get('close') or []):
                if c and c > 0:
                    d[ymd(datetime(1970, 1, 1) + timedelta(seconds=ts, hours=9))] = float(c)
            sym[k]['uc'] = [d.get(x) for x in cal]
    empty = [s for s in pool if not any(s['uc'])]
    if len(empty) > len(pool) * 0.3:   # 야후가 막힌 환경: 시총이 큰 종목부터 네이버 일봉으로 채운다
        empty = sorted(empty, key=lambda s: -s['cap'])[:900]
        ctx.warn('야후 일괄 시세를 받지 못해 시총 상위 {}종목만 네이버 일봉으로 집계했습니다(종가에 NXT 가격이 섞일 수 있음)'.format(len(empty)))

        def one(s):
            return naver_bars(ctx, s, cal)
        for s, d in zip(empty, ctx.pmap(one, empty, 10, 1, 13, 19, '전 종목 시세 보완')):
            s['uc'] = [d[x][0] if x in d else None for x in cal] if d else [None] * len(cal)

    return pool


def repair_universe(ctx, pool, cal, live):
    """일괄 시세에서 빠지거나 틀린 값을 종목별 일봉으로 바로잡는다. 1·2단계에서 이미 받은 종목은 그 시세(st['close'])를 쓰므로 건너뛴다.

    야후의 일괄 조회는 종목 셋 중 둘꼴로 며칠씩을 빠뜨린다. 하루가 빠지면 그날과 다음 날의 등락을 모두 알 수 없어 시장 상황별 평균이 달라진다.
    """
    rest = [s for s in pool if not s.get('close') and not s['halt']]
    for s in rest if live else []:
        s['uc'][-1] = s['uc'][-1] or s['quote']
    bad = sorted((s for s in rest if weak_bars(s['uc'], s['quote']) or None in s['uc'][-COND_DAYS - 1:]), key=lambda s: -s['cap'])
    if len(bad) > FILL_MAX:
        ctx.warn('일괄 시세가 빠진 {}종목 중 시총 상위 {}종목만 다시 받았습니다'.format(len(bad), FILL_MAX))

    def again(s):
        t = dict(s)        # 1·2단계가 쓰는 칸은 건드리지 않는다
        load_bars(ctx, t, cal, live, {d: (c, 0.0) for d, c in zip(cal, s['uc']) if c})
        s['thin'], s['oh'] = t.get('thin'), t.get('oh')
        return t['close']
    for s, c in zip(bad, ctx.pmap(again, bad[:FILL_MAX], 14)):
        if c and any(c):
            s['uc'] = c
    thin = [s['name'] for s in bad if s.get('thin')]
    if thin:
        ctx.warn('{}종목은 정규장 종가 이력이 절반도 안 되어 빠진 기간의 등락률을 비웠습니다({})'.format(len(thin), ', '.join(thin[:5]) + (' 등' if len(thin) > 5 else '')))
    for s in rest if live else []:
        s['uc'][-1] = s['quote']
    return [s for s in pool if s.get('close') or any(s['uc'])]


def load_themes(ctx):
    """네이버 테마 목록과 구성종목 코드."""
    groups, pg = [], 1
    while pg <= 5:
        j = ctx.fetch_json(NAVER + 'stocks/theme?page={}&pageSize=100'.format(pg), label='네이버 테마 목록')
        g = (j or {}).get('groups') or []
        groups += g
        if len(g) < 100:
            break
        pg += 1
    jobs = [(g, p) for g in groups for p in range(1, (int(g['totalCount']) + 99) // 100 + 1)]

    def page(x):
        return ctx.fetch_json(NAVER + 'stocks/theme/{}?page={}&pageSize=100'.format(x[0]['no'], x[1]), label='네이버 테마 구성종목 ' + x[0]['name'])
    out = {g['no']: {'id': str(g['no']), 'name': clean(g['name']), 'codes': []} for g in groups}
    for (g, _), j in zip(jobs, ctx.pmap(page, jobs, 8, 1, 17, 19, '테마 구성종목 조회')):
        out[g['no']]['codes'] += [s['itemCode'] for s in (j or {}).get('stocks') or [] if s.get('itemCode') not in out[g['no']]['codes']]
    return list(out.values())


def load_market_flows(ctx, days):
    """{시장: {날짜: (외국인, 기관, 개인) 억원}}. 날짜마다 한 번씩 조회한다."""
    jobs = [(m, d) for m in ('KOSPI', 'KOSDAQ') for d in days]

    def one(x):
        return ctx.fetch_json(NAVER + 'index/{}/trend?bizdate={}'.format(*x), label='시장 수급 ' + x[0])
    out = {'KOSPI': {}, 'KOSDAQ': {}}
    for (m, d), j in zip(jobs, ctx.pmap(one, jobs, 8)):
        j = j if isinstance(j, dict) else {}
        v = tuple(num(j.get(k)) for k in ('foreignValue', 'institutionalValue', 'personalValue'))
        if str(j.get('bizdate')) == str(d) and None not in v:
            out[m][d] = v
    return out


def load_fx(ctx):
    """{날짜: 원/달러} 하나은행 고시(네이버)."""
    out = {}
    for pg in (1, 2, 3):
        j = ctx.fetch_json('https://api.stock.naver.com/marketindex/exchange/FX_USDKRW/prices?page={}&pageSize=60'.format(pg), label='원/달러 환율')
        for r in j if isinstance(j, list) else []:
            v, d = num(r.get('closePrice')), re.sub(r'\D', '', str(r.get('localTradedAt') or '')[:10])
            if v and len(d) == 8:
                out[int(d)] = v
    return out


def load_us(ctx):
    """미국 지수 {이름: {미국 날짜: 종가}}."""
    out = {}
    for name, s in (('sox', '%5ESOX'), ('nasdaq', '%5EIXIC'), ('sp500', '%5EGSPC')):
        j = ctx.fetch_json('https://query1.finance.yahoo.com/v8/finance/chart/{}?range=1y&interval=1d'.format(s), label='미국 지수 ' + name)
        d = {}
        try:
            r = j['chart']['result'][0]
            for ts, c in zip(r['timestamp'], r['indicators']['quote'][0]['close']):
                if c:
                    d[ymd(datetime(1970, 1, 1) + timedelta(seconds=ts))] = float(c)
        except (KeyError, IndexError, TypeError):
            pass
        out[name] = d
    return out


def yahoo_url(st, cal):
    first = datetime(cal[0] // 10000, cal[0] // 100 % 100, cal[0] % 100)
    p1 = int((first - timedelta(hours=9) - datetime(1970, 1, 1)).total_seconds())
    return 'https://query1.finance.yahoo.com/v8/finance/chart/{}{}?period1={}&period2={}&interval=1d'.format(
        st['code'], '.KS' if st['market'] == 'KOSPI' else '.KQ', p1, int(time.time()) + 86400)


def traded(base):
    """일괄 시세에서 값이 달라진 날만 남긴다. 거래량이 없는 자료라, 직전 값과 같은 날은 거래가 없어 채워 넣은 것인지 가릴 수 없다."""
    out, p = {}, None
    for d in sorted(base or {}):
        if base[d][0] != p:
            out[d] = base[d]
        p = base[d][0]
    return out


def load_bars(ctx, st, cal, live=False, base=None):
    """정규장 종가를 거래일 달력에 맞춘다. 야후가 주 소스이고, 부실할 때만 네이버 일봉과 대조해 바로잡는다. base는 야후 일괄 시세 {날짜: (종가, 거래량)}로, 종목별 응답에 없는 날에 먼저 쓴다."""
    j = ctx.fetch_json(yahoo_url(st, cal), label='야후 일봉 ' + st['name']) or {}
    y, st['oh'] = parse_yahoo(j), parse_ohlc(j, cal[-BOARD_BARS:][0])
    if 0 < len(y) < 5:      # 최근 상장 종목은 응답에 마지막 날만 담겨 올 때가 있다. 다른 서버에 기간으로 다시 묻는다
        y = {**parse_yahoo(ctx.fetch_json(yahoo_url(st, cal).replace('query1.', 'query2.').split('?')[0] + '?range=1y&interval=1d', label='야후 일봉 ' + st['name']) or {}), **y}
    y = {**traded(base), **y} if y else dict(base or {})
    last, src, now = cal[-1], 'yahoo', (st['quote'], st['val'] * 1e8 / st['quote'])      # now = 업종 목록에서 받은 현재가와 오늘 거래량
    if live and last not in y:
        y[last] = now
    if weak_bars([y[d][0] if d in y else None for d in cal], st['quote']):
        n = naver_bars(ctx, st, cal)
        b = mend(y, n)
        if base is not None and y and sum(d in y for d in cal[-61:]) * 2 < sum(d in n for d in cal[-61:]) and b is not n:
            b = y           # 대부분을 네이버로 채우면 정규장 종가와 NXT가 섞인 값을 견주게 된다. 등락률을 비워 둔다
            st['thin'] = True
        if any(b.get(d) != y.get(d) for d in cal[-61:]):
            src = 'naver'
        y = b
    if last not in y and last == ymd(now_kst()) and st['val'] > 0 and not st['halt']:
        y[last], src = now, 'naver'      # 장 마감 직후라 두 곳 모두 오늘 일봉이 아직 없다
    st['priceSrc'] = src
    st['close'] = [y[d][0] if d in y else None for d in cal]
    st['vol'] = [y[d][1] if d in y else 0.0 for d in cal]
    return True


def finish_bars(st):
    c, v = st['close'], st['vol']
    st['last'] = next((x for x in reversed(c) if x), None)
    st['avgValue'] = mean([(a or 0) * b for a, b in zip(c[-20:], v[-20:])]) / 1e8
    # 시총은 정규장 종가 기준으로 다시 계산한다(목록의 값은 저녁에 NXT 가격이 섞인다)
    if st['last']:
        st['cap'] = st['last'] * st['shares'] / 1e8


def load_quotes(ctx, stocks):
    """네이버 실시간. 정규장 중에는 현재가로, 그 밖에는 전일 KRX 종가 대조용으로 쓴다."""
    codes = [s['code'] for s in stocks]
    urls = ['https://polling.finance.naver.com/api/realtime/domestic/stock/' + ','.join(codes[i:i + 40]) for i in range(0, len(codes), 40)]

    def one(u):
        return ctx.fetch_json(u, label='네이버 실시간 시세')
    out = {}
    for j in ctx.pmap(one, urls, 4):
        for d in (j or {}).get('datas') or []:
            px, chg = num(d.get('closePriceRaw') or d.get('closePrice')), num(d.get('compareToPreviousClosePriceRaw') or d.get('compareToPreviousClosePrice'))
            if px:
                code = (d.get('compareToPreviousPrice') or {}).get('code')
                if chg is not None and code in ('4', '5'):
                    chg = -abs(chg)
                out[d['itemCode']] = {'day': str(d.get('localTradedAt') or '')[:10], 'px': px, 'prev': px - chg if chg is not None else None, 'vol': num(d.get('accumulatedTradingVolumeRaw')) or 0.0, 'ohl': [num(d.get(k + 'PriceRaw') or d.get(k + 'Price')) for k in ('open', 'high', 'low')],
                                      'halt': (d.get('tradeStopType') or {}).get('name') not in ('TRADING', None)}
    return out


QTY = '[+-]?([0-9]+|[1-9][0-9]{0,2}(,[0-9]{3})+)([.][0-9]+)?'      # 수급 수량. 쉼표는 천 단위 자리에만 올 수 있다


def flow_page(j, today):
    """수급 응답 한 쪽을 {날짜: (외국인, 기관) 순매수 주식 수}로. 수량이 비어 있는 날은 그 칸을 None으로 둔다(0으로 보지 않는다).

    목록이 아니거나, 달력에 없는 날짜·오늘 뒤의 날짜·빠진 항목·숫자가 아니거나 쉼표 자리가 틀린 수량이 하나라도 있으면 응답이 깨진 것으로 보고 None을 돌려준다. 빈 목록은 기록이 없다는 정상 응답이다.
    """
    def qty(v):
        if v is None or isinstance(v, str) and v.strip() in ('', '-'):
            return None
        if isinstance(v, str) and not re.fullmatch(QTY, v.strip()) or isinstance(v, bool) or num(v) is None:
            raise ValueError(v)
        return num(v)
    try:
        out = {}
        for r in j if isinstance(j, list) else None:
            d = str(r['bizdate'])
            if not re.fullmatch('[0-9]{8}', d) or ymd(datetime(int(d[:4]), int(d[4:6]), int(d[6:]))) > today:
                return None
            out[int(d)] = qty(r['foreignerPureBuyQuant']), qty(r['organPureBuyQuant'])
        return out
    except (KeyError, TypeError, ValueError):
        return None


def load_flows(ctx, st, pages, today_ok, today=None, left=None):
    """일별 외국인·기관 순매수 주식 수를 pages쪽(한 쪽 60거래일)까지 받는다. 확정되지 않은 당일 행은 today_ok일 때만 쓴다.

    네이버의 bizdate는 그날을 뺀 상한이다. 당일을 쓰지 않을 때 오늘을 적어 물으면 첫 쪽부터 확정된 60거래일이 온다.
    flowPages 제대로 받은 쪽 수, flowCursor 원본에서 가장 이른 날짜, flowExhausted 더 받을 것이 없음, flowFail 마지막 조회가 실패함, flowAsk 물은 횟수.
    left()는 더 쓸 수 있는 시간(초). 쪽마다, 다시 묻기 직전마다 보고 남은 것이 없으면 실패로 남긴다.
    """
    today, rows = today or ymd(now_kst()), st.get('flow') or {}
    st['flow'] = rows
    st.setdefault('flowPages', 0)
    while st['flowPages'] < pages and not st.get('flowExhausted'):
        if left and left() <= 0:
            st['flowFail'] = True
            break
        cur = st.get('flowCursor') or (min(rows) if rows else None if today_ok else today)
        j = ctx.fetch_json(NAVER + 'stock/{}/trend?pageSize=60'.format(st['code']) + ('&bizdate={}'.format(cur) if cur else ''), label='네이버 수급 ' + st['name'], **({'left': left} if left else {}))
        st['flowAsk'] = st.get('flowAsk', 0) + 1
        got = flow_page(j, today)
        st['flowFail'] = got is None      # 깨진 쪽은 세지 않고 다음 쪽의 시작도 옮기지 않는다
        if st['flowFail']:
            break
        st['flowPages'] += 1
        rows.update({d: v for d, v in got.items() if None not in v and (d < today or today_ok)})
        low = min(got, default=None)      # 값이 빈 날도 세어야 다음 쪽을 이어서 묻는다
        if len(j) < 60 or cur and low >= cur:
            st['flowExhausted'] = True
        st['flowCursor'] = low or cur
    return True


# =====================================================================
# 조회: KRX 경고, 공시, 재무, 컨센서스
# =====================================================================
KIND = 'https://kind.krx.co.kr/investwarn/investattentwarnrisky.do'
# (KIND 메뉴 번호, 네이버 구분 번호, 이름, 며칠 전 지정분부터 볼지, 등급)
ALERTS = ((3, '03', '투자위험', 0, 'block'), (2, '02', '투자경고', 0, 'block'), (1, '01', '투자주의', 7, 'info'))


def parse_kind(page):
    """KIND 경고 목록 한 쪽 → [(회사 5자리 코드, 종목명, 지정일)]"""
    out = []
    for tr in re.findall(r'<tr[\s\S]*?</tr>', page):
        code = re.search(r"companysummary_open\('(\w{5})'\)", tr)
        c = [clean(x) for x in re.findall(r'<td[^>]*>([\s\S]*?)</td>', tr)]
        days = [x for x in c if re.match(r'\d{4}-\d\d-\d\d$', x)]
        if code and days:
            out.append((code.group(1), c[1], days[-1]))
    return out


def load_krx_warnings(ctx):
    """[(종목코드 또는 회사 5자리 코드, 종목명, {level, label, date})]. 지금 지정 중이거나 곧 지정될 투자경고·위험, 최근 7일 투자주의, 관리종목.

    KIND는 조회 기간과 지정 기간이 겹치는 종목을 준다. 오늘부터 열흘 뒤까지로 물으면 오래전에 지정돼 아직 풀리지 않은 종목과 다음 거래일부터 지정될 종목이 함께 나온다.
    """
    now = now_kst()
    today, kind_ok, used = now.strftime('%Y-%m-%d'), ctx.reach(KIND), []

    def kind(mi, name, back):
        f, t, got = (now - timedelta(days=back)).strftime('%Y-%m-%d'), (now + timedelta(days=10)).strftime('%Y-%m-%d'), []
        for pg in range(1, 6):
            h = ctx.fetch(KIND, post=('method=investattentwarnriskySub&currentPageSize=100&pageIndex={}&orderMode=3&orderStat=D&searchCodeType=&searchCorpName='
                                      '&repIsuSrtCd=&menuIndex={}&forward=invstcautnisu_sub&searchFromDate={}&searchToDate={}&startDate={}&endDate={}&marketType='
                                      ).format(pg, mi, f, t, f, t),
                          headers={'Content-Type': 'application/x-www-form-urlencoded', 'Referer': KIND + '?method=investattentwarnriskyMain'}, label='KRX KIND ' + name)
            if h is None:
                return None
            rows = parse_kind(h)
            if h.rfind('</table>') < h.rfind('companysummary_open('):      # 표가 중간에 끊겼다
                return None
            got += rows
            if len(rows) < 90:
                break
        return got

    def naver(no, name):
        got = []
        for pg in range(5):
            j = ctx.fetch_json('https://stock.naver.com/api/domestic/market/stock/default?tradeType=KRX&marketType=ALL&orderType=marketAlertType&alertType={}&startIdx={}&pageSize=100'.format(no, pg), label='네이버 ' + name)
            if not isinstance(j, list):
                return None
            got += [(x['itemcode'], x.get('itemname') or '', None) for x in j if x.get('itemcode')]
            if len(j) < 100:
                break
        return got

    def designated(mi, no, name, back, level):
        got = kind(mi, name, back) if kind_ok else None
        if not got:       # 막혔거나, 화면 구조가 바뀌어 한 건도 읽지 못했을 수 있다
            alt = naver(no, name)
            if alt:
                used.append(name)
            got = alt if alt or got is None else got if alt is not None else None      # KIND가 0건이면 네이버도 답해야 '정말 없음'으로 본다
        if got == [] and level + no != 'block03':      # 투자위험은 한 종목도 없는 날이 있지만 투자경고·투자주의는 늘 여러 종목이 있다
            got = None
        if got is None:
            ctx.warn('{} 목록을 KRX와 네이버에서 모두 받지 못했습니다: 해당 종목이 걸러지지 않았을 수 있습니다'.format(name))
            ctx.krx_ok = False
        return [(c, n, {'level': level, 'label': name + (' 예정' if d and d > today else ''), 'date': d}) for c, n, d in got or []]

    def managed(mk):
        got = []
        for pg in range(1, 4):
            j = ctx.fetch_json(NAVER + 'stocks/management/{}?page={}&pageSize=100'.format(mk, pg), label='네이버 관리종목')
            if not isinstance(j, dict) or 'stocks' not in j:
                ctx.warn('관리종목 목록 조회 실패({}): 관리종목이 걸러지지 않았을 수 있습니다'.format(mk))
                ctx.krx_ok = False
                break
            ss = j.get('stocks') or []
            if not ss and pg == 1:
                ctx.warn('관리종목 목록이 비어 왔습니다({}): 관리종목이 걸러지지 않았을 수 있습니다'.format(mk))
                ctx.krx_ok = False
            got += [(s['itemCode'], s.get('stockName') or '', {'level': 'block', 'label': '관리종목', 'date': None}) for s in ss]
            if len(ss) < 100:
                break
        return got

    def run(x):
        return x[0](*x[1])
    out = []
    for got in ctx.pmap(run, [(designated, x) for x in ALERTS] + [(managed, (m,)) for m in ('KOSPI', 'KOSDAQ')], 5):
        if got is None:
            ctx.krx_ok = False
        out += got or []
    if used or not kind_ok:
        ctx.krx_now_only = True
        ctx.krx_src = 'KRX KIND·네이버 증권' if kind_ok else '네이버 증권(KRX KIND가 응답하지 않음)'
    if used:
        ctx.warn('KRX KIND에서 {} 목록을 읽지 못해 네이버 증권의 현재 지정 목록으로 확인했습니다. 다음 거래일부터 지정될 종목과 최근 투자주의는 2단계 종목만 공시로 확인했습니다'.format('·'.join(n for _, _, n, _, _ in ALERTS if n in used)))
    return out


def match_warnings(rows, secs):
    """경고 목록을 종목코드에 붙인다 → {종목코드: [{level, label, date}]}.

    KIND는 회사 단위 5자리 코드만 준다. 우선주 지정이 보통주에 붙지 않도록 종목 이름으로 먼저 찾고, 이름이 없을 때만 코드로 찾는다.
    """
    def key(n):
        return re.sub(r'\s', '', n).upper()
    names = {s['code']: key(s['name']) for x in secs for s in x['stocks']}
    codes = {n: c for c, n in names.items()}
    out = {}
    for c, n, w in rows:
        n = key(n)
        if len(c) == 5:
            common = names.get(c + '0')
            pref = common and n.startswith(common) and re.match(r'\d?우', n[len(common):])
            c = codes.get(n) or (None if pref else c + '0')
        lst = out.setdefault(c, [])
        if c and not any(x['label'] == w['label'] for x in lst):
            lst.append(w)
    out.pop(None, None)
    return out


def load_disclosures(ctx, st):
    j = ctx.fetch_json(NAVER + 'stock/{}/disclosure?pageSize=15&page=1'.format(st['code']), label='공시 ' + st['name'])
    if j is None:
        return {'ok': False, 'items': [], 'flags': []}
    since = (now_kst() - timedelta(days=14)).strftime('%Y-%m-%d')
    items, flags = [], []
    for d in j:
        t, day = clean(d.get('title')), (d.get('datetime') or '')[:10]
        if day < since:
            continue
        items.append({'date': day, 'title': t})
        k = re.search(r'투자(경고|위험)종목\s*지정$', t)      # 지정예고·지정해제는 걸리지 않는다. 저녁에 공시되고 다음 거래일부터 지정된다
        due = dash(next_trade_day(int(day.replace('-', '')))) if k else ''
        if due > now_kst().strftime('%Y-%m-%d'):
            flags.append({'level': 'block', 'label': '투자{} 예정'.format(k.group(1)), 'date': due})
        if ctx.krx_now_only and '[투자주의]' in t:      # KIND가 막힌 날에는 최근 이력과 예정도 공시로 확인한다
            nx = dash(next_trade_day(int(day.replace('-', ''))))
            if nx >= (now_kst() - timedelta(days=7)).strftime('%Y-%m-%d'):
                flags.append({'level': 'info', 'label': '투자주의' + (' 예정' if nx > now_kst().strftime('%Y-%m-%d') else ''), 'date': nx})
        if '매매거래정지' in t and '해제' not in t and '예고' not in t:
            flags.append({'level': 'info', 'label': '거래정지 관련 공시', 'date': day})
        if '단기과열' in t and '지정' in t and '해제' not in t:
            flags.append({'level': 'info', 'label': '단기과열 지정예고' if '예고' in t else '단기과열 지정', 'date': day})
        if any(x in t for x in ('유상증자', '전환사채', '신주인수권부사채', '교환사채')):
            flags.append({'level': 'info', 'label': '증자·사채 공시', 'date': day})
    uniq = {}
    for f in flags:
        uniq.setdefault(f['label'], f)
    return {'ok': True, 'items': items[:4], 'flags': list(uniq.values())}


def load_financials(ctx, st, sector):
    j = ctx.fetch_json(NAVER + 'stock/{}/finance/annual'.format(st['code']), label='재무 ' + st['name'])
    fi = (j or {}).get('financeInfo') or {}
    keys = sorted(t['key'] for t in fi.get('trTitleList') or [] if t.get('isConsensus') == 'N')
    r = {'year': None, 'op': None, 'ni': None, 'debtRatio': None, 'reserveRatio': None, 'ok': None, 'text': '재무 미확인', 'source': '네이버 증권 연간 재무'}
    if not keys:
        return r
    k = keys[-1]
    rows = {x['title']: (x['columns'].get(k) or {}).get('value') for x in fi.get('rowList') or []}
    op, ni, debt = num(rows.get('영업이익')), num(rows.get('당기순이익')), num(rows.get('부채비율'))
    r.update(year=k[:4] + '-' + k[4:], op=op, ni=ni, debtRatio=debt, reserveRatio=num(rows.get('유보율')))
    fin = sector in FINANCIAL_SECTORS
    bad = []
    if op is not None and op <= 0:
        bad.append('영업적자 {:,.0f}억'.format(op))
    if ni is not None and ni <= 0:
        bad.append('순손실 {:,.0f}억'.format(ni))
    if debt is not None and debt >= 200 and not fin:
        bad.append('부채비율 {:.0f}%'.format(debt))
    if op is None or ni is None or (debt is None and not fin):
        r['text'] = '{} 일부 항목 미확인'.format(r['year']) + (': ' + ', '.join(bad) if bad else '')
        r['ok'] = False if bad else None
    else:
        r['ok'] = not bad
        r['text'] = '{} '.format(r['year']) + (', '.join(bad) if bad else '영업·순이익 흑자' + ('(금융업: 부채비율 기준 제외)' if fin else ', 부채비율 {:.0f}%'.format(debt)))
    return r


WISE = 'https://navercomp.wisereport.co.kr/'
WISE_SRC = '네이버 증권·WiseReport(FnGuide) 컨센서스'


def wise_base_date(ctx):
    s = ctx.fetch(WISE + 'v2/company/c1050001.aspx?cmp_cd=005930', label='WiseReport 기준일')
    m = re.search(r"sDT:\s*'(\d{8})'", s or '')
    return m.group(1) if m else None


def parse_brokers(page):
    """기업현황 화면의 추정기관수와 증권사별 목표주가 변경 내역."""
    n = None
    i = page.find('id="cTB15"')
    if i >= 0:
        cells = [clean(x) for x in re.findall(r'<td[^>]*>([\s\S]*?)</td>', page[i:page.find('</table>', i)])]
        n = num(cells[-1]) if cells else None
    rows = []
    i = page.find('id="cTB24"')
    if i >= 0:
        for tr in re.findall(r'<tr[\s\S]*?</tr>', page[i:page.find('</table>', i)]):
            c = [clean(x) for x in re.findall(r'<td[^>]*>([\s\S]*?)</td>', tr)]
            if len(c) >= 6 and re.match(r'\d\d/\d\d/\d\d$', c[1]):
                rows.append({'broker': c[0], 'date': '20' + c[1].replace('/', '-'), 'target': num(c[2]), 'prevTarget': num(c[3]), 'opinion': c[5]})
    return n, rows


def load_consensus(ctx, st, sdt, year):
    """올해·내년 추정치와 1개월·3개월 변화. 추정치가 없으면 covered=False와 사유."""
    code = st['code']
    ref = {'Referer': WISE + 'v2/company/c1050001.aspx?cmp_cd=' + code, 'X-Requested-With': 'XMLHttpRequest'}
    base = WISE + 'company/ajax/c1050001_data.aspx?cmp_cd={}&finGubun=MAIN&frq=0&sDT={}&chartType=svg'.format(code, sdt)
    out = {'covered': False, 'reason': None, 'asOf': dash(int(sdt)), 'source': WISE_SRC, 'sourceUrl': WISE + 'v2/company/c1050001.aspx?cmp_cd=' + code}
    j = ctx.fetch_json(base + '&flag=2', headers=ref, label='컨센서스 ' + st['name'])
    if j is None:
        out['reason'] = '조회 실패'
        return out
    act, est = {}, {}
    if not any(num(r.get(k)) is not None for r in j.get('JsonData') or [] for k in ('SALES', 'OP')):      # 추정치가 없는 종목도 과거 실적은 온다
        out['reason'] = '조회 실패'
        return out
    for r in j.get('JsonData') or []:
        m = re.match(r'(\d{4})\.(\d\d)\(([AE])\)', r.get('YYMM') or '')
        if m:
            (act if m.group(3) == 'A' else est)[int(m.group(1))] = {'yymm': m.group(1) + m.group(2), 'sales': num(r.get('SALES')), 'op': num(r.get('OP')), 'per': num(r.get('PER'))}
    years = [y for y in (year, year + 1) if y in est and (est[y]['op'] is not None or est[y]['sales'] is not None)]
    if not years:
        out['reason'] = '증권사 추정치 없음(커버리지 없음)'
        return out
    out['covered'] = True
    both = dict(act)
    both.update(est)
    fy = []
    opinion = None
    for y in years:
        k = ctx.fetch_json(base + '&flag=4&yymm={}&acc_cd=121500'.format(est[y]['yymm']), headers=ref, label='컨센서스 추이 ' + st['name'])
        if not isinstance((k or {}).get('JsonData'), list):      # 한 해만 빠져도 다른 해로 판정이 바뀐다
            out.update(covered=False, reason='조회 실패')
            return out
        acc = {r.get('ACC_CD'): r for r in (k or {}).get('JsonData') or []}
        o, s = acc.get('121500') or {}, acc.get('121000') or {}
        opinion = num((acc.get('610100') or {}).get('VAL1')) or opinion
        p = both.get(y - 1) or {}
        g_op, g_s = revision(est[y]['op'], p.get('op')), revision(est[y]['sales'], p.get('sales'))
        o1, o3 = revision(num(o.get('VAL1')), num(o.get('VAL3'))), revision(num(o.get('VAL1')), num(o.get('VAL4')))
        s1, s3 = revision(num(s.get('VAL1')), num(s.get('VAL3'))), revision(num(s.get('VAL1')), num(s.get('VAL4')))
        fy.append({'year': y, 'sales': est[y]['sales'], 'op': est[y]['op'], 'per': rnd(est[y]['per']),
                   'salesYoY': rnd(g_s['pct'], 1), 'opYoY': rnd(g_op['pct'], 1), 'opYoYNote': g_op['note'], 'baseIsEstimate': (y - 1) in est,
                   'opRev1m': rnd(o1['pct']), 'opRev3m': rnd(o3['pct']), 'opRev1mNote': o1['note'], 'opRev3mNote': o3['note'],
                   'salesRev1m': rnd(s1['pct']), 'salesRev3m': rnd(s3['pct']), 'opStatus': consensus_status(o1, o3)})
    out['fy'] = fy
    prim = next((x for x in reversed(fy) if x['opStatus'] != 'none'), None)   # 내년 추정치 우선, 없으면 올해
    out['primaryYear'] = prim['year'] if prim else None
    out['status'] = prim['opStatus'] if prim else 'none'
    out['opinion'] = rnd(opinion)
    # 목표주가: 약 12주 주간 추이
    t = ctx.fetch_json(WISE + 'company/ajax/cF5001.aspx?cmp_cd={}&dt={}&yymm={}&frq=Y&acc_cd=121500&fingubun=MAIN&chartType=svg'.format(code, sdt, est[years[0]]['yymm']),
                       headers=ref, label='목표주가 추이 ' + st['name'])
    tp = {'now': None, 'chg1m': None, 'chg3m': None, 'date1m': None, 'date3m': None, 'upside': None}
    try:
        c = json.loads(t['chart2'])
        ser = [(d.replace('/', '-'), num(v)) for d, v in zip(c['categories'], c['target_price'])]
        ser = [(d, v) for d, v in ser if v and v > 0]
        if ser:
            tp['now'] = ser[-1][1]
            last = datetime.strptime(ser[-1][0], '%Y-%m-%d')
            for key, days in (('1m', 30), ('3m', 90)):
                cand = [(abs((last - datetime.strptime(d, '%Y-%m-%d')).days - days), d, v) for d, v in ser[:-1]]
                if cand and min(cand)[0] <= 15:
                    _, d, v = min(cand)
                    tp['chg' + key], tp['date' + key] = rnd((tp['now'] / v - 1) * 100), d
    except (KeyError, TypeError, ValueError):
        pass
    if tp['now'] and st.get('last'):
        tp['upside'] = rnd((tp['now'] / st['last'] - 1) * 100, 1)
    out['target'] = tp
    page = ctx.fetch(WISE + 'v2/company/c1010001.aspx?cmp_cd=' + code, label='추정기관 ' + st['name'])
    n, brokers = parse_brokers(page or '')
    out['analysts'] = int(n) if n else None
    out['brokers'] = brokers[:5]
    m1 = (now_kst() - timedelta(days=30)).strftime('%Y-%m-%d')
    ch = [b for b in brokers if b['date'] >= m1 and b['target'] and b['prevTarget']]
    out['targetUps30d'] = sum(1 for b in ch if b['target'] > b['prevTarget'])
    out['targetDowns30d'] = sum(1 for b in ch if b['target'] < b['prevTarget'])
    return out


def load_reports(ctx, st):
    j = ctx.fetch_json(NAVER + 'stock/{}/integration'.format(st['code']), label='리포트 ' + st['name'])
    res = []
    for r in (j or {}).get('researches') or []:
        d = str(r.get('wdt') or '')
        res.append({'date': dash(int(d)) if d.isdigit() else None, 'broker': clean(r.get('bnm')), 'title': clean(r.get('tit'))})
    return res[:3]


# =====================================================================
# 조회: 수출
# =====================================================================
TRADE = 'https://www.tradedata.go.kr/cts/hmpg/'
SRC_API = '관세청 OpenAPI(공공데이터포털 15157908)'
SRC_WEB = '관세청 수출입무역통계 누리집(10일 단위 잠정치)'
SRC_HS = '관세청 수출입무역통계 누리집(품목별 월간, 수리일 기준)'


def data_go_key(out_dir):
    k = (os.environ.get('DATA_GO_KR_KEY') or '').strip()
    if k:
        return k
    for d in (out_dir, HERE):
        try:
            with open(os.path.join(d, 'sector_muse_config.json'), encoding='utf-8-sig') as f:
                k = str(json.load(f).get('DATA_GO_KR_KEY') or '').strip()
            if k:
                return k
        except (OSError, ValueError, AttributeError):
            continue
    return ''


def month_add(ym, n):
    k = ym // 100 * 12 + ym % 100 - 1 + n
    return k // 12 * 100 + k % 12 + 1


def ten_day_items(rows, src, url):
    """rows = [{priodMon, priodDt, itemUsdAmtNN}] (천 달러). 최신 구간을 전년 같은 구간과 비교한다."""
    tab = {}
    for r in rows:
        mon, dt = re.sub(r'\D', '', str(r.get('priodMon') or '')), re.findall(r'\d+', str(r.get('priodDt') or ''))
        if len(mon) != 6 or not dt:
            continue
        end = int(dt[-1])
        v = [num(r.get('itemUsdAmt{:02d}'.format(i))) for i in range(11)]
        if v[0]:
            tab[(int(mon), 1 if end <= 10 else 2 if end <= 20 else 3)] = (v, end)
    if not tab:
        return {}, None
    mon, part = max(tab)
    v, end = tab[(mon, part)]
    p = tab.get((mon - 100, part), (None, None))[0]
    pm = tab.get((month_add(mon, -1), part), (None, None))[0]
    period = '{}-{:02d} 1~{}일'.format(mon // 100, mon % 100, end)
    out = {}
    for i, (key, name) in enumerate(TEN_DAY):
        out[key] = {'key': key, 'name': name, 'freq': '10일 단위 잠정치' if part < 3 else '월간 잠정치', 'period': period, 'asOf': '{}-{:02d}-{:02d}'.format(mon // 100, mon % 100, end),
                    'valueMusd': rnd(v[i] / 1000, 1) if v[i] is not None else None,
                    'yoyPct': rnd((v[i] / p[i] - 1) * 100, 1) if p and v[i] is not None and p[i] else None,
                    'momPct': rnd((v[i] / pm[i] - 1) * 100, 1) if pm and v[i] is not None and pm[i] else None,
                    'yoyDailyPct': None, 'yoy3mPct': None, 'hs': None, 'source': src, 'sourceUrl': url}
    return out, (mon, part)


def working_days(ctx, mon, part):
    """관세청 보도자료의 조업일수. 찾지 못하면 None (보정값을 표시하지 않는다)."""
    if part == 3:
        return None
    base = 'https://www.customs.go.kr/kcs/na/ntt/'
    lst = ctx.fetch(base + 'selectNttList.do?mi=2891&bbsId=1362', label='관세청 보도자료 목록')
    want = '{}월 {}일'.format(mon % 100, 10 * part)
    for a in re.findall(r'<a[^>]*nttInfoBtn[^>]*>', lst or ''):
        t = html.unescape((re.search(r'title="([^"]*)"', a) or [None, ''])[1])
        if '수출입 현황' in t and str(mon // 100) in t and want in t:
            i, u = re.search(r'data-id="(\d+)"', a), re.search(r'data-url="(\w+)"', a)
            if not i or not u:
                return None
            s = ctx.fetch(base + 'selectNttInfo.do', post='mi=2891&bbsId=1362&nttSn={}&nttSnUrl={}'.format(i.group(1), u.group(1)), label='관세청 보도자료')
            m = re.search(r"조업일수\s*\[\s*\(.?(\d\d)\)\s*([\d.]+)\s*일\s*,\s*\(.?(\d\d)\)\s*([\d.]+)\s*일", clean(s or ''))
            if m and int(m.group(3)) == mon // 100 % 100:
                return float(m.group(2)), float(m.group(4))
            return None
    return None


def load_ten_day(ctx, key):
    n = now_kst()
    to = n.year * 100 + n.month
    fr = month_add(to, -14)
    items, latest = {}, None
    if key:
        k = key if '%' in key else urllib.parse.quote(key, safe='')
        s = ctx.fetch('https://apis.data.go.kr/1220000/prlstMmUtPrviExpAcrs/getPrlstMmUtPrviExpAcrs?serviceKey={}&strtYymm={}&endYymm={}'.format(k, fr, to), label='관세청 공식 OpenAPI')
        rows, err = [], '응답 없음'
        try:
            root = ET.fromstring(s) if s else None
            if root is not None:
                rows = [{c.tag: c.text for c in it} for it in root.iter('item')]
                # 응답 문구에는 요청 주소나 키가 섞일 수 있어 숫자 코드만 남긴다
                code = root.findtext('.//returnReasonCode') or root.findtext('.//resultCode') or ''
                err = '오류 코드 ' + code if re.fullmatch(r'\d{1,4}', code) else '항목 없음'
        except ET.ParseError:
            err = 'XML 해석 실패'
        items, latest = ten_day_items(rows, SRC_API, 'https://www.data.go.kr/data/15157908/openapi.do')
        if not items:
            ctx.warn('관세청 공식 OpenAPI 사용 실패({}): 공개 누리집 통계로 대신 조회했습니다'.format(err))
    if not items and ctx.reach(TRADE):
        j = ctx.fetch_json(TRADE + 'retrieveTentativeValues.do',
                           post='statsKind=ETS_MNK_1050000A&imexTpcd=E&priodKind=MON&priodFr={}&priodTo={}&priodDate=&selectPaging=1&showPagingLine=200&sortColumn=&sortOrder='.format(fr, to),
                           headers={'Referer': TRADE + 'openETS0100173Q.do', 'X-Requested-With': 'XMLHttpRequest'}, timeout=30, label='관세청 10일 잠정치')
        items, latest = ten_day_items((j or {}).get('items') or [], SRC_WEB, 'https://www.tradedata.go.kr/cts/index.do')
    if not items:
        ctx.warn('관세청 10일 단위 수출 잠정치를 받지 못했습니다')
        return {}
    wd = working_days(ctx, *latest)
    if wd:
        for x in items.values():
            if x['yoyPct'] is not None:
                x['yoyDailyPct'] = rnd(((1 + x['yoyPct'] / 100) * wd[0] / wd[1] - 1) * 100, 1)
                x['workDays'] = {'prev': wd[0], 'now': wd[1]}
    return items


def load_hs(ctx):
    n = now_kst()
    to = n.year * 100 + n.month
    fr = month_add(to, -16)
    codes = {2: set(), 4: set(), 6: set()}
    for _, _, plus, minus in HS_ITEMS:
        for c in plus + minus:
            codes[len(c)].add(c)

    def one(lv):
        return ctx.fetch_json(TRADE + 'retrieveTrade.do', timeout=60, label='관세청 HS{} 월간'.format(lv),
                              headers={'Referer': TRADE + 'openETS0100019Q.do', 'X-Requested-With': 'XMLHttpRequest'},
                              post=('tradeKind=ETS_MNK_1020000A&priodKind=MON&priodFr={0}&priodTo={1}&statsBase=acptDd&ttwgTpcd=1000&selectPaging=1&showPagingLine=5000'
                                    '&sortColumn=&sortOrder=&hsSgnGrpCol=HS{2}_SGN&hsSgnWhrCol=HS{2}_SGN&hsSgn={3}&subHsSgn=').format(fr, to, lv, ','.join(sorted(codes[lv]))))
    val, names = {}, {}
    if not ctx.reach(TRADE):
        ctx.warn('관세청 누리집에 접속하지 못했습니다')
        return {}
    for lv, j in zip((2, 4, 6), ctx.pmap(one, (2, 4, 6), 3)):
        its = (j or {}).get('items') or []
        if not its:
            ctx.warn('관세청 HS {}단위 월간 수출을 받지 못했습니다'.format(lv))
        elif int(num(j.get('count')) or 0) > len(its):
            ctx.warn('관세청 HS {}단위 응답이 일부만 왔습니다'.format(lv))
        for r in its:
            m = re.match(r'(\d{4})\.(\d\d)$', str(r.get('priodTitle') or ''))
            v = num(r.get('expUsdAmt'))
            if m and v is not None and r.get('hsSgn'):
                val[(r['hsSgn'], int(m.group(1) + m.group(2)))] = v
                names[r['hsSgn']] = clean(r.get('korePrlstNm'))
    months = sorted({m for _, m in val})
    out = {}
    if not months:
        return out
    last = months[-1]
    seen, lack = {c for c, _ in val}, []

    def total(plus, minus, ym):
        add, cut = [val.get((c, ym)) for c in plus], [val.get((c, ym)) for c in minus]
        return None if None in add + cut else sum(add) - sum(cut)      # 하나라도 빠진 달은 합계를 내지 않는다
    for key, name, plus, minus in HS_ITEMS:
        if not set(plus) | set(minus) <= seen:
            lack.append(name)
            continue
        a = [total(plus, minus, month_add(last, -i)) for i in range(3)]
        b = [total(plus, minus, month_add(last, -12 - i)) for i in range(3)]
        if a[0] is None:
            continue
        out[key] = {'key': key, 'name': name, 'freq': '월간 통계', 'period': '{}-{:02d}'.format(last // 100, last % 100), 'asOf': '{}-{:02d}'.format(last // 100, last % 100),
                    'valueMusd': rnd(a[0] / 1000, 1), 'yoyPct': rnd((a[0] / b[0] - 1) * 100, 1) if b[0] else None,
                    'momPct': rnd((a[0] / a[1] - 1) * 100, 1) if a[1] else None, 'yoyDailyPct': None,
                    'yoy3mPct': rnd((sum(a) / sum(b) - 1) * 100, 1) if all(a) and all(b) else None,
                    'hs': 'HS ' + ('{}~{}'.format(plus[0], plus[-1]) if len(plus) > 8 else '·'.join(plus)) + (' (제외 {})'.format('·'.join(minus)) if minus else ''),
                    'hsNames': [names[c][:40] for c in plus[:3] if c in names], 'source': SRC_HS, 'sourceUrl': 'https://www.tradedata.go.kr/cts/index.do'}
    if lack:
        ctx.warn('관세청 월간 통계에서 일부 품목코드가 빠져 합계를 내지 않았습니다({})'.format(', '.join(lack)))
    return out


def map_export(st, sector, items):
    """종목 → 수출 품목. kind: goods(품목 연결) / domestic / service / unmapped."""
    keys, basis = SECTOR_EXPORT.get(sector), '업종 매핑'
    if st['code'] in STOCK_EXPORT and STOCK_EXPORT[st['code']][0] == st['name']:
        keys, basis = STOCK_EXPORT[st['code']][1], '종목 매핑'
    if keys:
        got = [items[k] for k in keys if k in items and items[k]['yoyPct'] is not None]
        new = [x for x in got if not x.get('late')]
        if not new:
            note = '새 수출 통계를 받지 못함(마지막 {} {})'.format(got[0]['name'], got[0]['period']) if got else '품목 통계 조회 실패'
            return {'kind': 'goods', 'basis': basis, 'note': note, 'primary': None, 'others': []}
        return {'kind': 'goods', 'basis': basis, 'note': None, 'primary': new[0], 'others': new[1:]}
    if sector in SECTOR_DOMESTIC:
        return {'kind': 'domestic', 'basis': '업종 매핑', 'note': '내수 중심 업종', 'primary': None, 'others': []}
    if sector in SECTOR_SERVICE:
        return {'kind': 'service', 'basis': '업종 매핑', 'note': '서비스 업종(통관 수출 통계에 잡히지 않음)', 'primary': None, 'others': []}
    return {'kind': 'unmapped', 'basis': '없음', 'note': '대표 수출 품목을 특정할 수 없음', 'primary': None, 'others': []}


# =====================================================================
# 1단계
# =====================================================================
def flow_sums(st, days):
    """최근 확정 거래일 days의 (외국인 주식수, 기관 주식수, 외국인 억원, 기관 억원)."""
    fq = oq = fa = oa = 0.0
    for d in days:
        r = st['flow'].get(d)
        c = st['closeBy'].get(d)
        if r:
            fq += r[0]
            oq += r[1]
            if c:
                fa += r[0] * c / 1e8
                oa += r[1] * c / 1e8
    return fq, oq, fa, oa


def usable(s, warns):
    return not (s['spac'] or s['pref'] or s['halt'] or any(w['label'] == '관리종목' for w in warns.get(s['code'], [])))


def sector_features(P, c, end):
    """업종 하나의 점수 재료. 달력의 앞 end일만 쓴다(end가 달력 길이면 오늘, 하루 줄이면 어제 저녁 기준)."""
    cal, kc, r = P['cal'], P['bench']['KOSPI']['closes'], c['ret'][:end - 1]
    f = {'ret{}'.format(k): rnd(compound(r[-k:]) * 100) for k in (1, 5, 20, 60)}
    for k in (20, 60):
        f['rs{}'.format(k)] = rnd(rel_strength(compound(r[-k:]), kc[end - 1] / kc[end - 1 - k] - 1))
    f['mansfield'] = rnd(mansfield(c['idx'][:end], kc[:end], P['mansfieldN']))
    so = sortino(r[-P['lookback']:], P['rf'])
    f.update(sortino=rnd(so['ratio']), annRet=rnd(so['annRet'], 1), downDev=rnd(so['downDev'], 1), sortinoNote=so['note'] or None)
    days = [d for d in P['flowDays'] if d <= cal[end - 1]]
    cap = sum((next((p for p in reversed(x['close'][:end]) if p), None) or 0) * x['shares'] / 1e8 for x in c['fm'])
    for k in (5, 20):
        a = [flow_sums(x, days[-k:]) for x in c['fm']]
        fo, og = sum(v[2] for v in a), sum(v[3] for v in a)
        for name, v in (('foreign', fo), ('inst', og), ('flow', fo + og)):
            f['{}{}'.format(name, k)] = rnd(v, 0) if cap > 0 else None
        f['flow{}Pct'.format(k)] = rnd((fo + og) / cap * 100, 3) if cap > 0 else None
    return f


def stage1_weights(P):
    s = P['w_rs'] + P['w_sortino'] + P['w_flow']
    return [P['w_rs'] / s, P['w_sortino'] / s, P['w_flow'] / s]


def score_sectors(P, feats):
    """업종별 재료 목록 → 부분 Z점수와 종합점수. 비교 대상 업종 안에서의 상대 점수다."""
    # 하방변동이 없는 업종은 비율을 정의할 수 없다. 초과수익이면 관측 최대값, 아니면 최소값으로 점수만 매긴다.
    known = [r['sortino'] for r in feats if r['sortino'] is not None]
    sor = [r['sortino'] if r['sortino'] is not None else None if r['annRet'] is None or not known else (max(known) if r['annRet'] > P['rf'] else min(known)) for r in feats]
    z = {k: winsor_z([r[k] for r in feats]) for k in ('rs20', 'rs60', 'mansfield', 'flow5Pct', 'flow20Pct')}
    zs, w, out = winsor_z(sor), stage1_weights(P), []
    for i in range(len(feats)):
        rs = [z[k][i] for k in ('rs20', 'rs60', 'mansfield') if z[k][i] is not None]
        fl = [z[k][i] for k in ('flow5Pct', 'flow20Pct') if z[k][i] is not None]
        parts = [mean(rs) if rs else None, zs[i], mean(fl) if fl else None]
        miss = [n for n, x in zip(('상대강도', '소르티노', '수급'), parts) if x is None]
        out.append({'zRs': rnd(parts[0]), 'zSortino': rnd(parts[1]), 'zFlow': rnd(parts[2]), 'missing': miss,
                    'score': None if miss else rnd(sum(a * b for a, b in zip(w, parts)), 3)})
    return out


def rank_order(scores):
    """점수 내림차순 순위(1부터). 점수가 없으면 맨 뒤로 보낸다."""
    rk = [0] * len(scores)
    for n, i in enumerate(sorted(range(len(scores)), key=lambda i: (scores[i] is None, -(scores[i] or 0)))):
        rk[i] = n + 1
    return rk


def stage1(ctx, P, secs, warns, live):
    cal, bench = P['cal'], P['bench']
    cand, excluded = [], []
    for s in secs:
        if s['name'] == '기타':
            excluded.append({'id': s['id'], 'name': s['name'], 'count': s['count'], 'reason': '업종이 아닌 ETF·ETN·스팩 등 묶음'})
            continue
        ok = sorted((x for x in s['stocks'] if usable(x, warns) and x['cap'] >= P['min_cap']), key=lambda x: -x['cap'])
        s['eligible'] = ok
        if len(ok) < 4:
            excluded.append({'id': s['id'], 'name': s['name'], 'count': s['count'], 'reason': '시총 {:,.0f}억 이상 정상 종목이 {}개(4개 미만)'.format(P['min_cap'], len(ok))})
        elif sum(x['cap'] for x in ok) < 20000:
            excluded.append({'id': s['id'], 'name': s['name'], 'count': s['count'], 'reason': '업종 시총 {:,.0f}억(2조 미만)'.format(sum(x['cap'] for x in ok))})
        else:
            s['members'] = ok[:INDEX_MEMBERS]
            cand.append(s)
    mem = [x for s in cand for x in s['members']]
    prepare_stocks(ctx, P, mem, 1, live, 1, 20, 45)
    rows, calc = [], []
    n = len(cal)
    for s in cand:
        m = [x for x in s['members'] if x['last'] and not x['stale'] and sum(1 for c in x['close'][-60:] if c) >= 40]
        value = sum(x['avgValue'] for x in m)
        if len(m) < 3 or value < 100:
            excluded.append({'id': s['id'], 'name': s['name'], 'count': s['count'], 'reason': '시세 확보 종목 {}개, 20일 평균 거래대금 {:,.0f}억(100억 미만이거나 종목 부족)'.format(len(m), value)})
            continue
        r = sector_returns([(x['shares'], x['close']) for x in m], n)
        r = [0.0 if x is None else x for x in r]
        idx = [1.0]
        for x in r:
            idx.append(idx[-1] * (1 + x))
        fm = [x for x in m if x['flow'] and P['flowDate'] in x['flow']]
        c = {'id': s['id'], 'idx': idx, 'ret': r, 'fm': fm}
        ft = sector_features(P, c, n)
        base60 = idx[-61]
        net = [sum(sum(x['flow'].get(d, (0.0, 0.0))) * (x['closeBy'].get(d) or 0.0) for x in fm) for d in P['flowDays'][-HIST_DAYS:]]
        row = {
            'id': s['id'], 'name': s['name'], 'group': GROUP_OF.get(s['name'], '기타 업종'), 'count': s['count'], 'eligibleCount': len(s['eligible']), 'memberCount': len(m), 'flowMemberCount': len(fm),
            'members': [{'code': x['code'], 'name': x['name']} for x in m],
            'capEok': rnd(sum(x['cap'] for x in m), 0), 'coveragePct': rnd(sum(x['cap'] for x in m) / sum(x['cap'] for x in s['eligible']) * 100, 1),
            'topName': m[0]['name'], 'topRawWeightPct': rnd(m[0]['cap'] / sum(x['cap'] for x in m) * 100, 1), 'avgValueEok': rnd(value, 0),
            'rs20Kosdaq': rnd(rel_strength(compound(r[-20:]), bench['KOSDAQ']['ret'].get(20))), 'rs60Kosdaq': rnd(rel_strength(compound(r[-60:]), bench['KOSDAQ']['ret'].get(60))),
            'dual5': (ft['foreign5'] or 0) > 0 and (ft['inst5'] or 0) > 0, 'dual20': (ft['foreign20'] or 0) > 0 and (ft['inst20'] or 0) > 0, 'flowStreak': streak(net),
            'rsLine': [rnd(a / base60 / (b / bench['KOSPI']['closes'][-61]) * 100, 2) for a, b in zip(idx[-61:], bench['KOSPI']['closes'][-61:])]}
        row.update(ft)
        rows.append(row)
        calc.append(c)
    if len(rows) < 5:
        raise ScanError('비교할 수 있는 업종이 {}개뿐입니다(시세 조회 실패 가능성)'.format(len(rows)))
    w = stage1_weights(P)
    now = score_sectors(P, rows)
    # 과거 순위: 지금의 구성종목으로 그날 저녁까지의 시세·수급만 써서 같은 계산을 반복한다
    ranks = {n: rank_order([x['score'] for x in now])}
    for end in range(n - HIST_DAYS, n):
        ranks[end] = rank_order([x['score'] for x in score_sectors(P, [sector_features(P, c, end) for c in calc])])
    hist = [ranks[n - t] for t in range(HIST_DAYS, -1, -1)]
    P['calc'] = calc
    for i, r in enumerate(rows):
        r.update(now[i])
        r['checks'] = {'rs': (r['rs60'] or 0) > 0 and (r['rs20'] or 0) > 0, 'sortino': (r['sortino'] or 0) > 0 or bool(r['sortinoNote'] and (r['annRet'] or 0) > P['rf']),
                       'flow': (r['flow5'] or 0) > 0 and (r['flow20'] or 0) > 0}
        r['rankHist'] = [h[i] for h in hist]
        r['rank'] = r['rankHist'][-1]
        r['leader'] = r['rank'] <= P['top_sectors'] and r['score'] is not None
        r['leaderDays'] = next((k for k, x in enumerate(reversed(r['rankHist'])) if x > P['top_sectors']), len(hist)) if r['leader'] else 0
        k = sum(r['checks'].values())
        r['quality'] = '3지표 모두 플러스' if k == 3 else '{}개 지표 미달'.format(3 - k)
    rows.sort(key=lambda r: r['rank'])
    P['weights'] = {'rs': rnd(w[0], 3), 'sortino': rnd(w[1], 3), 'flow': rnd(w[2], 3)}
    P['secRet'] = {c['id']: c['ret'] for c in calc}
    by = {s['id']: s for s in cand}
    return rows, excluded, by


def flow_date(stocks):
    """기준으로 쓸 수급 확정일: 종목 수와 시가총액 모두 90% 이상이 값을 가진 가장 최근 날. 저녁에 일부 종목만 먼저 갱신된 날짜는 쓰지 않는다."""
    tot = sum(s['cap'] for s in stocks)
    for d in sorted({d for s in stocks for d in s['flow']}, reverse=True):
        v = [s['cap'] for s in stocks if d in s['flow']]
        if len(v) >= len(stocks) * 0.9 and sum(v) >= tot * 0.9:
            return d
    return None


def prepare_stocks(ctx, P, stocks, pages, live, stage, lo, hi):
    """시세와 수급을 받아 정리한다. 이미 받은 종목은 부족한 수급 쪽수만 더 받는다."""
    cal = P['cal']
    new = [s for s in stocks if 'close' not in s]
    need = [s for s in stocks if s.get('flowPages', 0) < pages and not s.get('flowExhausted')]

    def bars(s):
        return load_bars(ctx, s, cal, live)

    def fl(s):
        return load_flows(ctx, s, pages, P['todayFlowOk'], P.get('today'))
    with ThreadPoolExecutor(max_workers=2) as two:      # 서로 다른 사이트라 함께 받는다. 진행률은 오래 걸리는 쪽만 표시한다
        a = two.submit(ctx.pmap, bars, new, 10, stage, lo, hi, '정규장 일봉 조회')
        b = two.submit(ctx.pmap, fl, need, 10, *([] if new else [stage, lo, hi, '기관·외국인 수급 조회']))
        a.result(), b.result()
    for s in new:
        s.setdefault('close', [None] * len(cal))
        s.setdefault('vol', [0.0] * len(cal))
        s.setdefault('priceSrc', 'none')
    if new:
        q = load_quotes(ctx, new)
        for s in new:
            x = q.get(s['code'])
            if not x:
                continue
            s['halt'] = s['halt'] or x['halt']
            if live:
                if x['day'] and x['day'] != dash(cal[-1]):      # 전일 값이 그대로 온 종목: 업종 목록의 현재가를 그대로 쓴다
                    P['oldQuotes'] = P.get('oldQuotes', 0) + (not s['halt'])
                    continue
                P['newQuotes'] = P.get('newQuotes', 0) + 1
                s['close'][-1], s['vol'][-1] = x['px'], x['vol']
            elif x['prev'] and s['priceSrc'] == 'yahoo' and len(cal) > 1:
                # 네이버가 표시하는 '전일대비'의 기준값 = 직전 거래일 KRX 정규장 종가. 야후 종가와 대조한다.
                # 다음 거래일 아침에는 종목마다 다른 시각에 기준값이 하루 넘어가므로 마지막 날 종가와 맞아도 된다.
                P['xchk']['checked'] += 1
                c = [v for v in (s['close'][-2:] if cal[-1] < ymd(now_kst()) else s['close'][-2:-1]) if v]
                if c and all(abs(v / x['prev'] - 1) > 0.005 for v in c):
                    P['xchk']['mismatch'].append({'code': s['code'], 'name': s['name'], 'yahoo': rnd(c[0], 1), 'naverPrev': rnd(x['prev'], 1)})
        for s in new:
            finish_bars(s)
            s['closeBy'] = {d: c for d, c in zip(cal, s['close']) if c}
            s['stale'] = not s['close'][-1] and not s['halt']      # 거래정지가 아닌데 종가를 받지 못했다. 거래대금도 함께 빠졌을 수 있어 0이어도 믿지 않는다
    for s in stocks:
        s.setdefault('flow', {})
    lost = [s['name'] for s in new if s['stale']]
    if lost:
        ctx.warn('{}종목은 {} 종가를 받지 못해 계산에서 뺐습니다({})'.format(len(lost), dash(cal[-1]), ', '.join(lost[:5]) + (' 등' if len(lost) > 5 else '')))
    if 'flowDate' not in P:
        P['flowDate'] = flow_date(stocks)
        if not P['flowDate']:
            raise ScanError('기관·외국인 수급을 받은 종목이 90%에 못 미칩니다')
        P['flowDays'] = [d for d in cal if d <= P['flowDate']]


# =====================================================================
# 2단계
# =====================================================================
def stage2(ctx, P, leaders, by, warns, live):
    rows, excluded, stocks = [], [], []
    for L in leaders:
        sec = by[L['id']]
        elig = {x['code'] for x in sec['eligible']}
        small = 0
        for x in sec['stocks']:
            if x['code'] in elig:
                continue
            why = '우선주' if x['pref'] else '스팩' if x['spac'] else '거래정지' if x['halt'] else '관리종목' if any(w['label'] == '관리종목' for w in warns.get(x['code'], [])) else None
            if why and x['cap'] >= P['min_cap']:
                excluded.append({'code': x['code'], 'name': x['name'], 'sector': L['name'], 'reason': why})
            elif x['cap'] < P['min_cap']:
                small += 1
        L['smallCapSkipped'] = small
        if len(sec['eligible']) > STAGE2_MAX_PER_SECTOR:
            ctx.warn('{}: 시총 상위 {}종목만 2단계에서 분석했습니다(대상 {}종목)'.format(L['name'], STAGE2_MAX_PER_SECTOR, len(sec['eligible'])))
        for x in sec['eligible'][:STAGE2_MAX_PER_SECTOR]:
            x['sector'], x['sectorId'] = L['name'], L['id']
            stocks.append(x)
    prepare_stocks(ctx, P, stocks, 2, live, 2, 47, 62)
    days = P['flowDays']
    for x in stocks:
        why = None
        if x['halt'] or x['code'] in (P.get('stop') or ()):
            why = '거래정지'
        elif not x['last']:
            why = '시세 조회 실패'
        elif x['stale']:
            why = '{} 종가를 받지 못함'.format(dash(P['cal'][-1]))
        elif x['avgValue'] < P['min_value']:
            n = sum(1 for v in x['close'][-20:] if v)
            why = '20일 평균 거래대금 {:.1f}억(기준 {:g}억 미만{})'.format(x['avgValue'], P['min_value'], '' if n >= 15 else ', 시세가 있는 날 {}일'.format(n))
        else:
            q = flow_features(days, x['flow'], x['shares'], P['osc_pct'], error=x.get('flowFail'))
            why = flow_why_text(q['why'], P['flowDate']) if q['why'] else None
        if why:
            excluded.append({'code': x['code'], 'name': x['name'], 'sector': x['sector'], 'reason': why})
            continue
        c, osc, use = q['class'], q['line'], q['days']
        s5, s20 = flow_sums(x, use[-5:]), flow_sums(x, use[-20:])
        cl = [v for v in x['close'] if v]
        px = [x['closeBy'].get(d) for d in use[-SERIES_DAYS:]]      # 그림의 가로축은 수급 확정일까지의 거래일
        rows.append({
            'code': x['code'], 'name': x['name'], 'market': x['market'], 'sector': x['sector'], 'sectorId': x['sectorId'],
            'price': rnd(x['last'], 1), 'priceSrc': x['priceSrc'], 'capEok': rnd(x['cap'], 0), 'avgValueEok': rnd(x['avgValue'], 1),
            'ret1': rnd(ret_n(x['close'], 1)), 'ret5': rnd(ret_n(x['close'], 5)), 'ret20': rnd(ret_n(x['close'], 20)), 'ret60': rnd(ret_n(x['close'], 60)),
            'fromHigh60': rnd((cl[-1] / max(cl[-60:]) - 1) * 100),
            'streakForeign': q['runF'], 'streakInst': q['runI'], 'streakBoth': q['run'],
            'status': c['status'], 'osc': rnd(c['osc'], 5), 'oscPrev': rnd(osc[-2], 5), 'oscPct': rnd(c['pct'], 1), 'oscPct3': rnd(c['pct3'], 1), 'oscZ': rnd(c['z']),
            'macd': rnd(q['macd'][-1], 5), 'signal': rnd(q['signal'][-1], 5), 'rising': c['rising'], 'flipDays': c['flipDays'], 'turnReasons': c['reasons'], 'failReasons': c['fails'],
            'foreign5': rnd(s5[2], 1), 'inst5': rnd(s5[3], 1), 'flow5Pct': rnd(sum(q['w5']), 3),
            'foreign20': rnd(s20[2], 1), 'inst20': rnd(s20[3], 1), 'flow20Pct': rnd(sum(q['w20']), 3),
            # signal = macd - osc. 자료 크기를 줄이려고 따로 싣지 않는다
            'series': {'osc': [rnd(v, 4) for v in q['show']], 'macd': [rnd(v, 4) for v in q['macd'][-SERIES_DAYS:]], 'flowPct': [rnd(v, 3) for v in q['both'][-SERIES_DAYS:]], 'price': [rnd(v, 1) for v in px]},
            'flags': list(warns.get(x['code'], [])), '_st': x})
    order = {'turn': 0, 'deep': 1, 'zone': 2, 'none': 3}
    rows.sort(key=lambda r: (order[r['status']], r['oscPct'], r['code']))
    return rows, excluded


# =====================================================================
# 로테이션: 시황 자료 → 추세가 있는 섹터 → 기업의 수급과 이동평균선. 자료만 내고 고르는 것은 사람이다
# =====================================================================
# 과거 시험(2027-01-01, 따로 짠 두 코드로 계산해 일치). high는 2018~2025년 월말 추세 섹터의 신고가 기업과 추세 섹터 대표 기업 전체(All)에서 이후 열두 번의 월말 안에 2배가 된 비율과 1년 뒤 30% 이상 빠진 비율 %, year는 연 수익률 %, gross는 비용을 빼기 전, fall은 최대 낙폭 %, next5는 지지한 날 종가부터 5거래일 동안 같은 날 대표 기업 평균과의 차이 %p.
ROT_CHECK = {
    'stay': {'from': '2022-06-27', 'to': '2026-12-30', 'year': -3.6, 'gross': 10.4, 'fall': -47.0, 'kospiYear': 19.2, 'kospiFall': -48.5},
    'lines': {'from': '2017-02-28', 'to': '2026-12-30', 'next5': -0.1},
    'high': {'from': '2018-01', 'to': '2025-12', 'double': 15.1, 'doubleAll': 12.6, 'halfDown': 26.1, 'halfDownAll': 24.8, 'beat': [6, 25]}}
ROT_RULES = {'ver': 9, 'pass': PASS, 'targets': TARGETS, 'valueEok': TARGET_VALUE, 'lineDays': list(LINE_DAYS), 'look': LINE_LOOK, 'sectorLines': list(SECTOR_LINES), 'maxDays': PASS_DAYS}
TUBE = 'https://www.youtube.com/@Taerins_Dad'
TUBE_PUBLIC = 'https://www.youtube.com/playlist?list=UULFxK-Xc4gLgfweW17kmzKN1g&hl=ko'      # 유튜브가 이 채널의 공개 영상만 모아 주는 목록. 회원 전용 영상은 들어 있지 않다


def load_daily(ctx, symbol, name):
    """최근 5년 일봉 [(현지 날짜, 종가, 배당 반영 종가)]. 받지 못하면 빈 목록. 지수(^)는 배당이 없어 둘이 같다."""
    j = ctx.fetch_json('https://query1.finance.yahoo.com/v8/finance/chart/{}?range=5y&interval=1d'.format(urllib.parse.quote(symbol)), label='시황 일봉 ' + name)
    out = {}
    try:
        r = j['chart']['result'][0]
        c, off = r['indicators']['quote'][0]['close'], r['meta'].get('gmtoffset') or 0
        adj = c if symbol[0] == '^' else r['indicators']['adjclose'][0]['adjclose']
        for ts, a, b in zip(r['timestamp'], c, adj):
            if a and b and a > 0:
                out[ymd(datetime(1970, 1, 1) + timedelta(seconds=ts + off))] = (float(a), float(b))
    except (KeyError, IndexError, TypeError):
        pass
    return [(d,) + out[d] for d in sorted(out)]


def us_month(t):
    """한국 시각 t에 열려 있거나 다음에 열릴 미국 장의 연월. 마지막 거래일 장이 닫히면(한국 06:30) 다음 달로 넘어간다."""
    t -= timedelta(hours=6, minutes=30)
    while t.weekday() > 4:
        t += timedelta(days=1)
    return ymd(t) // 100


def month_gaps(rows, month):
    """월봉 6개월선과의 거리. {date, open: 마지막 달이 아직 진행 중인가, rows: [[연-월, 배당 반영 %, 배당 뺀 %], …]}

    6개월선 = 그달을 포함한 최근 여섯 달의 월말 종가 평균. 진행 중인 달은 가장 최근 종가를 쓴다. month는 us_month의 연월(202701).
    빠진 달이 있으면 그 뒤로 이어진 달만 쓴다. 최근 여섯 달이 이어지지 않으면 None이다.
    """
    last = {d // 100: (c, a) for d, c, a in rows}
    m, out = sorted(last), []
    k = [x // 100 * 12 + x % 100 for x in m]
    m = m[max([i for i in range(1, len(k)) if k[i] - k[i - 1] != 1] or [0]):]
    for i in range(5, len(m)):
        w = [last[k] for k in m[i - 5:i + 1]]
        out.append(['{}-{:02d}'.format(m[i] // 100, m[i] % 100)] + [rnd((w[-1][k] / mean([x[k] for x in w]) - 1) * 100) for k in (1, 0)])
    return {'date': dash(rows[-1][0]), 'open': m[-1] >= month, 'rows': out[-24:]} if out else None


def vol_level(c, n):
    """최근 n일 변동성(연율 %)과 최근 3년(756거래일) 그 값의 중간값. 3년 이력이 없으면 None."""
    r = [b / a - 1 for a, b in zip(c, c[1:])]
    v = []
    for i in range(n, len(r) + 1):
        w = r[i - n:i]
        m = mean(w)
        v.append(math.sqrt(sum((x - m) ** 2 for x in w) / (n - 1) * 252) * 100)
    if len(v) < 756:
        return None
    mid = quantile(v[-756:], 0.5)
    return {'n': n, 'now': rnd(v[-1], 1), 'mid': rnd(mid, 1), 'times': rnd(v[-1] / mid)}


def fall_from_high(c):
    """최근 1년(252거래일) 고점 대비 하락률과 그 안에서 가장 깊었던 하락률(%)."""
    c = c[-252:]
    top, worst = 0.0, 0.0
    for x in c:
        top = max(top, x)
        worst = min(worst, x / top - 1)
    return {'now': rnd((c[-1] / max(c) - 1) * 100, 1), 'worst': rnd(worst * 100, 1)}


def over_line(c, t, n):
    """t번째 값이 자기 n일 이동평균선 위인가."""
    return c[t] > mean(c[t - n + 1:t + 1])


def channel_videos(page, n=3):
    """공개 영상 목록 화면(TUBE_PUBLIC)에서 최근 영상 [[번호, 제목, 올라온 때]]. 모양이 다른 칸은 건너뛴다."""
    out = []

    def walk(o):
        if isinstance(o, dict):
            v = o.get('lockupViewModel')
            if isinstance(v, dict) and v.get('contentType') == 'LOCKUP_CONTENT_TYPE_VIDEO':
                s = json.dumps(v, ensure_ascii=False)
                try:
                    t = clean(v['metadata']['lockupMetadataViewModel']['title']['content'])
                except (KeyError, TypeError):
                    t = ''
                when = re.search(r'"(\d+(?:초|분|시간|일|주|개월|년) 전)"', s)
                if t and re.fullmatch(r'[A-Za-z0-9_-]{11}', str(v.get('contentId'))) and '회원 전용' not in s:
                    out.append([v['contentId'], t[:90], when.group(1) if when else None])
            for x in o.values():
                walk(x)
        elif isinstance(o, list):
            for x in o:
                walk(x)
    g = re.search(r'var ytInitialData = (\{.*?\});</script>', page or '', re.S)
    try:
        walk(json.loads(g.group(1)) if g else None)
    except ValueError:
        pass
    return out[:n]


def mood_view(ctx, P, old):
    """시황 자료. 태린이아빠가 공개 영상에서 거듭 보는 항목을 공개 시세로 계산한다. 좋다 나쁘다는 판정은 내리지 않는다."""
    cal, calc = P['cal'], P['calc']
    e = cal.index(P['flowDate'])
    tip, qqq, kospi, page = ctx.pmap(lambda f: f(), [lambda: load_daily(ctx, 'TIP', 'TIP'), lambda: load_daily(ctx, 'QQQ', 'QQQ'), lambda: load_daily(ctx, '^KS11', '코스피'), lambda: ctx.fetch(TUBE_PUBLIC, label='태린이아빠 공개 영상', quiet=True, tries=2)], 4)
    kc = [c for d, c, _ in kospi or [] if d <= cal[e]]
    videos = {'at': now_kst().strftime('%Y-%m-%d'), 'rows': channel_videos(page)}
    if not videos['rows']:      # 이번에 목록을 받지 못했으면 지난번 목록을 받은 날짜와 함께 그대로 쓴다
        videos = ((old or {}).get('mood') or {}).get('videos') or None

    def share(t, n):
        return rnd(sum(over_line(c['idx'], t, n) for c in calc) / len(calc) * 100, 0)
    return {
        'months': {k: month_gaps(v, us_month(now_kst())) if v else None for k, v in (('TIP', tip), ('QQQ', qqq))},
        'breadth': [{'n': n, 'now': share(e, n), 'before': share(e - 20, n)} for n in BREADTH_LINES],
        'vol': {'KOSPI': vol_level(kc, 60), 'QQQ': vol_level([c for _, c, _ in qqq or []], 21)},
        'fall': fall_from_high(P['bench']['KOSPI']['closes'][:e + 1]), 'videos': videos}


def sortino_mark(r, rf):
    """합격 판정에 쓰는 소르티노. 하방변동이 없어 비율을 낼 수 없으면 무위험수익률을 넘었는지로 +∞/-∞를 준다."""
    s = sortino(r, rf)
    if s['ratio'] is not None:
        return s['ratio']
    return float('inf') if s['annRet'] is not None and s['annRet'] > rf else float('-inf')


def sector_trend(P, c):
    """업종 하나의 추세 자료. days: 조건을 며칠째 채우고 있나(채우지 못했으면 0), gone: 채우다가 벗어난 지 며칠째인가(최근 PASS_DAYS일 안에 채운 적이 없으면 None)."""
    e = P['cal'].index(P['flowDate'])
    so = [sortino_mark(c['ret'][:e - k][-P['lookback']:], P['rf']) for k in range(PASS_DAYS)]
    ok = [x >= PASS for x in so]
    return so[0], {'id': c['id'], 'sortino': None if math.isinf(so[0]) else rnd(so[0]) if ok[0] else min(rnd(so[0]), PASS - 0.01), 'pass': ok[0], 'days': (ok + [False]).index(False) if not all(ok) else PASS_DAYS, 'gone': None if ok[0] or not any(ok) else ok.index(True),
                   'ret20': rnd((c['idx'][e] / c['idx'][e - 20] - 1) * 100), 'over': [int(over_line(c['idx'], e, n)) for n in SECTOR_LINES]}


def month_ends(cal):
    """달마다 마지막 거래일 [(연월, 번호)]. 달력에 통째로 빠진 달이 있으면 그 뒤로 이어진 달만 쓴다."""
    last = {d // 100: i for i, d in enumerate(cal)}
    out = []
    for m in sorted(last):
        if out and m // 100 * 12 + m % 100 - out[-1][0] // 100 * 12 - out[-1][0] % 100 != 1:
            out = []
        out.append((m, last[m]))
    return out


def sector_months(P, n=6, top=5):
    """최근 n달 동안 달마다 많이 오른 섹터 [[연-월, [[섹터, 등락률 %], …]], …], 최근 달 먼저. 진행 중인 달은 수급 확정일까지."""
    m, out = month_ends(P['cal'][:P['cal'].index(P['flowDate']) + 1]), []
    for (_, a), (b, z) in list(zip(m, m[1:]))[-n:]:
        v = sorted(((c['idx'][z] / c['idx'][a] - 1, c['id']) for c in P['calc']), key=lambda x: (-x[0], x[1]))[:top]
        out.append(['{}-{:02d}'.format(b // 100, b % 100), [[i, rnd(r * 100, 1)] for r, i in v]])
    return out[::-1]


def pick_targets(stocks, t):
    """t번째 거래일 저녁 기준 대표 기업: 상장 40거래일 이상, 20일 평균 거래대금 하한을 넘는 기업 가운데 시가총액 상위."""
    v = []
    for x in stocks:
        last = next((c for c in reversed(x['close'][:t + 1]) if c), None)
        value = mean([(c or 0) * q for c, q in zip(x['close'][max(0, t - 19):t + 1], x['vol'][max(0, t - 19):t + 1])]) / 1e8
        if last and value >= TARGET_VALUE and sum(1 for c in x['close'][max(0, t - 59):t + 1] if c) >= 40:
            v.append((-last * x['shares'], x['code']))
    return [c for _, c in sorted(v)[:TARGETS]]


def load_ohlc(ctx, x, cal, end):
    """[(날짜, 시가, 고가, 저가, 종가, 거래량)] 수급 확정일(end)까지. 거래정지일(거래량 0)도 증권사 차트처럼 평균에 넣는다.

    값이 하나라도 빠진 날은 네이버 일봉으로 채우고, 이미 쓰고 있는 종가(closeBy)와 크게 다르면 네이버만 쓴다. 채운 봉도 그 종가와 크게 다르면 버린다.
    그래도 없는 날은 비워 둔다. 기준일 종가가 표에 싣는 값(소수 첫째 자리)과 다르면 기준일도 비운다.
    """
    by = x['closeBy']

    def far(d, c):
        return d in by and abs(c / by[d] - 1) > PRICE_GAP
    y = {}
    try:
        r = (ctx.fetch_json(yahoo_url(x, cal), label='야후 일봉(이평선) ' + x['name']) or {})['chart']['result'][0]
        q = r['indicators']['quote'][0]
        for ts, *v in zip(r['timestamp'], q['open'], q['high'], q['low'], q['close'], q['volume']):
            if all(v[:4]) and min(v[:4]) > 0:
                o, h, l, c = [float(a) for a in v[:4]]
                y[ymd(datetime(1970, 1, 1) + timedelta(seconds=ts, hours=9))] = (o, max(o, h, l, c), min(o, h, l, c), c, float(v[4] or 0))
    except (KeyError, IndexError, TypeError):
        pass
    days = {d for d in cal if d <= end}
    y = {d: v for d, v in y.items() if d in days and (d in by or not v[4])}
    first = min([*y, *by] or [end])
    off = any(far(d, v[3]) for d, v in y.items())
    if off or any(d not in y for d in days if d >= first):
        n, s = {}, ctx.fetch('https://api.finance.naver.com/siseJson.naver?symbol={}&requestType=1&startTime={}&endTime={}&timeframe=day'.format(x['code'], cal[0], end), label='네이버 일봉(이평선) ' + x['name'])
        for g in re.findall(r'\["(\d{8})"' + r',\s*([\d.]+)' * 5, s or ''):
            o, h, l, c, v = [float(a) for a in g[1:]]
            if c > 0 and int(g[0]) in days and (not v or min(o, h, l) > 0) and not far(int(g[0]), c):
                o, h, l = o or c, h or c, l or c      # 거래정지일은 시가·고가·저가가 0으로 온다
                n[int(g[0])] = (o, max(o, h, l, c), min(o, h, l, c), c, v)
        y = n if off else {**n, **y}
    return [(d,) + y[d] for d in sorted(y) if d != end or d not in by or rnd(y[d][3], 1) == rnd(by[d], 1)]


def moving_avg(c, n):
    """n일 단순이동평균. 이력이 모자라거나 시세가 없는 날(None)이 낀 구간은 None."""
    return [None if i < n - 1 or None in c[i - n + 1:i + 1] else mean(c[i - n + 1:i + 1]) for i in range(len(c))]


def line_events(bars, m):
    """전날 종가가 이동평균선 m 위였고 오늘 저가가 선까지 내려온 날 [(번호, 종가가 선 이상이었나)]. 정해 둔 숫자가 없는 가장 단순한 셈이다."""
    return [(i, bars[i][4] >= m[i]) for i in range(1, len(bars)) if None not in (m[i - 1], m[i]) and bars[i][5] and bars[i - 1][4] > m[i - 1] and bars[i][3] <= m[i]]


def line_part(bars, days):
    """그림 자료와 이동평균선 기록. days는 그릴 거래일(최근 LINE_LOOK일)보다 앞쪽까지 담은 목록이고, 앞부분의 종가는 화면에서 이동평균선을 이어 그리는 데 쓴다.

    lines: [[며칠선, 종가와 선의 거리 %, [지지 k+1 또는 이탈 -(k+1), …]], …]. k는 최근 LINE_LOOK일 안의 번호. 어느 선이 맞는지는 고르지 않는다.
    """
    by = {b[0]: b for b in bars}
    v = [by.get(d) for d in days]
    if not v[-1] or sum(1 for b in v if b) < 20:
        return None
    first, show, c = len(days) - LINE_LOOK, v[-LINE_LOOK:], [b and b[4] for b in v]
    top = max(b[5] for b in show if b) or 1.0

    def col(k, use):
        return [b and rnd(b[k], 1) for b in use]
    lines = []
    for n in LINE_DAYS:
        m = moving_avg(c, n)
        lines.append([n, None if m[-1] is None else rnd((c[-1] / m[-1] - 1) * 100), [(i - first + 1) * (1 if ok else -1) for i, ok in line_events(v, m) if i >= first]])
    return {'lines': lines, 'c': col(4, v), 'o': col(1, show), 'h': col(2, show), 'l': col(3, show), 'v': [b and int(round(b[5] / top * 100)) for b in show]}


def month_high(cal, close):
    """마지막 종가가 최근 12개월의 월말 종가 가운데 가장 높은가. 진행 중인 달은 마지막 날 종가를 쓴다. 이어진 열두 달의 월말 종가 가운데 하나라도 없으면 None."""
    end = month_ends(cal)[-12:]
    v = [close[i] for _, i in end]
    return v[-1] >= max(v) if len(v) == 12 and all(v) else None


def flow_part(P, x):
    """기업 한 줄의 수급 부분: 비었나 찼나, 기관 누적 순매수, 막대. 거래가 멈춘 기업은 판정과 막대를 비운다."""
    f, show = x.get('flow') or {}, P['flowDays'][-SERIES_DAYS:]
    q = flow_features(P['flowDays'], f, x['shares'], P.get('osc_pct', DEFAULTS['osc_pct']), stopped=x.get('halt') or x['code'] in (P.get('stop') or ()), error=x.get('flowFail'))
    run, held = 0.0, []
    for d in show:      # 빠진 날부터는 누적을 알 수 없다
        run = None if run is None or d not in f else run + f[d][1] / x['shares'] * 100
        held.append(rnd(run, 3))
    return {
        'fill': q['fill'], 'up': None if q['up'] is None else q['up'] == 1,
        'flow5Pct': rnd(sum(q['w5']), 3) if q['w5'] else None, 'inst20Pct': rnd(q['w20'][1], 3) if q['w20'] else None,
        'series': {'osc': [rnd(v, 4) for v in q['show']], 'inst': held}}


def company_row(P, x, sid, sector, flags):
    """기업 한 줄: 현재가, 수급이 비었나 찼나, 기관 누적 순매수, 그림 자료."""
    return {
        'code': x['code'], 'name': x['name'], 'market': x['market'], 'sectorId': sid, 'sector': sector, 'price': rnd(x['last'], 1), 'capEok': rnd(x['cap'], 0), **{'ret{}'.format(n): rnd(ret_n(x['close'], n)) for n in (1, 5, 20, 60)},
        **flow_part(P, x), 'high12': x.get('high12'), 'chart': x.get('chart'), 'flags': flags}


def rotation_view(ctx, P, rows1, by, warns, live, old=None):
    """수급이 확정된 마지막 거래일 저녁 기준. 현재가와 등락률만 지금 값이다."""
    cal, calc = P['cal'], P['calc']
    e = cal.index(P['flowDate'])
    if e - PASS_DAYS + 1 < P['lookback'] or e < max(BREADTH_LINES) + 19:
        raise ScanError('코스피 이력이 {}거래일뿐이라 섹터 추세를 따질 수 없습니다'.format(e + 1))
    try:
        mood = mood_view(ctx, P, old)
    except Exception as ex:      # 시황 자료가 없어도 섹터와 기업은 보여 준다
        traceback.print_exc()
        mood = ctx.warn('시황 자료 계산 실패({})'.format(type(ex).__name__))
    secs = [s for _, s in sorted((sector_trend(P, c) for c in calc), key=lambda v: -v[0])]
    name, ids = {r['id']: r['name'] for r in rows1}, [s['id'] for s in secs if s['pass']]

    def targets(i, key):
        m = [x for x in by[i][key] if x['last'] and not x['stale'] and not x['halt'] and x['code'] not in (P.get('stop') or ())]
        t = pick_targets(m, e)
        return sorted((x for x in m if x['code'] in t), key=lambda x: -x['cap'])
    best = {i: targets(i, 'members') for i in ids}
    short = [i for i in ids if len(best[i]) < TARGETS and len(by[i]['eligible']) > len(by[i]['members'])]
    if short:      # 지수에 쓰는 시총 상위 기업만으로 다 채우지 못한 섹터는 나머지 기업도 본다
        prepare_stocks(ctx, P, [x for i in short for x in by[i]['eligible']], 1, live, 2, 61, 62)
        best.update({i: targets(i, 'eligible') for i in short})
    picked = [(i, x) for i in ids for x in best[i]]
    stocks = [x for _, x in picked]
    prepare_stocks(ctx, P, stocks, 2, live, 2, 62, 63)
    days = cal[max(0, e - LINE_LOOK - max(LINE_DAYS) + 1):e + 1]

    def one(x):
        try:
            return line_part(load_ohlc(ctx, x, cal, cal[e]), days)
        except (ValueError, IndexError, ZeroDivisionError):
            return None
    for x, s in zip(stocks, ctx.pmap(one, stocks, 8)):
        x['chart'], x['high12'] = s, month_high(cal[:e + 1], x['close'][:e + 1])
    bad = [x['name'] for x in stocks if not x['chart']]
    if bad:
        ctx.warn('{}종목은 기준일 일봉을 확인할 수 없어 이동평균선을 그리지 않았습니다({})'.format(len(bad), ', '.join(bad[:5])))
    return {'asOf': dash(cal[e]), 'mood': mood, 'sectors': secs, 'passed': sum(s['pass'] for s in secs), 'total': len(secs), 'months': sector_months(P), 'lineDates': [dash(d) for d in days[-LINE_LOOK:]],
            'rows': [company_row(P, x, i, name[i], list(warns.get(x['code'], []))) for i, x in picked], 'check': ROT_CHECK, 'rules': ROT_RULES}


def public_chart(c):
    """공개용 그림 자료. 마지막 종가를 100으로 환산하고 0.5% 간격으로 반올림해 과거 시세를 그대로 되살리지 못하게 한다."""
    b = next((v for v in reversed((c or {}).get('c') or []) if v), None)
    return c and dict(c, **{k: [v and rnd(100 * 1.005 ** round(math.log(v / b) / math.log(1.005))) for v in c[k]] for k in 'cohl'})


# =====================================================================
# 통합 투자: 종가 후보, 상한가·거래량, 거래량 급감, 아침 갭, 수급 전환
# =====================================================================
# 고르는 숫자는 사용자의 뮤즈 "통합 투자 대시보드" 기준을 그대로 쓴다. 성적을 보고 바꾸지 않는다.
BOARD_BARS = 65                    # 목록을 만드는 데 필요한 일봉 거래일 수
LIMIT_UP, BIG_VOL = 29.0, 1e7      # 상한가로 보는 종가 등락률(%), 거래량 목록의 하한(주)
DRY_RATE, DRY_VALUE = 30.0, 50.0   # 거래량 급감: 전 거래일 대비(%), 전 거래일 거래대금 하한(억원)
CLOSE_VALUE = 100.0                # 종가 후보의 거래대금 하한(억원)
TURN_CAP = 1000.0                  # 수급 전환에서 보는 최소 시가총액(억원)
GAP_LOOK, REC_DAYS, LIMIT_DAYS = 59, 20, 14      # 종목별 시가 갭을 되짚는 횟수, 목록별 아침 성적 일수, 상한가 지난 목록 일수
BOARD_RULES = {'limit': LIMIT_UP, 'bigVol': BIG_VOL / 1e4, 'dryRate': DRY_RATE, 'dryValue': DRY_VALUE, 'closeValue': CLOSE_VALUE, 'turnCap': TURN_CAP, 'gapLook': GAP_LOOK, 'recDays': REC_DAYS}
# 과거 시험(2027-01-02, 따로 짠 두 코드로 계산해 일치). [왕복 비용 0.23%를 뺀 평균 %, 같은 날 비교군과의 차이 %p]. o로 시작하면 다음 날 시가에 산 경우. 하루치를 먼저 평균하고 그 값을 모든 날에 걸쳐 평균했다.
# upGap은 비용을 뺀 하루 평균이 플러스였던 날의 비율(%), trim은 가장 좋았던 1%를 뺀 평균, turn은 수급이 확정된 다음 거래일 종가에 산 경우.
BOARD_CHECK = {
    'from': '2018-01', 'to': '2026-12', 'cost': 0.23,
    'pre': {'n': 7661, 'gap': [-0.08, -0.02], 'd1': [-0.40, -0.13], 'd5': [-0.51, -0.13], 'd20': [-0.88, -0.25]},
    'hold': {'n': 3507, 'gap': [0.35, 0.41], 'd1': [-0.27, 0.00], 'd5': [-1.06, -0.66], 'd20': [-1.91, -1.25], 'upGap': 38.6, 'trimGap': 0.04},
    'fall': {'n': 9416, 'gap': [0.03, 0.09], 'd1': [-0.23, 0.04], 'd5': [-0.81, -0.45], 'd20': [-1.97, -1.35]},
    'rest': {'n': 51903, 'gap': [-0.07, -0.01], 'd1': [-0.51, -0.24], 'd5': [-0.63, -0.27], 'd20': [-1.47, -0.75]},
    'limit': {'n': 8455, 'o1': [-2.96, -2.65], 'o5': [-5.56, -5.36], 'o20': [-8.74, -9.01]},
    'vol': {'n': 29528, 'gap': [0.04, 0.16], 'd1': [-0.46, -0.26], 'd5': [-1.44, -1.35], 'd20': [-2.73, -2.95]},
    'close': {'n': 62800, 'from': '2022-02', 'gap': [-0.06, -0.06], 'd1': [-0.22, 0.07], 'd5': [-0.28, 0.28], 'd20': [0.05, 1.18], 'trim20': -0.81},
    'turn': {'n': 288826, 'from': '2022-02', 'd1': [-0.21, -0.01], 'd5': [-0.11, -0.00], 'd20': [0.10, -0.02]}}


def parse_ohlc(j, since):
    """야후 일봉 {날짜: (시가, 고가, 저가, 종가, 거래량)}. since 이후, 거래가 있던 날만."""
    out = {}
    try:
        r = j['chart']['result'][0]
        q = r['indicators']['quote'][0]
        for ts, *v in zip(r['timestamp'], q['open'], q['high'], q['low'], q['close'], q['volume']):
            d = ymd(datetime(1970, 1, 1) + timedelta(seconds=ts, hours=9))
            if d >= since and all(v) and min(v) > 0:
                o, h, l, c, n = [float(x) for x in v]
                out[d] = (o, max(o, h, l, c), min(o, h, l, c), c, n)
    except (KeyError, IndexError, TypeError):
        pass
    return out


def board_bars(s, cal, now):
    """달력의 마지막 BOARD_BARS일에 맞춘 일봉 목록. 없는 날과 믿기 어려운 날은 None. now: 'live' 장중, 'done' 막 끝나 야후 일봉이 덜 찼을 수 있는 때, 그 밖에는 None.

    오늘 값은 네이버 실시간(s['now'])의 시가·고가·저가·현재가·거래량을 한 묶음으로 쓴다. 시각이 다른 값을 섞거나 거래량을 어림하지 않는다.
    마감한 날은 이미 쓰고 있는 종가와 1%보다 더 다른 일봉을 권리락 처리 등이 어긋난 것으로 보고 버린다.
    """
    oh, c, out = s.get('oh') or {}, s['close'] if s.get('close') and s['close'][-1] else s['uc'], []
    for d, x in list(zip(cal, c))[-BOARD_BARS:]:
        b, q = oh.get(d), s.get('now') if now and d == cal[-1] else None
        if now == 'live' and d == cal[-1]:
            b = None if s['halt'] else q or b
        elif not x or not b or abs(b[3] / x - 1) > 0.01:
            b = (q[0], max(q[1], x), min(q[2], x), x, q[4]) if x and q and not s['halt'] else None
        out.append(b)
    return out


def quote_bar(x, day):
    """네이버 실시간 한 종목을 (시가, 고가, 저가, 현재가, 거래량)으로. 그날 값이 아니거나 거래가 없으면 None. 시간외(NXT) 값은 응답에 따로 있어 섞이지 않는다."""
    if x['day'] != day or x['halt'] or not x['vol'] or not x['px']:
        return None
    o, h, l = [v if v and v > 0 else None for v in x.get('ohl') or (None,) * 3]
    return o, max(h or x['px'], x['px']), min(l or x['px'], x['px']), x['px'], x['vol']


def bar_move(b, i, k=3):
    """i번째 날 값(k: 0 시가, 1 고가, 3 종가)이 전 거래일 종가에서 몇 % 움직였나. 하루 가격제한폭을 넘으면 None."""
    if i < 1 or not b[i] or not b[i - 1] or not b[i][k]:
        return None
    x = b[i][k] / b[i - 1][3] - 1
    return round(x * 100, 7) if abs(x) <= DAILY_LIMIT else None      # 꼭 1%인 값이 소수 오차로 경계를 넘나들지 않게 한다


def bar_value(b, i):
    """거래대금(억원) 근사: 종가 × 거래량."""
    return b[i][3] * b[i][4] / 1e8 if i >= 0 and b[i] else 0.0


def dry_kind(b, i):
    """거래량 급감의 갈래. 해당하지 않으면 None. pre 전조, hold 전날 급등·유지, fall 전날 급등·하락, rest 나머지."""
    r, r0 = bar_move(b, i), bar_move(b, i - 1)
    if r is None or r0 is None or b[i][4] * 100 > b[i - 1][4] * DRY_RATE or bar_value(b, i - 1) < DRY_VALUE:
        return None
    past = [x and x[4] for x in b[max(0, i - 21):i - 1]]
    if len(past) == 20 and all(past) and b[i - 1][4] >= 2 * mean(past) and -1 <= r <= 1:
        if not b[i][0]:
            return None      # 시가를 몰라 전조인지 가릴 수 없다. 다른 갈래로 넘기지 않는다
        if b[i][3] < b[i][0]:
            return 'pre'
    return 'rest' if r0 < 10 else 'hold' if r >= -1 else 'fall'


def inst_run(flow, days):
    """days(오래된 순)의 마지막 날부터 기관 순매수가 며칠째 이어졌나."""
    n = 0
    for d in reversed(days):
        if d not in flow or flow[d][1] <= 0:
            break
        n += 1
    return n


def close_pass(s, b, i, cal):
    """종가 후보의 시세·수급 조건. i일 종가 기준이고 수급은 그 전 거래일까지만 본다(당일 확정 수급은 저녁에 나온다)."""
    r, at = bar_move(b, i), len(cal) - BOARD_BARS + i
    w, f = cal[at - 5:at], s.get('flow') or {}
    return (r is not None and r < LIMIT_UP and bar_value(b, i) >= CLOSE_VALUE and all(d in f for d in w)
            and f[w[-1]][1] > 0 and f[w[-2]][1] > 0 and sum(f[d][1] for d in w) > 0)


def board_lists(B, i):
    """i번째 날의 목록 {limit, touch, vol, dry: {종목: 갈래}}. B는 {코드: 일봉 목록}."""
    out = {'limit': [], 'touch': [], 'vol': [], 'dry': {}}
    for c, b in B.items():
        r = bar_move(b, i)
        if r is None:
            continue
        if r >= LIMIT_UP:
            out['limit'].append(c)
        elif (bar_move(b, i, 1) or 0) >= LIMIT_UP:
            out['touch'].append(c)
        if b[i][4] >= BIG_VOL:
            out['vol'].append(c)
        k = dry_kind(b, i)
        if k:
            out['dry'][c] = k
    return out


def board_load(ctx, P, uni, live):
    """통합 투자에 쓸 일봉과 수급을 채운다. 앞 단계에서 이미 받은 것은 다시 묻지 않는다."""
    cal = P['cal']
    first = cal[-BOARD_BARS:]

    def bars(s):
        s['oh'] = parse_ohlc(ctx.fetch_json(yahoo_url(s, first), label='야후 일봉(목록) ' + s['name']), first[0])
    ctx.pmap(bars, [s for s in uni if not s.get('oh') and not s['halt']], 14)
    hm = now_kst().hour * 100 + now_kst().minute
    now = 'live' if live else 'done' if cal[-1] == ymd(now_kst()) and hm < FLOW_FINAL_HM else None
    q = load_quotes(ctx, uni) if now else {}
    P['stop'] = {s['code'] for s in uni if s['halt'] or q.get(s['code'], {}).get('halt')}      # 업종 목록을 받은 뒤에 멈춘 기업까지
    for s in uni:
        s['now'] = quote_bar(q[s['code']], dash(cal[-1])) if s['code'] in q else None
    B = {s['code']: board_bars(s, cal, now) for s in uni}
    n = BOARD_BARS
    hot = {c for i in (n - 1, n - 2) for v in board_lists(B, i).values() for c in v}
    want = [s for s in uni if not s['halt'] and not s.get('flowPages') and (s['cap'] >= TURN_CAP or s['code'] in hot or any(bar_value(B[s['code']], i) >= CLOSE_VALUE for i in range(n - REC_DAYS - 2, n)))]

    def fl(s):
        return load_flows(ctx, s, 1, P['todayFlowOk'], P.get('today'))
    ctx.pmap(fl, want, 10)
    P['bars'] = B


def board_money(P, uni):
    """R(외국인+기관 5거래일 순매수 ÷ 시가총액)로 본 업종과, 마이너스에서 플러스로 돌아선 기업."""
    fd, days, stop = P['flowDays'], P['flowDays'][-10:], P.get('stop') or ()

    def ind(v, k):
        return sum(sum(flow_sums(x, fd[len(fd) - k - 5:len(fd) - k])[2:]) for x in v) / sum(x['last'] * x['shares'] / 1e8 for x in v) * 100
    rows = []
    for c in P['calc']:
        v = [x for x in c['fm'] if x['code'] not in stop and x['last'] and all(d in x['flow'] and d in x['closeBy'] for d in fd[-8:])]      # 두 기간을 같은 기업끼리 견준다
        if v and len(v) * 2 >= len(c['fm']):
            a, b = ind(v, 0), ind(v, 3)
            rows.append([c['id'], rnd(a, 3), rnd(a - b, 3)])
    rows.sort(key=lambda x: -x[1])
    both = {'in': 0, 'out': 0, 'plus': 0, 'total': 0}
    turn = []
    for s in uni:
        f = s.get('flow') or {}
        if s['code'] in stop or s['cap'] < TURN_CAP or any(d not in f for d in days):
            continue
        fo, og = [sum(f[d][j] for d in days[-5:]) for j in (0, 1)]
        both['total'] += 1
        both['in'] += fo > 0 and og > 0
        both['out'] += fo < 0 and og < 0
        r = [sum(sum(f[d]) for d in days[t - 4:t + 1]) / s['shares'] * 100 for t in range(4, 10)]      # 다섯 거래일 전부터 지금까지
        both['plus'] += r[-1] > 0
        if r[-1] > 0 and min(r[:-1]) <= 0:
            ago = next(k for k in range(1, 6) if r[-1 - k] <= 0)
            turn.append([s['code'], rnd(r[-1], 3), rnd(r[-1] - r[-4], 3), ago])
    turn.sort(key=lambda x: -x[1])
    return {'ind': rows, 'counts': both, 'turn': turn}


def board_view(ctx, P, secs, uni, warns, live):
    """목록과 그 재료. 목록은 사고팔라는 신호가 아니다. 과거 시험 결과(BOARD_CHECK)를 함께 싣는다."""
    cal, B, by, n = P['cal'], P['bars'], {s['code']: s for s in uni}, BOARD_BARS
    hm = now_kst().hour * 100 + now_kst().minute
    g = n - 1                                          # 아침 갭을 재는 날(달력의 마지막 날)
    e = g - 1 if live and hm < 1430 else g             # 목록의 기준일. 장이 한참 남았을 때는 그날 거래량이 덜 쌓여 전 거래일 목록을 보여 준다
    sector = {x['id']: x['name'] for x in secs}
    days = cal[-n:]
    block = {c for c, v in warns.items() if any(w['level'] == 'block' for w in v)}

    def sized(i):      # 그날 종가로 시가총액을 다시 재서, 그날에는 대상이 아니던 작은 기업을 뺀다
        return {c: b for c, b in B.items() if b[i] and b[i][3] * by[c]['shares'] / 1e8 >= UNI_MIN_CAP}
    U = {i: sized(i) for i in range(n - REC_DAYS - 2, n)}
    L = {i: board_lists(U[i], i) for i in {e, g - 1}}
    close = {i: [c for c in U[i] if c not in block and close_pass(by[c], B[c], i, cal)] for i in L}
    ask = sorted({c for v in close.values() for c in v})
    fin = dict(zip(ask, ctx.pmap(lambda c: load_financials(ctx, by[c], sector.get(by[c]['indId'], '')), ask, 10)))
    for i in close:
        close[i] = [c for c in close[i] if (fin[c] or {}).get('ok')]

    def gaps(b):
        v = [bar_move(b, i, 0) for i in range(g - GAP_LOOK, g)]      # 오늘 아침 시가는 견줄 대상이므로 평균에 넣지 않는다
        v = [x for x in v if x is not None]
        return [rnd(mean(v)), rnd(sum(x > 0 for x in v) / len(v) * 100, 0), len(v)] if len(v) >= 30 else [None, None, len(v)]

    def fact(c):
        s, b, at = by[c], B[c], len(cal) - n + e
        f, w = s.get('flow') or {}, cal[at - 5:at]
        o, h, l, x, v = b[e]
        ok = all(d in f for d in w)
        return [rnd(bar_move(b, e), 1), rnd(bar_value(b, e), 0), rnd(v / 1e4, 0 if v >= 1e5 else 1), rnd((x - l) / (h - l) * 100, 0) if h > l else None,
                rnd(v / b[e - 1][4] * 100, 0) if b[e - 1] else None, rnd(bar_move(b, e - 1), 0), rnd(bar_value(b, e - 1), -1 if bar_value(b, e - 1) >= 100 else 0) if b[e - 1] else None,
                rnd(sum(f[d][1] for d in w) / s['shares'] * 100, 3) if ok else None, inst_run(f, cal[:at]) if ok else None] + gaps(b)

    stop = P.get('stop') or ()

    def alive(v):      # 지금 거래가 멈춘 기업은 지금 목록에서 뺀다. 아침 갭과 지난 기록은 그대로 둔다
        return [c for c in v if c not in stop]
    now = {k: {c: v[c] for c in alive(v)} if k == 'dry' else alive(v) for k, v in L[e].items()}
    pick = alive(close[e])

    def size(v):
        return sorted(v, key=lambda c: -bar_value(B[c], e))

    def after(c, i):      # 상한가로 마감한 다음 날의 시가와 종가
        return [c, rnd(bar_move(B[c], i + 1, 0), 1), rnd(bar_move(B[c], i + 1), 1) if i + 1 < g or not live else None] if i + 1 <= g else [c, None, None]
    top = e - 1 if live and e == g else e              # 아직 끝나지 않은 날의 상한가는 지난 상한가가 아니다
    past = [[dash(days[i]), [after(c, i) for c in board_lists(U[i], i)['limit']]] for i in range(top, top - LIMIT_DAYS, -1)]

    # 아침 갭: 직전 거래일 목록이 다음 날 어떻게 열렸나
    def morning(i, extra=None):
        v = {c: bar_move(B[c], i + 1, 0) for c in U[i]}
        m = [x for x in v.values() if x is not None]
        x = board_lists(U[i], i)
        kinds = {'limit': x['limit'], 'vol': [c for c in x['vol'] if c not in x['limit']], 'hold': [c for c, k in x['dry'].items() if k == 'hold'],
                 'close': extra if extra is not None else [c for c in U[i] if close_pass(by[c], B[c], i, cal)]}
        return v, rnd(mean(m)) if m and len(m) >= len(v) / 2 else None, kinds
    gap, mkt, kinds = morning(g - 1, close[g - 1])
    rows = [[c, [k for k, v in kinds.items() if c in v], rnd(gap[c], 1), rnd(bar_move(B[c], g), 1)] for c in sorted({c for v in kinds.values() for c in v})]
    rows.sort(key=lambda x: (x[2] is None, -(x[2] or 0)))
    opened = [gap[c] for c in kinds['close'] if gap[c] is not None]
    rec = []
    for i in range(g - 1, g - 1 - REC_DAYS, -1):
        v, m, ks = morning(i)
        row = [dash(days[i]), m]                       # 시세를 절반도 못 받은 날은 날짜만 두고 비운다
        for k in ('limit', 'vol', 'hold', 'close'):
            x = [v[c] for c in ks[k] if v[c] is not None and m is not None]
            row.append([rnd(mean(x)) if x else None, len(x)])
        rec.append(row)
    codes = sorted(c for c in {c for v in now.values() for c in v} | set(pick) | {x[0] for x in rows} if B[c][e])
    for i in sorted({e, g}):
        miss = sum(1 for s in uni if s['code'] not in stop and not (B[s['code']][i] and B[s['code']][i][0]))
        if miss > len(uni) * 0.05:
            P.setdefault('boardGaps', []).append('통합 투자: {}종목의 {} 시세를 받지 못했습니다. 목록에서 빠진 기업이 있을 수 있습니다.'.format(miss, dash(days[i])))
    return {'day': dash(days[e]), 'open': e == g and live, 'gapDay': dash(days[g]), 'gapFrom': dash(days[g - 1]), 'flowDay': dash(cal[len(cal) - n + e - 1]), 'prevDay': dash(days[e - 1]),
            'cols': ['r', 'val', 'vol', 'pos', 'vx', 'r0', 'val0', 'i5', 'run', 'gap', 'gapUp', 'gapN'], 'facts': {c: fact(c) for c in codes},
            'close': size(pick), 'limit': size(now['limit']), 'touch': size(now['touch']), 'vol': size(now['vol']),
            'dry': [[c, now['dry'][c]] for c in sorted(now['dry'], key=lambda c: -bar_value(B[c], e - 1))], 'past': past,
            'gap': {'market': mkt, 'close': [rnd(mean(opened)) if opened else None, len(opened), len(kinds['close'])], 'rows': rows}, 'rec': rec, 'money': board_money(P, uni), 'check': BOARD_CHECK, 'rules': BOARD_RULES}


# =====================================================================
# 수급 오실레이터: 모든 기업에 같은 식을 쓴다. 섹터의 추세나 업종 순위는 보지 않는다
# =====================================================================
FLOW_VER, FLOW_NEED, FLOW_LOOK = 1, OSC_WINDOW + 20, 120      # 자료 형식, 이어진 거래일 하한, 되짚는 거래일 수(네이버 두 쪽)
FLOW_COLS = ['fill', 'pct', 'p3', 'st', 'up', 'flip', 'rsn', 'z', 'run', 'runF', 'runI', 'f5', 'i5', 'f20', 'i20', 'm120', 'max', 'osc']
FLOW_KEYS = ['ver', 'asOf', 'oscPct', 'need', 'days', 'asked', 'missed', 'reused', 'cols', 'rows']
FLOW_ST = {'none': 0, 'zone': 1, 'deep': 2, 'turn': 3}
FLOW_WHY = {'halt': 1, 'nodata': 1, 'fetch': 1, 'date': 2, 'short': 2, 'gap': 2}      # 계산하지 못한 이유와 그 줄의 칸 수
OSC_MISS, OSC_CHARS, OSC_TOP = '.', 'ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789abcdefghijklmnopqrstuvw', 29      # 막대 한 칸 = 한 글자. 가운데 글자 '3'이 0이다
# 칸마다 (정수만, 최소, 최대, 비어도 되는가). 이 범위를 벗어난 줄이 하나라도 있으면 공개 파일을 만들지 않는다.
# 80일 넘게 이어진 기업만 값이 있으므로 단기 합계와 연속 일수는 비어 있을 수 없다
FLOW_RANGE = {'fill': (1, 0, 100, 0), 'pct': (0, 0, 100, 0), 'p3': (0, 0, 100, 0), 'st': (1, 0, 3, 0), 'up': (1, 0, 1, 1), 'flip': (1, 0, 3, 0), 'rsn': (1, 1, 7, 0), 'z': (0, -8, 8, 0),
              'run': (1, -20, 20, 0), 'runF': (1, -20, 20, 0), 'runI': (1, -20, 20, 0), 'f5': (0, -1e4, 1e4, 0), 'i5': (0, -1e4, 1e4, 0), 'f20': (0, -1e4, 1e4, 0), 'i20': (0, -1e4, 1e4, 0),
              'm120': (1, -100, 100000, 1), 'max': (0, 0, 1e5, 0)}
FLOW_DIGITS = {'pct': 1, 'p3': 1, 'z': 2, 'f5': 3, 'i5': 3, 'f20': 3, 'i20': 3, 'max': 5}      # 소수 자릿수
FLOW_BUDGET, FLOW_STOP = 360.0, 10      # 모든 기업 수급에 쓰는 최대 시간(초), 잇달아 이만큼 실패하면 막힌 것으로 보고 그만 묻는다


def real_date(v):
    """'2026-12-30'처럼 적힌 실제 달력 날짜인가."""
    if not isinstance(v, str) or not re.fullmatch('[0-9]{4}-[0-9]{2}-[0-9]{2}', v):
        return False
    try:
        return bool(datetime(int(v[:4]), int(v[5:7]), int(v[8:])))
    except ValueError:
        return False


def flow_window(days, flow, shares, n):
    """최근 n거래일의 (외국인, 기관) 순매수 ÷ 상장주식 수(%). 하루라도 빠지면 None. 빠진 날을 0으로 보지 않는다."""
    w = days[-n:]
    if not flow or not shares or shares <= 0 or len(w) < n or any(d not in flow for d in w):
        return None
    return tuple(sum(flow[d][j] for d in w) / shares * 100 for j in (0, 1))


def flow_pct(days, flow, shares, n):
    w = flow_window(days, flow, shares, n)
    return None if w is None else rnd(sum(w)) + 0.0


def osc_text(v):
    """막대 60칸을 글자 60개로 줄인다. (절댓값 최대, 글자열). 0이 아닌 값은 아무리 작아도 부호가 남는다.

    최댓값도 반올림해서 0이 되면 화면에서 되돌릴 때 부호가 사라지므로 가장 작은 눈금(0.00001)으로 적는다. 그때의 높이는 실제보다 크다.
    """
    mx = max((abs(x) for x in v if x is not None), default=0.0)

    def ch(x):
        if x is None:
            return OSC_MISS
        k = int(round(x / mx * OSC_TOP)) if mx else 0
        return OSC_CHARS[OSC_TOP + (k or (x > 0) - (x < 0))]
    return (rnd(mx, 5) or 0.00001) if mx else 0.0, ''.join(ch(x) for x in [None] * (SERIES_DAYS - len(v)) + v)


def flow_features(days, flow, shares, osc_pct, *, stopped=False, error=None, params=OSC_PARAMS):
    """수급 오실레이터의 하나뿐인 계산. days는 수급 확정일로 끝나는 거래일 목록, flow는 {날짜: (외국인, 기관) 순매수 주식 수}.

    확정일부터 거꾸로 세어 하루라도 빠지면 그 앞은 쓰지 않는다. 이어진 날이 FLOW_NEED일보다 짧으면 why에 [이유, 덧붙일 값]을 적고 나머지는 비운다.
    """
    flow, use = flow or {}, []
    for d in reversed(days[-FLOW_LOOK:]):
        if d not in flow:
            break
        use.append(d)
    use.reverse()
    n, why = len(use), None
    if stopped:
        why = ['halt']      # 거래가 멈춘 동안 0으로 쌓인 수급으로 빈집을 매기지 않는다
    elif not shares or shares <= 0 or not flow and not error:
        why = ['nodata']
    elif error:
        why = ['fetch']      # 두 쪽 중 한 쪽만 받은 것을 신규 상장으로 적지 않는다
    elif not n:
        why = ['date', dash(max([d for d in flow if d <= days[-1]] or flow))]
    elif n < FLOW_NEED:
        why = ['short' if n == sum(1 for d in days if d in flow) else 'gap', n]
    q = {'why': why, 'n': n, 'days': use, 'show': [None] * min(SERIES_DAYS, len(days)), 'class': None}
    q.update({k: None for k in FLOW_COLS})
    for k in (5, 20):
        w = flow_window(days, flow, shares, k)
        q['w{}'.format(k)] = w
        if w:
            q['f{}'.format(k)], q['i{}'.format(k)] = [rnd(x, 3) + 0.0 for x in w]
    if q['w20']:      # 20일이 이어져 있으면 오실레이터를 내지 못하는 기업도 연속 일수는 낸다
        v = [flow[d] for d in days[-HIST_DAYS:]]
        q['runF'], q['runI'], q['run'] = streak([x[0] for x in v]), streak([x[1] for x in v]), streak([x[0] + x[1] for x in v])
    if why:
        return q
    ff, oo = [[flow[d][j] / shares * 100 for d in use] for j in (0, 1)]
    a = [sum(flow[d]) / shares * 100 for d in use]
    macd, sig, osc = flow_oscillator(a, params)
    c = classify_osc(osc, a, osc_pct)
    st = c['status']
    q['show'] = [osc[i] if i >= OSC_WINDOW - 1 else None for i in range(max(0, n - SERIES_DAYS), n)]      # 60일을 채운 날부터 그린다
    q['show'] = [None] * (min(SERIES_DAYS, len(days)) - len(q['show'])) + q['show']
    mx, text = osc_text(q['show'])
    q.update({'foreign': ff, 'inst': oo, 'both': a, 'macd': macd, 'signal': sig, 'line': osc, 'class': c,
              'fill': int(round(c['pct'])), 'pct': rnd(c['pct'], 1), 'p3': rnd(c['pct3'], 1), 'st': FLOW_ST[st], 'up': None if osc[-1] == osc[-2] else int(osc[-1] > osc[-2]), 'flip': c['flipDays'] or 0,
              'rsn': (c['rising'] + 2 * bool(c['flipDays'])) if st == 'turn' else 4 if st == 'deep' else 5 if st == 'zone' else 6 if c['osc'] >= 0 else 7,
              'z': rnd(c['z']) + 0.0, 'max': mx, 'osc': text})
    return q


def flow_why_text(why, end):
    """계산하지 못한 이유를 목록에 적을 말로."""
    v = why[-1]
    return {'halt': '거래정지', 'nodata': '수급 기록 또는 상장주식 수를 확인하지 못함', 'fetch': '수급 조회 실패', 'date': '수급 확정일이 {}로 기준일({})과 다름'.format(v, dash(end)),
            'short': '수급 이력 {}일(최소 {}일 필요: 신규 상장 등)'.format(v, FLOW_NEED), 'gap': '수급 기록이 빠진 날이 있어 이어진 날이 {}일뿐(최소 {}일 필요)'.format(v, FLOW_NEED)}[why[0]]


def line_gap(s, cal, end, n=120):
    """확정일 종가가 n일 평균선에서 얼마나 떨어져 있나(정수 %). 종가가 하루라도 비면 None. 이미 받아 둔 종가만 쓴다."""
    c, e = s['close'] if s.get('close') and s['close'][-1] else s.get('uc') or [], cal.index(end) + 1
    w = c[max(0, e - n):e]
    return int(round((w[-1] / mean(w) - 1) * 100)) if len(w) == n and all(x and x > 0 for x in w) else None


def flow_row_ok(r):
    """모든 기업 수급의 한 줄이 약속한 모양인가. 값의 종류, 범위, 소수 자릿수, 날짜, 그림 글자까지 본다."""
    if not isinstance(r, list) or not r:
        return False
    if isinstance(r[0], str):
        if len(r) != FLOW_WHY.get(r[0]):
            return False
        return len(r) == 1 or (real_date(r[1]) if r[0] == 'date' else type(r[1]) is int and 0 < r[1] < FLOW_NEED)
    if len(r) != len(FLOW_COLS) or not isinstance(r[-1], str) or len(r[-1]) != SERIES_DAYS:
        return False
    for k, x in zip(FLOW_COLS, r[:-1]):
        whole, lo, hi, empty = FLOW_RANGE[k]
        if x is None and empty:
            continue
        if type(x) not in ((int,) if whole else (int, float)) or not lo <= x <= hi or k in FLOW_DIGITS and round(x, FLOW_DIGITS[k]) != x:
            return False
    bars = r[-1].lstrip(OSC_MISS)
    if len(bars) < FLOW_NEED - OSC_WINDOW + 1 or not set(bars) <= set(OSC_CHARS):
        return False
    return bool(r[FLOW_COLS.index('max')]) or set(bars) == {OSC_CHARS[OSC_TOP]}      # 크기가 0인데 0이 아닌 막대가 있으면 되돌릴 수 없다


def codes_problem(codes):
    """종목 코드가 모두 영문 대문자·숫자 6자리이고 겹치지 않는가."""
    bad = [c for c in codes if not isinstance(c, str) or not re.fullmatch('[0-9A-Z]{6}', c)]
    return '종목 코드 {}개의 형식이 다릅니다({})'.format(len(bad), ', '.join(map(str, bad[:3])))[:120] if bad else '종목 코드가 겹칩니다' if len(set(codes)) != len(codes) else None


def universe_problem(u):
    """시장 목록이 약속한 15열 그대로인가. 다르면 그 이유 한 줄."""
    if not isinstance(u, dict) or set(u) != {'cols', 'rows'} or u['cols'] != UNI_COLS or not isinstance(u['rows'], list) or not u['rows']:
        return '시장 목록의 칸이 다릅니다'
    bad = sum(1 for r in u['rows'] if not isinstance(r, list) or len(r) != len(UNI_COLS))
    return '시장 목록 {}줄의 칸 수가 다릅니다'.format(bad) if bad else codes_problem([r[0] for r in u['rows']])


def flow_problem(f, codes, osc_pct=None):
    """모든 기업 수급 묶음이 깨졌으면 그 이유 한 줄. 멀쩡하면 None. osc_pct를 주면 계산 기준이 같은지도 본다."""
    def whole(k, v=None):      # True는 1과 같다고 나오므로 종류까지 본다
        return type(f[k]) is int and (f[k] >= 0 if v is None else f[k] == v)
    if not isinstance(f, dict) or set(f) != set(FLOW_KEYS) or f['cols'] != FLOW_COLS or not (whole('ver', FLOW_VER) and whole('need', FLOW_NEED) and whole('days', SERIES_DAYS)):
        return '버전이나 칸이 다릅니다'
    p, (lo, hi) = f['oscPct'], LIMITS['osc_pct']
    if not real_date(f['asOf']) or type(p) not in (int, float) or not lo <= p <= hi or not all(whole(k) for k in ('asked', 'missed', 'reused')) or not isinstance(f['rows'], dict):
        return '머리글 값이 다릅니다'
    if osc_pct is not None and p != osc_pct:
        return '과매도 기준이 다릅니다({}, {})'.format(p, osc_pct)
    codes = list(codes)
    why = codes_problem(codes)
    if why:
        return why
    a, b = set(f['rows']), set(codes)
    if a != b:
        return '기업 목록과 맞지 않습니다(빠진 곳 {}, 남는 곳 {})'.format(len(b - a), len(a - b))
    if f['missed'] + f['reused'] > len(codes):
        return '받지 못한 곳과 이어 쓴 곳이 전체 기업보다 많습니다'
    bad = [c for c, r in f['rows'].items() if not flow_row_ok(r)]
    return '{}곳의 값이 약속한 범위를 벗어났습니다({})'.format(len(bad), ', '.join(bad[:3])) if bad else None


def public_flow_all(flow, universe_codes, osc_pct=None):
    """공개 파일에 실을 모든 기업 수급. 여기 적은 항목만 옮긴다. 시장 목록과 한 곳이라도 다르거나 한 줄이라도 모양이 다르면 일부만 싣지 않고 None을 돌려준다(그러면 사이트 만들기가 멈춘다)."""
    codes = list(universe_codes)
    if not isinstance(flow, dict):
        return None
    out = {k: flow.get(k) for k in FLOW_KEYS}
    if flow_problem(out, codes, osc_pct):
        return None
    return dict(out, cols=list(FLOW_COLS), rows={c: list(out['rows'][c]) for c in codes})


def flow_counts(flow):
    """{전체, 계산한 곳, 변곡, 깊은 빈집, 과매도권, 이유별}. 화면과 검사에서 같은 셈을 쓰도록 여기서 센다."""
    v = list(((flow or {}).get('rows') or {}).values())
    ok, k = [r for r in v if len(r) == len(FLOW_COLS)], FLOW_COLS.index('st')
    return {'total': len(v), 'valid': len(ok), **{n: sum(r[k] == i for r in ok) for n, i in FLOW_ST.items()}, 'byWhy': dict(Counter(r[0] for r in v if len(r) < 3))}


def flow_all(ctx, P, uni, market, old=None, budget=FLOW_BUDGET, must=()):
    """시장 목록의 모든 기업에 수급 오실레이터를 낸다. 다른 계산이 모두 끝난 뒤에 불러서, 여기서 조회가 막혀도 앞의 결과는 그대로다.

    수급은 저녁에 한 번만 확정되므로 기준일이 같은 직전 결과가 있으면 그 줄을 이어 쓰고 다시 묻지 않는다. 이유만 적혀 있던 기업, 조회가 실패한 기업, 5일합을 낸 종가가 그때와 같다고 확인하지 못한 기업은 다시 묻는다.
    must는 이어 쓰지 않고 원자료를 끝까지 받을 기업(로테이션의 대표 기업).
    """
    days, rows_u, old = P['flowDays'], market['universe']['rows'], old or {}
    by = {s['code']: s for s in uni}
    order = [by[r[0]] for r in rows_u]
    stop = {s['code'] for s in order if s['halt']} | set(P.get('stop') or ())
    head = {'ver': FLOW_VER, 'asOf': dash(P['flowDate']), 'oscPct': P['osc_pct'], 'need': FLOW_NEED, 'days': SERIES_DAYS}
    prev = old.get('flow') if isinstance(old.get('flow'), dict) else {}
    same = all(prev.get(k) == v for k, v in head.items()) and prev.get('cols') == FLOW_COLS and isinstance(prev.get('rows'), dict)
    before = prev['rows'] if same else {}
    u = ((old.get('market') or {}).get('universe') or {}) if same else {}
    sums = {r[0]: r[-2:] for r in u.get('rows') or []} if u.get('cols') == UNI_COLS else {}
    past = gauge_before(P, old)

    def whole(s):      # 두 쪽을 받았거나 더 받을 것이 없다
        return s.get('flow') and not s.get('flowFail') and (s.get('flowPages', 0) >= 2 or s.get('flowExhausted'))

    def agrees(s, v):      # 이번에 받은 쪽이 직전 줄과 맞는가. 받은 날짜 안에 빠진 날이 없고, 그 쪽으로 낼 수 있는 값이 모두 같아야 한다
        f = s.get('flow') or {}
        low = s.get('flowCursor') or min(f, default=0)
        seen = [d for d in days[-FLOW_LOOK:] if d >= low]
        if not f or s.get('flowExhausted') and len(seen) < FLOW_NEED:      # 기록이 없거나 짧다는 답을 받았다
            return False
        q = flow_features(days, f, s['shares'], P['osc_pct'])
        return q['n'] == len(seen) >= HIST_DAYS and all(q[k] == v[k] for k in ('f5', 'i5', 'f20', 'i20', 'run', 'runF', 'runI')) and (flip_days([sum(f[d]) for d in seen]) or 0) == v['flip']

    def again(s):      # 직전 결과를 그대로 써도 되는가
        c, r = s['code'], before.get(s['code'])
        if s.get('flowFail'):      # 조회가 실패한 것은 아직 묻지 않은 것과 다르다. 실패한 자리부터 다시 묻고, 끝내 못 받으면 실패로 남긴다
            return False
        if c in stop or c in must or not s['shares'] or s['shares'] <= 0 or not flow_row_ok(r) or len(r) != len(FLOW_COLS):
            return False
        v = dict(zip(FLOW_COLS, r))
        if c in sums and any(type(x) not in (int, float) or not abs(x - v['f' + n] - v['i' + n]) <= 0.006 + 1e-9 for x, n in zip(sums[c], ('5', '20'))):
            return False      # 직전 결과 안에서 시장 표의 합계와 어긋난다
        return (not s.get('flowPages') or agrees(s, v)) and gauge(s)      # 아직 받은 쪽이 없으면 견줄 것이 없다

    def gauge(s):      # 5일합도 그대로 쓸 수 있는가. 종가가 바뀌었으면 두 쪽이 모두 있어야 다시 낸다. 종가가 모자라면 5일합은 어차피 비므로 묻지 않는다
        v = [] if 'flow5' not in old else gauge_closes(s, P['cal'], P['flowDate'])
        return not v or past.get(s['code'], (None, None))[1] == close_mark(v)
    keep = {s['code'] for s in order if not whole(s) and again(s)}
    for s in order:      # flow5_all이 직전 5일합을 이어 써도 되는 기업
        s['flowKept'] = s['code'] in keep
    need = sorted((s for s in order if s['code'] not in stop and s['code'] not in keep and not whole(s)), key=lambda s: -s['cap'])      # 시간이 모자라면 큰 기업부터 채운다
    host, t0, w0, asked0 = urllib.parse.urlsplit(NAVER).netloc, time.monotonic(), time.time(), sum(s.get('flowAsk', 0) for s in order)

    def left():
        """더 쓸 수 있는 시간(초). 0 이하면 새로 묻지 않는다. 벽시계가 뒤로 가도 늘어나지 않게 단조 시계로 재고, 절전처럼 단조 시계만 멈춘 때는 벽시계를 따른다."""
        return 0.0 if ctx.row.get(host, 0) >= FLOW_STOP else budget - max(time.monotonic() - t0, time.time() - w0)

    def fl(s):
        return load_flows(ctx, s, 2, P['todayFlowOk'], P.get('today'), left)
    ctx.pmap(fl, need, 12, 3, 98, 99.5, '모든 기업 수급 조회')
    lack = [s for s in need if s.get('flowFail')]
    if lack and left() > 0:
        ctx.pmap(fl, lack, 3)      # 잠깐 끊긴 것일 수 있어 한 번만 천천히 더 묻는다
    missed = sum(1 for s in need if s.get('flowFail') or not s.get('flowPages'))
    rows, a, b, far = {}, UNI_COLS.index('f5'), UNI_COLS.index('f20'), FLOW_COLS.index('m120')
    for s in order:
        c = s['code']
        if c in keep:
            rows[c] = list(before[c])
        else:
            q = flow_features(days, s.get('flow'), s['shares'], P['osc_pct'], stopped=c in stop, error=s.get('flowFail'))
            rows[c] = q['why'] or [q[k] for k in FLOW_COLS]
        if len(rows[c]) == len(FLOW_COLS):      # 120일선과의 거리는 종가로 재므로 이어 쓰는 줄도 이번 시세로 다시 낸다
            rows[c][far] = line_gap(s, P['cal'], P['flowDate'])
    for r in rows_u:      # 시장 표의 5일·20일 수급도 새로 받은 값으로 채운다
        s, v = by[r[0]], dict(zip(FLOW_COLS, rows[r[0]]))
        for i, n, j in ((a, 5, 0), (b, 20, 1)):
            x = flow_pct(days, s.get('flow'), s['shares'], n)
            if x is None and r[0] in keep:
                x = sums[r[0]][j] if r[0] in sums else rnd(v['f{}'.format(n)] + v['i{}'.format(n)]) + 0.0
            r[i] = x
    return {**head, 'asked': sum(s.get('flowAsk', 0) for s in order) - asked0, 'missed': missed, 'reused': len(keep), 'cols': list(FLOW_COLS), 'rows': rows}


def settle(P, uni, rotation, rows2, exc2, picks, alts):
    """모든 조회가 끝난 뒤, 앞 단계의 결과를 마지막에 확인한 거래정지 목록과 수급에 맞춘다.

    2단계가 끝난 뒤에 멈춘 기업은 제외 목록으로 옮기고 후보에서 뺀다(순번도 다시 매긴다). 로테이션 대표 기업의 수급 칸은 그 사이 더 받은 기록으로 다시 적고, 멈춘 기업은 비운다.
    """
    stop, by = set(P.get('stop') or ()), {s['code']: s for s in uni or ()}
    gone = [r for r in rows2 if r['code'] in stop]
    if gone:
        exc2 += [{'code': r['code'], 'name': r['name'], 'sector': r['sector'], 'reason': '거래정지'} for r in gone]
        rows2[:], picks[:], alts[:] = [r for r in rows2 if r['code'] not in stop], [c for c in picks if c not in stop], [c for c in alts if c not in stop]
        at = {c: i + 1 for i, c in enumerate(picks)}
        for r in rows2:
            if r['code'] in at:
                r['rank3'] = at[r['code']]
    for r in (rotation or {}).get('rows') or []:
        if r['code'] in by:
            r.update(flow_part(P, by[r['code']]))


def flow_gap(flow):
    """수급을 받지 못한 기업이 많으면 화면 위에 띄울 한 줄."""
    return ['{}곳의 외국인·기관 수급을 받지 못해 수급 오실레이터가 비어 있습니다. 다음 갱신 때 다시 받습니다.'.format(flow['missed'])] if flow and flow['missed'] > max(10, flow['asked'] * 0.03) else []


# =====================================================================
# 시장 상황, 업종 지도, 테마
# =====================================================================
PERIODS = (1, 5, 20, 60)
UNI_COLS = ['code', 'name', 'ind', 'mkt', 'cap', 'price', 'r1', 'r5', 'r20', 'r60', 'hi52', 'rs', 'val', 'f5', 'f20']


def meets(fn, fact):
    try:
        return bool(fn(fact))
    except TypeError:      # 그날 값이 없는 조건은 해당하지 않는 것으로 본다
        return False


def day_facts(P, flows, fx, us):
    """최근 COND_DAYS 거래일의 시장 조건 값과, 다음 거래일에 해당하는 미국 반도체지수 등락률."""
    cal, k, q = P['cal'], P['bench']['KOSPI']['closes'], P['bench']['KOSDAQ']['closes']
    mv = us_moves(us.get('sox') or {}, cal)
    out = []
    for i in range(len(cal) - COND_DAYS, len(cal)):
        d, p, fo = cal[i], cal[i - 1], flows['KOSPI'].get(cal[i])
        out.append({'k': (k[i] / k[i - 1] - 1) * 100, 'q': (q[i] / q[i - 1] - 1) * 100 if q[i] and q[i - 1] else None, 'f': fo[0] if fo else None,
                    'x': (fx[d] / fx[p] - 1) * 100 if d in fx and p in fx else None, 's': mv[i - 1]})
    return out, mv[-1]


def daily_mean(members):
    """구성종목 일간수익률의 단순 평균. 절반 넘게(최소 GROUP_MIN) 값이 있는 날만 쓴다."""
    out, need = [], max(GROUP_MIN, len(members) / 2.0)
    for v in zip(*[m['ud'] for m in members]):
        v = [x for x in v if x is not None]
        out.append(mean(v) if len(v) >= need else None)
    return out


def up_share(members, n):
    v = [m['ur'][n] for m in members if m['ur'][n] is not None]
    return int(round(sum(1 for x in v if x > 0) / len(v) * 100)) if v else None


def above_ma20(uni, days):
    """최근 days일 동안 매일 '20일 평균선 위에 있는 종목 비율(%)'."""
    hit, tot = [0] * days, [0] * days
    for s in uni:
        c, last = [], None
        for x in s['uc'][-(days + 19):]:
            last = x or last
            c.append(last)
        if c[0] is None:
            continue
        t = sum(c[:19])
        for i in range(days):
            t += c[i + 19]
            tot[i] += 1
            hit[i] += c[i + 19] > t / 20
            t -= c[i]
    return [rnd(h / float(n) * 100, 1) if n else None for h, n in zip(hit, tot)]


def realized_vol(c):
    """20일 실현 변동성(연율 %)과 최근 1년 안에서의 백분위."""
    r = [b / a - 1 for a, b in zip(c, c[1:])]
    v = []
    for i in range(20, len(r) + 1):
        w = r[i - 20:i]
        m = mean(w)
        v.append(math.sqrt(mean([(x - m) ** 2 for x in w]) * 252) * 100)
    return v[-1], pct_rank(v[-250:], v[-1])


def prepare_universe(uni):
    """종목마다 기간 수익률('ur'), 일간수익률('ud'), 52주 고점 대비('uh'), 상대강도 점수('us')를 붙인다."""
    for s in uni:
        c = s['close'] if s.get('close') and s['close'][-1] else s['uc']
        s['uc'] = c
        s['ur'] = {n: ret_n(c, n, 5 if s.get('thin') else None) for n in PERIODS}
        w = c[-COND_DAYS - 1:]
        s['ud'] = [b / a - 1 if a and b and abs(b / a - 1) <= DAILY_LIMIT else None for a, b in zip(w, w[1:])]
        y = [x for x in c[-250:] if x]
        s['uh'] = (c[-1] / max(y) - 1) * 100 if c[-1] and len(y) >= 60 else None
        s['ul'] = bool(c[-1] and len(y) >= 120 and c[-1] <= min(y))
    for s, x in zip(uni, rs_scores([(s['ur'][20], s['ur'][60]) for s in uni])):
        s['us'] = x


def theme_industries(members, hits, pos, bench, top=3):
    """테마 안에서 종목이 많은 업종 top개의 상황별 하루 평균. [[업종 순번, 종목 수, [상황별 등락률 %], [상황별 코스피 대비 %p]], …]"""
    by, out = {}, []
    for s in members:
        by.setdefault(pos[s['indId']], []).append(s)
    for k, v in sorted(by.items(), key=lambda kv: (-len(kv[1]), kv[0]))[:top]:
        day = []      # 테마 평균과 같은 방식: 날마다 업종 평균을 낸 뒤 그 상황이었던 날끼리 평균한다
        for u in zip(*[s['ud'] for s in v]):
            u = [x for x in u if x is not None]
            day.append(mean(u) if len(u) >= len(v) / 2.0 else None)
        c = [cond_stats(day, bench, h) for h in hits]
        out.append([k, len(v), [x and x[0] for x in c], [x and x[1] for x in c]])
    return out


def market_view(ctx, P, secs, rows1, uni, themes, warns, live, flows, fx, us):
    cal, bench = P['cal'], P['bench']
    days = cal[-COND_DAYS:]
    for name, ok in (('시장 전체 수급', flows['KOSPI']), ('원/달러 환율', fx), ('미국 반도체지수', us.get('sox'))):
        if not ok:
            ctx.warn(name + ' 조회 실패: 해당 상황별 비교가 비어 있습니다')
    prepare_universe(uni)
    kc = bench['KOSPI']['closes']
    kret = [b / a - 1 for a, b in zip(kc[-COND_DAYS - 1:], kc[-COND_DAYS:])]
    facts, nxt = day_facts(P, flows, fx, us)
    hits = [[i for i, f in enumerate(facts) if meets(fn, f)] for _, _, _, fn in CONDITIONS]
    conds = [{'key': key, 'label': label, 'rule': rule, 'days': len(h), 'kospi': rnd(mean([kret[i] for i in h]) * 100) if h else None,
              'today': COND_DAYS - 1 in h, 'next': key in ('su', 'sd') and meets(fn, {'s': nxt})}
             for (key, label, rule, fn), h in zip(CONDITIONS, hits)]

    def stats(rets):
        return [cond_stats(rets, kret, h) for h in hits]
    # 업종: 1단계와 같은 지수를 쓰고, 비교에서 빠진 작은 업종은 같은 방식으로 따로 계산한다
    rank1 = {r['id']: r for r in rows1}
    mem = {}
    for s in uni:
        mem.setdefault(s['indId'], []).append(s)
    inds = []
    for x in secs:
        m = sorted(mem.get(x['id'], []), key=lambda s: -s['cap'])
        if not m:
            continue
        r = P['secRet'].get(x['id']) or [0.0 if v is None else v for v in sector_returns([(s['shares'], s['uc']) for s in m[:INDEX_MEMBERS]], len(cal))]
        k = rank1.get(x['id'])
        inds.append({'id': x['id'], 'name': x['name'], 'group': GROUP_OF.get(x['name'], '기타 업종'), 'n': len(m), 'rank': k['rank'] if k else None, 'leader': bool(k and k['leader']),
                     'r': [rnd(compound(r[-n:]) * 100) for n in PERIODS], 'up': [up_share(m, n) for n in PERIODS], 'c': stats(r[-COND_DAYS:])})
    inds.sort(key=lambda x: (x['rank'] is None, x['rank'] or 0, -x['n']))
    pos = {x['id']: i for i, x in enumerate(inds)}
    uni = sorted(uni, key=lambda s: -s['cap'])
    at = {s['code']: i for i, s in enumerate(uni)}
    ths = []
    for t in themes:
        m = [uni[i] for i in sorted(at[c] for c in t['codes'] if c in at)]
        if len(m) < GROUP_MIN:
            continue
        r = []
        for n in PERIODS:
            v = [s['ur'][n] for s in m if s['ur'][n] is not None]
            r.append(rnd(mean(v)) if len(v) >= max(GROUP_MIN, len(m) / 2.0) else None)
        ths.append({'id': t['id'], 'name': t['name'], 'm': [at[s['code']] for s in m], 'r': r, 'up': [up_share(m, n) for n in PERIODS], 'c': stats(daily_mean(m)), 'ic': theme_industries(m, hits, pos, kret)})
    ths.sort(key=lambda t: (t['r'][0] is None, -(t['r'][0] or 0)))
    fd = P['flowDays']
    rows = [[s['code'], s['name'], pos[s['indId']], 0 if s['market'] == 'KOSPI' else 1, rnd(s['cap'], 0), rnd(next((x for x in reversed(s['uc']) if x), None), 0)]
            + [rnd(s['ur'][n], 1) for n in PERIODS] + [rnd(s['uh'], 1), s['us'], rnd(s['val'], 0), flow_pct(fd, s.get('flow'), s['shares'], 5), flow_pct(fd, s.get('flow'), s['shares'], 20)] for s in uni]
    # 시장 폭과 장세
    br = {}
    for mk in ('KOSPI', 'KOSDAQ'):
        v = [s['ur'][1] for s in uni if s['market'] == mk and s['ur'][1] is not None]
        br[mk] = [sum(1 for x in v if x > 0), sum(1 for x in v if x == 0), sum(1 for x in v if x < 0)]
    ew = {n: mean([s['ur'][n] for s in uni if s['ur'][n] is not None]) for n in (1, 20)}
    line = above_ma20(uni, 60)
    k1, k20 = bench['KOSPI']['ret'][1] * 100, bench['KOSPI']['ret'][20] * 100
    vol, volp = realized_vol(kc)
    gap = k20 - ew[20]
    lastq = bench['KOSDAQ']['closes'][-1]
    fdays = [d for d in days if d in flows['KOSPI'] and d in flows['KOSDAQ']][-20:]
    usrow = []
    for key, name in (('sox', '필라델피아 반도체'), ('nasdaq', '나스닥'), ('sp500', 'S&P 500')):
        d = us.get(key) or {}
        ds = sorted(d)[-2:]
        if len(ds) == 2:
            end = datetime(ds[1] // 10000, ds[1] // 100 % 100, ds[1] % 100) + timedelta(hours=30)      # 미국 정규장 마감은 한국 시간 다음 날 06시(서머타임 05시)
            usrow.append({'name': name, 'date': dash(ds[1]), 'value': rnd(d[ds[1]]), 'chg': rnd((d[ds[1]] / d[ds[0]] - 1) * 100), 'live': now_kst() < end})
    fk = sorted(fx)[-2:]
    return {
        'headline': market_headline(k1, br['KOSPI'][0] + br['KOSDAQ'][0], br['KOSPI'][2] + br['KOSDAQ'][2], live),
        'regime': {'kospi': trend_state(kc), 'kosdaq': trend_state(bench['KOSDAQ']['closes']) if lastq else None,
                   'style': '대형주 장세' if gap >= 3 else '중소형주 장세' if gap <= -3 else '고른 장세', 'kospi20': rnd(k20, 1), 'average20': rnd(ew[20], 1),
                   'vol': rnd(vol, 0), 'volPct': rnd(volp, 0), 'volText': '변동성 높음' if volp >= 70 else '변동성 낮음' if volp <= 30 else '변동성 보통'},
        'breadth': {'KOSPI': br['KOSPI'], 'KOSDAQ': br['KOSDAQ'], 'count': len(uni), 'minCapEok': UNI_MIN_CAP, 'average1': rnd(ew[1]), 'above20': line[-1], 'above20Line': line,
                    'newHigh': sum(1 for s in uni if s['uh'] is not None and s['uh'] >= 0), 'newLow': sum(1 for s in uni if s['ul'])},
        'dates': [dash(d) for d in cal[-60:]], 'index': {k: [rnd(x) for x in b['closes'][-60:]] for k, b in bench.items()},
        'flows': {'dates': [dash(d) for d in fdays], 'KOSPI': [[rnd(x, 0) for x in flows['KOSPI'][d]] for d in fdays], 'KOSDAQ': [[rnd(x, 0) for x in flows['KOSDAQ'][d]] for d in fdays]},
        'fx': {'date': dash(fk[-1]), 'value': fx[fk[-1]], 'chg': rnd((fx[fk[-1]] / fx[fk[0]] - 1) * 100)} if len(fk) == 2 else None, 'us': usrow, 'usNext': rnd(nxt),
        'condDays': COND_DAYS, 'conditions': conds, 'periods': list(PERIODS), 'industries': inds, 'themes': ths,
        'universe': {'cols': UNI_COLS, 'rows': rows}, 'warn': {s['code']: [w['label'] for w in warns[s['code']]] for s in uni if s['code'] in warns}}


# =====================================================================
# 3단계
# =====================================================================
def score_stage3(r, vacancy, krx_ok=True):
    """점수(100점)와 통과 여부. 없는 데이터는 0점이며 추정하지 않는다."""
    c, e, fi = r['consensus'], r['export'], r['financials']
    pts = {'consensus': 0.0, 'export': 0.0, 'turn': 0.0, 'fin': 0.0}
    if c.get('covered'):
        p = next((x for x in c['fy'] if x['year'] == c['primaryYear']), None)
        if p:
            for v, full, w in ((p['opRev3m'], 10, 14), (p['opRev1m'], 5, 9), (p['opYoY'], 30, 6)):
                pts['consensus'] += w * clip((v or 0) / full, 0, 1)
            if p['opRev3m'] is None and p['opRev3mNote'] in ('흑자전환', '적자 축소'):
                pts['consensus'] += 7
        pts['consensus'] += 6 * clip((c['target']['chg3m'] or 0) / 10, 0, 1)
    if e['primary']:
        pts['export'] = 25 * clip(e['primary']['yoyPct'] / 30, 0, 1)
    if r['status'] == 'turn':
        pts['turn'] = 14 + (6 if len(r['turnReasons']) > 1 else 0)
    elif r['status'] == 'deep':
        pts['turn'] = 6
    fin_sector = r['sector'] in FINANCIAL_SECTORS
    pts['fin'] = (8 if (fi['op'] or 0) > 0 else 0) + (6 if (fi['ni'] or 0) > 0 else 0) + (6 if fin_sector or (fi['debtRatio'] is not None and fi['debtRatio'] < 200) else 0)
    block = [f for f in r['flags'] if f['level'] == 'block']
    ck = {'consensus': c.get('status') == 'up' if c.get('covered') else None,
          'export': e['primary']['yoyPct'] > 0 if e['primary'] else None,
          'turn': r['status'] == 'turn', 'fin': fi['ok'], 'noWarning': False if block else True if krx_ok else None}
    r['points'] = {k: rnd(v, 1) for k, v in pts.items()}
    r['checks3'] = ck
    if not vacancy:
        r['points']['turn'] = None
        r['score3'] = rnd(pts['consensus'] + pts['export'] + pts['fin'], 1)
        return
    r['score3'] = rnd(sum(pts.values()), 1)
    hits = sum(1 for k in ('consensus', 'export', 'turn') if ck[k])
    exp_na = e.get('kind') in ('domestic', 'service')
    if block:
        g = 'X'
    elif exp_na:
        g = 'A' if ck['fin'] and hits == 2 else 'C'
    elif ck['fin'] and hits == 3:
        g = 'A'
    elif ck['fin'] and hits == 2:
        g = 'B'
    else:
        g = 'C'
    r['grade'] = g
    if exp_na and g == 'A':
        r['gradeText'] = '적용 조건 모두 충족 (2/2 · 수출 해당 없음)' + ('' if krx_ok else ' (KRX 경고 미확인)')
    else:
        r['gradeText'] = {'A': '세 조건 모두 충족', 'B': '세 조건 중 2개 충족', 'C': '1개 이하 충족 또는 재무 미달', 'X': '제외: KRX 경고·관리종목'}[g] + ('' if krx_ok or block else ' (KRX 경고 미확인)')


def signed(x, d=1, unit='%'):
    return '-' if x is None else '{:+,.{}f}{}'.format(x, d, unit)


def rev_text(pct, note):
    return signed(pct) if pct is not None else (note or '-')


def summary3(r, L, krx_ok):
    out = [{'step': '1단계', 'ok': True, 'text': '{} 업종 {}위(종합 {:+.2f}): RS20 {} · RS60 {} · 소르티노 {} · 20일 수급 {}억'.format(
        L['name'], L['rank'], L['score'], signed(L['rs20']), signed(L['rs60']), '-' if L['sortino'] is None else '{:.2f}'.format(L['sortino']), signed(L['flow20'], 0, ''))}]
    st = {'turn': '빈집 변곡: ' + ', '.join(r['turnReasons']), 'deep': '깊은 빈집(반전 전)'}.get(r['status'], '빈집 아님(' + ', '.join(r['failReasons']) + ')')
    out.append({'step': '2단계', 'ok': r['status'] == 'turn', 'text': '{} · 60일 백분위 {:.0f}% · Z {:+.2f}'.format(st, r['oscPct'], r['oscZ'])})
    c = r['consensus']
    if c.get('covered') and c.get('primaryYear'):
        p = next(x for x in c['fy'] if x['year'] == c['primaryYear'])
        t = {'up': '상향', 'down': '하향', 'mixed': '엇갈림', 'flat': '변화 없음', 'none': '추이 없음'}[c['status']]
        s = '{}년 영업이익 컨센서스 {}: 1개월 {} · 3개월 {}, 목표가 괴리 {}'.format(p['year'], t, rev_text(p['opRev1m'], p['opRev1mNote']), rev_text(p['opRev3m'], p['opRev3mNote']), signed(c['target']['upside'], 0))
    elif c.get('covered'):
        s = '추정치는 있으나 과거 추이가 없어 상향 여부 확인 불가'
    else:
        s = '컨센서스 확인 불가: ' + (c.get('reason') or '사유 미상')
    out.append({'step': '3단계 컨센서스', 'ok': r['checks3']['consensus'], 'text': s})
    e = r['export']
    if e['primary']:
        x = e['primary']
        s = '{} 수출 {} (전년 동기 대비, {} {}{})'.format(x['name'], signed(x['yoyPct']), x['period'], x['freq'], '' if x['yoyDailyPct'] is None else ', 일평균 ' + signed(x['yoyDailyPct']))
    else:
        s = e['note']
    out.append({'step': '3단계 수출', 'ok': r['checks3']['export'], 'text': s})
    warn = [f['label'] for f in r['flags']]
    out.append({'step': '재무·경고', 'ok': r['checks3']['fin'] if r['checks3']['noWarning'] else r['checks3']['noWarning'], 'text': r['financials']['text'] + (' · ' + ', '.join(warn) if warn else ' · KRX 경고 없음' if krx_ok else ' · KRX 경고 확인 실패')})
    return out


def export_due(x):
    """이 통계의 다음 구간이 이미 나와 있어야 하는 날(YYYYMMDD). 10일 단위는 구간이 끝난 다음 날, 품목별 월간은 다음 달 15일쯤 나온다. 연휴가 낄 수 있어 엿새를 더 둔다."""
    ym, day = int(x['asOf'][:4] + x['asOf'][5:7]), int(x['asOf'][8:10] or 0)
    ym, d = (month_add(ym, 2), 15) if not day else (ym, 21) if day <= 10 else (month_add(ym, 1), 1 if day <= 20 else 11)
    return ymd(datetime(ym // 100, ym % 100, d) + timedelta(days=6))


def reuse_exports(ctx, items, old):
    """새로 받지 못했거나 직전 결과보다 오래된 품목을 직전 결과의 공식 통계로 채운다. 기준기간이 함께 표시되므로 새 값으로 오해되지 않는다.

    다음 통계가 나와 있어야 할 때가 지났으면 late를 붙인다. 값은 보여 주되 '수출 증가' 판정에는 쓰지 않는다(map_export).
    """
    lack = [x for x in (old or {}).get('exports') or [] if x.get('key') and (x['key'] not in items or x['asOf'] > items[x['key']]['asOf'] or items[x['key']]['yoyPct'] is None and x['yoyPct'] is not None)]
    if lack:
        ctx.warn('관세청에서 새로 받지 못한 수출 품목 {}개는 이전에 받은 통계({})를 그대로 썼습니다'.format(len(lack), ', '.join(sorted({x['period'] for x in lack}))))
        items.update({x['key']: x for x in lack})
    for k, x in items.items():
        items[k] = dict(x, late=ymd(now_kst()) >= export_due(x))
    late = sum(x['late'] for x in items.values())
    if late:
        ctx.warn('수출 품목 {}개는 새 통계가 나왔을 때가 지나 수출 증가 판정에서 뺐습니다'.format(late))
    return items


def stage3(ctx, P, rows, leaders, items, sdt):
    by = {L['id']: L for L in leaders}
    if not sdt:
        sdt = str(P['cal'][-2])
        ctx.warn('WiseReport 기준일을 읽지 못해 직전 거래일({})로 조회했습니다'.format(dash(int(sdt))))
    P['consensusAsOf'] = dash(int(sdt))
    year = P['cal'][-1] // 10000

    def cons(r):
        return load_consensus(ctx, r['_st'], sdt, year)

    def fin(r):
        return load_financials(ctx, r['_st'], r['sector'])
    for r, c in zip(rows, ctx.pmap(cons, rows, 8, 3, 68, 90, '컨센서스 조회')):
        r['consensus'] = c or {'covered': False, 'reason': '조회 실패', 'source': WISE_SRC, 'asOf': P['consensusAsOf']}

    def disc(r):
        return load_disclosures(ctx, r['_st'])
    # 공시를 등급보다 먼저 읽는다: KIND가 막힌 날에는 다음 거래일부터 지정될 투자경고·위험을 공시에서만 알 수 있다
    for r, d in zip(rows, ctx.pmap(disc, rows, 8, 3, 90, 92, '공시 조회')):
        r['disclosures'] = (d or {}).get('items') or []
        r['disclosureOk'] = bool(d and d['ok'])
        r['flags'] = r['flags'] + [f for f in (d or {}).get('flags') or [] if f['label'] not in {x['label'] for x in r['flags']}]
    for r, f in zip(rows, ctx.pmap(fin, rows, 8, 3, 92, 95, '재무 조회')):
        r['financials'] = f or {'year': None, 'op': None, 'ni': None, 'debtRatio': None, 'reserveRatio': None, 'ok': None, 'text': '재무 미확인', 'source': '네이버 증권 연간 재무'}
        r['export'] = map_export(r['_st'], r['sector'], items)
        score_stage3(r, r['status'] in ('turn', 'deep'), ctx.krx_ok and (r['disclosureOk'] or not ctx.krx_now_only))
        r['state3'] = stage3_states(r)
    picks = sorted((r for r in rows if r['status'] in ('turn', 'deep')), key=lambda r: ('ABCX'.index(r['grade']), -r['score3'], r['code']))
    alt = [r for r in rows if r['status'] not in ('turn', 'deep') and r['checks3']['consensus'] and r['checks3']['fin'] and r['checks3']['noWarning'] is not False
           and (r['checks3']['export'] or r['export']['kind'] in ('domestic', 'service'))]
    alt = sorted(alt, key=lambda r: (-r['score3'], r['code']))[:15]
    stage3_peers(picks)
    stage3_peers(alt)
    show = picks + alt

    def rep(r):
        return load_reports(ctx, r['_st'])
    for r, x in zip(show, ctx.pmap(rep, show, 8, 3, 95, 98, '증권사 리포트 조회')):
        r['reports'] = x or []
    for i, r in enumerate(picks):
        r['rank3'] = i + 1
    for r in show:
        r['summary'] = summary3(r, by[r['sectorId']], r['checks3']['noWarning'] is not None)
    return [r['code'] for r in picks], [r['code'] for r in alt]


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


# =====================================================================
# 전체 실행
# =====================================================================
def params(over):
    p = dict(DEFAULTS)
    for k, v in (over or {}).items():
        if k not in DEFAULTS or v is None:
            continue
        try:
            x = float(v)
        except (TypeError, ValueError):
            raise ValueError('{} 값이 숫자가 아닙니다'.format(k))
        lo, hi = LIMITS[k]
        if isinstance(v, bool) or not math.isfinite(x) or not lo <= x <= hi:
            raise ValueError('{} 값은 {:g}~{:g} 사이여야 합니다'.format(k, lo, hi))
        p[k] = int(x) if k in INT_PARAMS else x
    if p['w_rs'] + p['w_sortino'] + p['w_flow'] <= 0:
        raise ValueError('가중치 합이 0입니다')
    return p


def expected_days(n):
    """지금쯤 있어야 할 (마지막 종가 날짜, 마지막 확정 수급 날짜)."""
    d, open_day = n, n.weekday() < 5 and ymd(n) not in KRX_HOLIDAYS
    while True:
        d -= timedelta(days=1)
        if d.weekday() < 5 and ymd(d) not in KRX_HOLIDAYS:
            break
    hm = n.hour * 100 + n.minute
    return ymd(n) if open_day and hm >= 1600 else ymd(d), ymd(n) if open_day and hm >= FLOW_FINAL_HM else ymd(d)


def find_gaps(n, trade, flow, rows, themes, old, new):
    """결과를 읽을 때 꼭 알아야 할 자료 부족. 모든 화면 위에 띠로 보여 준다."""
    out, (want, wflow) = [], expected_days(n)

    def day(d):
        return '{}/{}'.format(d // 100 % 100, d % 100)
    if trade < want:
        out.append('{} 종가를 받지 못해 {} 자료로 계산했습니다. 임시 휴장일이었다면 정상입니다.'.format(day(want), day(trade)))
    if flow < min(wflow, max(trade, want)):
        out.append('외국인·기관 수급이 {}까지만 들어왔습니다. {} 수급이 빠져 업종 순위와 빈집 판정이 달라질 수 있습니다.'.format(day(flow), day(wflow)))
    if old > max(20, new):
        out.append('실시간 시세가 오늘 값이 아니어서 조금 앞서 받은 현재가로 계산했습니다.')
    a = sum(r['consensus'].get('reason') == '조회 실패' for r in rows)
    b = sum(r['financials'].get('op') is None and r['financials'].get('ni') is None for r in rows)
    if a > len(rows) * 0.3:
        out.append('{}종목 중 {}종목의 컨센서스를 받지 못했습니다. 컨센서스 상향 종목이 빠져 있을 수 있습니다.'.format(len(rows), a))
    if b > len(rows) * 0.3:
        out.append('{}종목 중 {}종목의 재무를 받지 못했습니다. 흑자와 부채비율을 확인하지 못한 종목이 많습니다.'.format(len(rows), b))
    if themes < MIN_THEMES:
        out.append('테마를 {}개만 받았습니다. 테마 순위가 평소와 다릅니다.'.format(themes) if themes else '테마 자료를 받지 못했습니다.')
    return out


def opened_today(ctx):
    """오늘 정규장이 이미 열렸는가. 새해 첫 거래일처럼 10시에 여는 날, 개장 전 값을 장중 시세로 읽지 않으려는 확인이다. """
    j = ctx.fetch_json('https://polling.finance.naver.com/api/realtime/domestic/index/KOSPI', label='장 상태')
    d = ((j if isinstance(j, dict) else {}).get('datas') or [{}])[0]
    at, st, n = str(d.get('localTradedAt') or '')[:10], str(d.get('marketStatus') or ''), now_kst()
    if not at and not st:
        return n.hour >= 10      # 알 수 없을 때: 늦어도 10시에는 연다. 그 전이면 전 거래일 자료로 두는 편이 안전하다
    return st == 'OPEN' or not st.startswith('PRE') and at >= n.strftime('%Y-%m-%d') and not (st == 'CLOSE' and n.hour * 100 + n.minute < 1530)


def setup_market(ctx, P):
    k, q = load_index(ctx, 'KOSPI'), load_index(ctx, 'KOSDAQ')
    n = now_kst()
    hm = n.hour * 100 + n.minute
    if ymd(n) in k and (hm < 900 or hm < 1540 and not opened_today(ctx)):      # 아직 열리지 않은 오늘 칸은 버린다
        k.pop(ymd(n)), q.pop(ymd(n), None)
    if len(k) < 130:
        raise ScanError('KOSPI 지수 이력을 받지 못했습니다(받은 일수 {})'.format(len(k)))
    cal = sorted(k)
    P['cal'], P['today'] = cal, ymd(n)      # 자정을 넘겨 계산해도 시작한 날을 기준으로 삼는다
    live = cal[-1] == ymd(n) and 900 <= hm < 1540   # 15:40부터 네이버 실시간 값이 NXT 가격으로 바뀐다
    P['live'] = live
    P['todayFlowOk'] = hm >= FLOW_FINAL_HM      # 당일 수급은 저녁에 확정된 뒤에만 쓴다
    P['mansfieldN'] = min(200, len(cal))
    P['xchk'] = {'checked': 0, 'mismatch': []}
    P['bench'] = {}
    for name, d in (('KOSPI', k), ('KOSDAQ', q)):
        c, last = [], None
        for day in cal:
            last = d.get(day, last)
            c.append(last)
        ret = {m: c[-1] / c[-1 - m] - 1 for m in (1, 5, 20, 60) if c[-1] and c[-1 - m]}
        P['bench'][name] = {'closes': c, 'ret': ret}
    if not q:
        ctx.warn('KOSDAQ 지수를 받지 못해 KOSDAQ 대비 상대강도를 비웠습니다')
    return live


def scan(over, out_dir, on_progress=None):
    ctx = Ctx(on_progress)
    P = params(over)
    ctx.progress(1, 1, '지수·업종 목록 조회')
    live = setup_market(ctx, P)
    fdays = [d for d in P['cal'][-COND_DAYS:] if d < ymd(now_kst()) or P['todayFlowOk']]
    with ThreadPoolExecutor(max_workers=8) as bg:      # 서로 기다릴 필요가 없는 조회는 처음부터 뒤에서 함께 돌린다
        early = {k: bg.submit(*a) for k, a in (
            ('warns', (load_krx_warnings, ctx)), ('themes', (load_themes, ctx)), ('flows', (load_market_flows, ctx, fdays)), ('fx', (load_fx, ctx)), ('us', (load_us, ctx)),
            ('hs', (load_hs, ctx)), ('ten', (load_ten_day, ctx, data_go_key(out_dir))), ('wise', (wise_base_date, ctx)))}
        return run_stages(ctx, P, live, out_dir, early)


def export_and_pick(ctx, P, secs, rows1, rows2, leaders, out_dir, early):
    ctx.progress(3, 64, '수출 통계 정리')
    items = {}
    for k, name in (('hs', '월간'), ('ten', '10일 단위')):
        try:
            items.update(early[k].result())
        except Exception as ex:
            traceback.print_exc()
            ctx.warn('관세청 {} 수출 통계 해석 실패({})'.format(name, type(ex).__name__))
    reuse_exports(ctx, items, read_json(os.path.join(out_dir, 'dashboard_data.json')))
    fill_daily_yoy(items)
    names = {s['code']: s['name'] for x in secs for s in x['stocks']}
    for code, (nm, _) in STOCK_EXPORT.items():
        if code in names and names[code] != nm:
            ctx.warn('종목별 수출 매핑의 이름이 다릅니다({} {} → {}): 업종 매핑을 썼습니다'.format(code, nm, names[code]))
    picks, alts = stage3(ctx, P, rows2, leaders, items, early['wise'].result())
    for L in rows1:
        e = map_export({'code': '', 'name': ''}, L['name'], items)
        L['export'] = {'kind': e['kind'], 'note': e['note'], 'items': [{k: x[k] for k in ('name', 'yoyPct', 'period', 'freq')} for x in ([e['primary']] if e['primary'] else []) + e['others']]}
    for r in rows2:
        r.pop('_st', None)
    return items, picks, alts


def run_stages(ctx, P, live, out_dir, early):
    secs = load_industries(ctx)

    def extra(name, fn, *a, screen='시장·테마'):      # 시장·테마·로테이션 화면용 부가 계산. 실패해도 3단계 선별은 끝까지 간다
        try:
            return fn(*a)
        except Exception as ex:
            traceback.print_exc()
            ctx.warn('{} 실패({}): {} 화면을 표시하지 못합니다'.format(name, type(ex).__name__, screen))
            return None
    uni = extra('전 종목 시세 조회', load_universe, ctx, secs, P['cal'], live)
    ctx.progress(1, 19, 'KRX 경고·관리종목 확인')
    warns = match_warnings(early['warns'].result(), secs)
    rows1, exc1, by = stage1(ctx, P, secs, warns, live)
    leaders = [r for r in rows1 if r['leader']]
    if not leaders:
        raise ScanError('주도업종을 정하지 못했습니다')
    ctx.progress(2, 47, '주도업종 {}개 확정, 구성종목 수급 분석'.format(len(leaders)))
    rows2, exc2 = stage2(ctx, P, leaders, by, warns, live)
    old = read_json(os.path.join(out_dir, 'dashboard_data.json')) or {}
    rotation = extra('로테이션 계산', rotation_view, ctx, P, rows1, by, warns, live, old.get('rotation'), screen='로테이션')

    def market_part():
        full = P['full'] = repair_universe(ctx, uni, P['cal'], live)
        extra('통합 투자 시세 조회', board_load, ctx, P, full, live, screen='통합 투자')
        if 'bars' in P:
            P['board'] = extra('통합 투자 계산', board_view, ctx, P, secs, full, warns, live, screen='통합 투자')
        return market_view(ctx, P, secs, rows1, full, early['themes'].result(), warns, live, early['flows'].result(), early['fx'].result(), early['us'].result())
    with ThreadPoolExecutor(max_workers=1) as side:      # 시장·테마 계산은 3단계 조회와 서로 기다릴 일이 없다
        job = side.submit(extra, '시장 상황 계산', market_part) if uni else None
        items, picks, alts = export_and_pick(ctx, P, secs, rows1, rows2, leaders, out_dir, early)
        if job and not job.done():
            ctx.progress(3, 98, '시장 상황·테마 집계')
        market = job.result() if job else None
    stats, failed = {k: dict(v) for k, v in ctx.stats.items()}, list(ctx.failed)      # 뒤따르는 수급 조회가 막혀도 시세와 선별 결과는 그대로 올라가게, 성적은 여기까지만 센다
    reps = {r['code'] for r in (rotation or {}).get('rows') or []}
    flow = extra('모든 기업 수급 계산', lambda: flow_all(ctx, P, P['full'], market, old, must=reps), screen='수급 오실레이터') if market else None
    extra('마지막 정지·수급 맞춤', settle, P, P.get('full'), rotation, rows2, exc2, picks, alts, screen='늦게 멈춘 기업을 뺀')
    extra('3단계 비교 순위 정리', rank_peers, rows2, picks, alts, screen='3단계 비교 순위')
    flow5 = extra('5일합 수급 계산', flow5_all, P, P['full'], market, old, flow, screen='5일합 수급') if market else None
    if market:
        extra('업종 확산도 계산', attach_breadth, market, P['full'], P['cal'], P['flowDate'], flow, screen='업종 확산도')
        extra('테마 묶음 정리', attach_themes, market, rotation, screen='테마 묶음')
    x = P['xchk']
    if x['mismatch']:
        ctx.warn('정규장 종가 대조: {}종목 중 {}종목에서 야후와 네이버 전일 기준가가 0.5% 넘게 다릅니다({})'.format(
            x['checked'], len(x['mismatch']), ', '.join(m['name'] for m in x['mismatch'][:5])))
    used = {m['code'] for r in rows1 for m in r['members']} | {r['code'] for r in rows2}
    nv = sum(1 for s in by.values() for m in s['stocks'] if m.get('priceSrc') == 'naver' and m['code'] in used)
    if nv:
        ctx.warn('{}종목은 야후 일봉이 비거나 틀려 네이버 일봉으로 보완했습니다(2026-09-14 이후 종가에 NXT 가격이 섞일 수 있음)'.format(nv))
    req, bad = sum(s['requests'] for s in stats.values()), sum(s['failures'] for s in stats.values())
    if bad:
        ctx.warn('조회 {}건 중 {}건 실패. 해당 항목은 "-"로 표시됩니다'.format(req, bad))
    cov = sum(1 for r in rows2 if r['consensus'].get('covered'))
    n = now_kst()
    cal = P['cal']
    gaps = find_gaps(n, cal[-1], P['flowDate'], rows2, len((market or {}).get('themes') or []), P.get('oldQuotes', 0), P.get('newQuotes', 0))
    if nv > len(used) * 0.3:
        gaps.append('야후 시세를 받지 못해 {}종목 중 {}종목은 네이버 종가로 계산했습니다. 네이버 종가에는 시간외 거래(NXT) 가격이 섞일 수 있습니다.'.format(len(used), nv))
    gaps += P.get('boardGaps', []) + flow_gap(flow)
    data = {
        'schemaVersion': SCHEMA_VERSION, 'krxOk': ctx.krx_ok, 'generatedAtKst': n.strftime('%Y-%m-%d %H:%M:%S'), 'elapsedSec': rnd(time.time() - ctx.t0, 1),
        'tradeDay': dash(cal[-1]), 'nextTradeDay': dash(next_trade_day(cal[-1])), 'live': live, 'session': '장중(현재가 기준)' if live else '정규장 종가 기준', 'flowDate': dash(P['flowDate']), 'consensusAsOf': P['consensusAsOf'],
        'exportAsOf': {'tenDay': (items.get('total') or {}).get('period'), 'monthly': next((v['period'] for v in items.values() if v['freq'] == '월간 통계'), None),
                       'officialApi': (items.get('total') or {}).get('source') == SRC_API},
        'params': {'lookback': P['lookback'], 'rf': P['rf'], 'topSectors': P['top_sectors'], 'oscPct': P['osc_pct'], 'deepPct': max(0.0, P['osc_pct'] - 5), 'minCapEok': P['min_cap'],
                   'minValueEok': P['min_value'], 'weights': P['weights'], 'oscParams': list(OSC_PARAMS), 'oscWindow': OSC_WINDOW, 'mansfieldDays': P['mansfieldN'],
                   'weightCapPct': WEIGHT_CAP * 100, 'indexMembers': INDEX_MEMBERS},
        'benchmark': {k: {'close': rnd(b['closes'][-1]), 'ret1': rnd(b['ret'].get(1, float('nan')) * 100), 'ret5': rnd(b['ret'].get(5, float('nan')) * 100), 'ret20': rnd(b['ret'].get(20, float('nan')) * 100), 'ret60': rnd(b['ret'].get(60, float('nan')) * 100)} for k, b in P['bench'].items()},
        'counts': {'industries': len(secs), 'sectorsCompared': len(rows1), 'sectorsExcluded': len(exc1), 'leaders': len(leaders), 'stage2Analyzed': len(rows2), 'stage2Excluded': len(exc2),
                   'turn': sum(1 for r in rows2 if r['status'] == 'turn'), 'deep': sum(1 for r in rows2 if r['status'] == 'deep'),
                   'gradeA': sum(1 for r in rows2 if r.get('grade') == 'A'), 'gradeB': sum(1 for r in rows2 if r.get('grade') == 'B'), 'consensusCovered': cov},
        'rsDates': [dash(d) for d in cal[-61:]], 'oscDates': [dash(d) for d in P['flowDays'][-SERIES_DAYS:]], 'histDates': [dash(d) for d in cal[-HIST_DAYS - 1:]],
        'rotation': rotation, 'board': P.get('board'), 'market': market, 'flow': flow, 'flow5': flow5, 'sectors': rows1, 'excludedSectors': exc1, 'stocks': rows2, 'excludedStocks': exc2, 'picks': picks, 'alternates': alts,
        'exports': sorted(items.values(), key=lambda v: (v['freq'] == '월간 통계', -(v['yoyPct'] if v['yoyPct'] is not None else -1e9))),
        'priceCheck': {'checked': x['checked'], 'mismatched': len(x['mismatch']), 'samples': x['mismatch'][:10]},
        'fetch': {'requests': req, 'failures': bad, 'byHost': stats, 'failedSamples': failed[:30]},
        'warnings': ctx.warnings, 'gaps': gaps, 'oscCheck': read_json(os.path.join(out_dir, 'osc_check.json')),
        'sources': [
            {'what': '업종 분류·구성종목·관리종목·재무·공시·리포트', 'name': '네이버 증권', 'url': 'https://finance.naver.com/sise/sise_group.naver?type=upjong'},
            {'what': '기관·외국인 일별 순매수', 'name': '네이버 증권(확정 {})'.format(dash(P['flowDate'])), 'url': 'https://finance.naver.com/item/frgn.naver'},
            {'what': '정규장 일봉', 'name': 'Yahoo Finance(지수와 일부 종목 보완은 네이버)', 'url': 'https://finance.yahoo.com'},
            {'what': '시황(TIP·QQQ·코스피 5년 일봉)', 'name': 'Yahoo Finance', 'url': 'https://finance.yahoo.com/quote/TIP/'},
            {'what': '시황을 보는 항목', 'name': '유튜브 태린이아빠(공개 영상)', 'url': TUBE},
            {'what': '컨센서스·목표주가', 'name': WISE_SRC + ' ' + (P['consensusAsOf'] or ''), 'url': 'https://navercomp.wisereport.co.kr'},
            {'what': '수출', 'name': '관세청 수출입무역통계', 'url': 'https://www.tradedata.go.kr'},
            {'what': '투자주의·경고·위험', 'name': ctx.krx_src, 'url': 'https://kind.krx.co.kr' if ctx.krx_src.startswith('KRX') else 'https://stock.naver.com/market/stock/kr/management/investmentAlert'}],
        'disclaimer': '공개 데이터 기반 정량 스크리닝 도구이며 매수 추천이 아닙니다.'}
    data['asOf'] = extra('기준일 정리', asof_meta, data, screen='기준일')
    return data


THEME_OPEN = 10      # 이보다 작은 테마는 종목 수도, 기업이 이보다 적은 업종은 이름도 공개판에 싣지 않는다
MIN_THEMES = 150      # 평소 260개 안팎


def rebase(p, d=2):
    """과거 시세를 첫 값=100으로 환산한다."""
    base = next((x for x in p if x), None)
    return [rnd(x / base * 100, d) if x and base else None for x in p]


PUBLIC_KEYS = (
    'schemaVersion', 'krxOk', 'generatedAtKst', 'elapsedSec', 'tradeDay', 'nextTradeDay', 'live', 'session', 'flowDate', 'consensusAsOf', 'exportAsOf', 'params', 'benchmark', 'counts', 'rsDates', 'oscDates', 'histDates',
    'rotation', 'board', 'market', 'flow', 'flow5', 'asOf', 'sectors', 'excludedSectors', 'stocks', 'excludedStocks', 'picks', 'alternates', 'exports', 'priceCheck', 'fetch', 'warnings', 'gaps', 'oscCheck', 'sources', 'disclaimer')


PUBLIC_SUB = {      # 맨 위 묶음 안에서 실을 칸
    'params': ('lookback', 'rf', 'topSectors', 'oscPct', 'deepPct', 'minCapEok', 'minValueEok', 'weights', 'oscParams', 'oscWindow', 'mansfieldDays', 'weightCapPct', 'indexMembers'),
    'counts': ('industries', 'sectorsCompared', 'sectorsExcluded', 'leaders', 'stage2Analyzed', 'stage2Excluded', 'turn', 'deep', 'gradeA', 'gradeB', 'consensusCovered'),
    'exportAsOf': ('tenDay', 'monthly', 'officialApi'), 'priceCheck': ('checked', 'mismatched'), 'fetch': ('requests', 'failures')}


def public_copy(data):
    """공개 사이트용 사본. 계산 결과(수익률·순위·점수·방향)와 종가만 남기고 제3자 원자료는 뺀다.

    빼는 것: FnGuide 추정치·상향률·목표주가·투자의견·증권사 이름, 증권사 리포트 제목, 재무 금액, 종목·지수의 과거 시세(60일 전=100으로 환산), 테마 구성종목과 업종별 집계(종목이 많은 업종의 이름만).
    """
    d = json.loads(dump_json({k: data[k] for k in PUBLIC_KEYS if k in data}))
    d['public'] = True
    for r in d['stocks']:
        c, fi = r['consensus'], r['financials']
        r['consensus'] = {k: c.get(k) for k in ('covered', 'reason', 'status', 'primaryYear', 'asOf', 'sourceUrl')}
        op, ni, debt, fin = fi.get('op'), fi.get('ni'), fi.get('debtRatio'), r['sector'] in FINANCIAL_SECTORS
        t = [] if op is None or ni is None else ['영업·순이익 흑자'] if op > 0 and ni > 0 else [n for n, v in (('영업적자', op), ('순손실', ni)) if v <= 0]
        if debt is not None and not fin:
            t.append('부채비율 200% ' + ('이상' if debt >= 200 else '미만'))
        r['financials'] = {'year': fi.get('year'), 'ok': fi.get('ok'), 'text': '{} {}'.format(fi['year'], ', '.join(t)) if fi.get('year') and t else '재무 미확인'}
        r['series']['price'] = rebase(r['series']['price'], 0)      # 1단위로 반올림해 과거 종가를 되살리지 못하게 한다
        for k in ('reports', 'summary'):
            r.pop(k, None)
        r['points'] = {k: None if v is None else int(round(v)) for k, v in r['points'].items()}
        r['score3'] = None if r['score3'] is None else int(round(r['score3']))
    for r in (d.get('rotation') or {}).get('rows', []):
        r['chart'] = public_chart(r['chart'])
    for r in d['stocks'] + (d.get('rotation') or {}).get('rows', []):      # 소수 둘째 자리 등락률은 과거 종가를 원 단위까지 되살린다
        r.update({k: rnd(v, 1) for k, v in r.items() if k in ('ret1', 'ret5', 'ret20', 'ret60', 'fromHigh60')})
    m = d.get('market')
    if m:
        col ={k: i for i, k in enumerate(m['universe']['cols'])}
        rows = m['universe']['rows']
        rk = [col['r{}'.format(n)] for n in m['periods']]
        pool = [x[col['ind']] for x in rows]
        for t in m['themes']:
            mem, ic = t.pop('m'), t.pop('ic', [])
            big = len(mem) >= THEME_OPEN
            # 종목이 많은 업종 셋의 이름만 둔다. 후보가 적은 업종은 이름만으로도 소속이 좁혀지므로 뺀다
            t.update(n=len(mem) if big else None, up=t.get('up') if big else [None] * len(rk), r=[rnd(x, 1) for x in t.get('r', [])], ind=sorted(k for k, n, *_ in ic if n > 1 and pool.count(k) >= THEME_OPEN))
        m['index'] = {k: rebase(v, 1) for k, v in (m.get('index') or {}).items()}
    d['flow'] = public_flow_all(d.get('flow'), [x[0] for x in m['universe']['rows']], (d.get('params') or {}).get('oscPct')) if m else None
    if 'flow5' in d:
        d['flow5'] = public_flow5(d['flow5'], [x[0] for x in m['universe']['rows']], d.get('flowDate')) if m else None
    d.update({k: {x: d[k][x] for x in v if x in d[k]} for k, v in PUBLIC_SUB.items() if isinstance(d.get(k), dict)})
    return strip_local_only(d)


def read_json(path):
    try:
        with open(path, encoding='utf-8') as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def csv_cell(x):
    """CSV 한 칸. 글이 =, +, -, @(전각 포함, 앞의 빈칸은 건너뛰고 본다)이나 탭, 줄바꿈으로 시작하면 스프레드시트가 수식으로 실행할 수 있어 작은따옴표를 앞에 붙인다. 숫자와 숫자로만 된 글은 그대로 둔다."""
    if x is None:
        return ''
    return "'" + x if isinstance(x, str) and re.match('[\\t\\r\\n]|[\\s\ufeff]*[=+@\\-＝＋－＠]', x) and not re.fullmatch('[+-]?[0-9][0-9,]*([.][0-9]+)?%?', x) else x


def csv_text(head, rows):
    b = io.StringIO()
    w = csv.writer(b, lineterminator='\r\n')
    w.writerow(head)
    for r in rows:
        w.writerow([csv_cell(x) for x in r])
    return '\ufeff' + b.getvalue()


def save(data, out_dir):
    st = {r['code']: r for r in data['stocks']}
    s1 = ['rank', 'name', 'leader', 'score', 'zRs', 'zSortino', 'zFlow', 'rs20', 'rs60', 'rs20Kosdaq', 'rs60Kosdaq', 'mansfield', 'sortino', 'annRet', 'downDev', 'foreign5', 'inst5', 'flow5Pct',
          'foreign20', 'inst20', 'flow20Pct', 'dual5', 'dual20', 'ret20', 'ret60', 'memberCount', 'capEok', 'avgValueEok']
    s2 = ['code', 'name', 'market', 'sector', 'status', 'osc', 'oscPrev', 'oscPct', 'oscPct3', 'oscZ', 'macd', 'signal', 'foreign5', 'inst5', 'flow5Pct', 'foreign20', 'inst20', 'flow20Pct', 'price', 'ret20', 'capEok', 'avgValueEok']
    r3 = []
    for kind, codes in (('빈집 우선선별', data['picks']), ('수급 중립·강세 참고', data['alternates'])):
        for i, c in enumerate(codes):
            r = st[c]
            k, e = r['consensus'], r['export']['primary'] or {}
            p = next((x for x in k.get('fy') or [] if x['year'] == k.get('primaryYear')), {})
            t = k.get('target') or {}
            r3.append([kind, i + 1, r.get('grade'), r['score3'], c, r['name'], r['sector'], r['status'], r['oscPct'], k.get('status') or k.get('reason'), k.get('primaryYear'), p.get('opYoY'), p.get('opRev1m'), p.get('opRev3m'),
                       t.get('now'), t.get('upside'), t.get('chg3m'), k.get('analysts'), k.get('asOf'), e.get('name') or r['export']['note'], e.get('yoyPct'), e.get('period'), e.get('source'), r['financials']['text'],
                       ', '.join(f['label'] for f in r['flags'])])
    atomic_write(os.path.join(out_dir, 'sectors.csv'), csv_text(s1, [[r[k] for k in s1] for r in data['sectors']]))
    atomic_write(os.path.join(out_dir, 'stage2_oscillator.csv'), csv_text(s2 + ['reasons'], [[r[k] for k in s2] + [' / '.join(r['turnReasons'] + r['failReasons'])] for r in data['stocks']]))
    atomic_write(os.path.join(out_dir, 'stage3_picks.csv'), csv_text(
        ['구분', '순위', '등급', '점수', '코드', '종목명', '업종', '수급상태', '오실레이터백분위', '컨센서스', '기준연도', '영업이익YoY%', '영업이익1개월변화%', '영업이익3개월변화%', '목표주가', '괴리율%', '목표주가3개월변화%', '추정기관수',
         '컨센서스기준일', '수출품목', '수출YoY%', '수출기간', '수출출처', '재무', '주의'], r3))
    atomic_write(os.path.join(out_dir, 'dashboard_data.js'), 'window.__SECTOR_MUSE_DATA__=' + js_embed(data) + ';\n')
    atomic_write(os.path.join(out_dir, 'dashboard_data.json'), dump_json(data))   # 화면이 읽는 파일은 마지막에 바꾼다


class Busy(Exception):
    pass


class ScanLock:
    """같은 폴더에 두 프로세스가 동시에 스캔하지 않게 한다. 20분 넘은 잠금은 중단된 것으로 본다."""

    def __init__(self, out_dir):
        self.path = os.path.join(out_dir, 'scan.lock')

    def __enter__(self):
        for _ in range(2):
            try:
                fd = os.open(self.path, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
                os.write(fd, str(os.getpid()).encode())
                os.close(fd)
                return self
            except FileExistsError:
                try:
                    if time.time() - os.path.getmtime(self.path) < 1200:
                        raise Busy('다른 스캔이 실행 중입니다')
                    os.remove(self.path)
                except FileNotFoundError:
                    pass
        raise Busy('다른 스캔이 실행 중입니다')

    def __exit__(self, *a):
        try:
            os.remove(self.path)
        except OSError:
            pass


STAGE_NAMES = {0: '대기', 1: '주도업종 확정', 2: '수급 빈집 탐색', 3: '수출·컨센서스 선별'}


class Runner:
    """스캔 1건의 실행과 진행 상태. 서버와 명령줄이 함께 쓴다."""

    def __init__(self, out_dir):
        self.out_dir = out_dir
        self.lock = threading.Lock()
        self.t0 = 0.0
        self.wrote = 0.0
        old = read_json(os.path.join(out_dir, 'dashboard_data.json')) or {}
        self.s = {'state': 'idle', 'stage': '0/3', 'stageNo': 0, 'stageName': '대기', 'percent': 0, 'message': '대기 중', 'elapsedSec': 0,
                  'lastUpdatedKst': old.get('generatedAtKst'), 'warnings': [], 'error': None, 'runId': 0}

    def status(self):
        with self.lock:
            d = dict(self.s)
            if d['state'] == 'running':
                d['elapsedSec'] = rnd(time.time() - self.t0, 1)
            return d

    def write_status(self, force=False):
        t = time.time()
        if force or t - self.wrote > 1:
            self.wrote = t
            try:
                atomic_write(os.path.join(self.out_dir, 'status.json'), dump_json(self.status()))
            except OSError:
                pass

    def progress(self, stage, pct, msg):
        with self.lock:
            self.s.update(stage='{}/3'.format(stage), stageNo=stage, stageName=STAGE_NAMES[stage], percent=int(max(self.s['percent'], min(99, pct))), message=msg)
        self.write_status()

    def begin(self):
        with self.lock:
            if self.s['state'] == 'running':
                return False
            self.t0 = time.time()
            self.s.update(state='running', stage='1/3', stageNo=1, stageName=STAGE_NAMES[1], percent=0, message='시작', elapsedSec=0, warnings=[], error=None, runId=self.s['runId'] + 1)
        return True

    def run(self, over, progress=None):
        """begin() 뒤에 부른다. 실패하면 이전 데이터 파일은 그대로 둔다."""
        def step(*a):
            self.progress(*a)
            if progress:
                progress(*a)
        try:
            with ScanLock(self.out_dir):
                data = scan(over, self.out_dir, step)
                save(data, self.out_dir)
            with self.lock:
                self.s.update(state='done', percent=100, message='완료', elapsedSec=data['elapsedSec'], lastUpdatedKst=data['generatedAtKst'], warnings=data['warnings'])
            return data
        except Exception as ex:
            known = isinstance(ex, (ScanError, Busy, ValueError))
            if not known:
                traceback.print_exc()
            with self.lock:
                self.s.update(state='error', message='갱신 실패: 이전 데이터를 유지합니다', elapsedSec=rnd(time.time() - self.t0, 1), error=str(ex) if known else '{}: {}'.format(type(ex).__name__, str(ex)[:200]))
            return None
        finally:
            self.write_status(True)


# =====================================================================
# 서버
# =====================================================================
def make_handler(runner):
    out_dir = runner.out_dir

    class H(BaseHTTPRequestHandler):
        protocol_version = 'HTTP/1.1'
        server_version = 'SectorMuse'

        def log_message(self, fmt, *a):
            if '/api/status' not in (a[0] if a and isinstance(a[0], str) else ''):
                sys.stderr.write('{} {}\n'.format(now_kst().strftime('%H:%M:%S'), fmt % a))

        def reply(self, code, body, ctype='application/json; charset=utf-8'):
            if not isinstance(body, (bytes, str)):
                body = dump_json(body)
            if isinstance(body, str):
                body = body.encode('utf-8')
            self.send_response(code)
            self.send_header('Content-Type', ctype)
            self.send_header('Content-Length', str(len(body)))
            self.send_header('Cache-Control', 'no-store')
            self.send_header('X-Content-Type-Options', 'nosniff')
            self.send_header('X-Frame-Options', 'DENY')
            self.end_headers()
            if self.command != 'HEAD':
                self.wfile.write(body)

        def send_file(self, path, ctype, missing):
            try:
                with open(path, 'rb') as f:
                    self.reply(200, f.read(), ctype)
            except OSError:
                self.reply(404, {'error': missing})

        def trusted(self):
            """이 PC(또는 --host로 연 주소)에서 연 화면의 요청인가. 다른 웹사이트가 이름만 바꿔 접근하는 것을 막는다."""
            host = self.headers.get('Host') or ''
            name = urllib.parse.urlsplit('//' + host).hostname or ''
            origin = self.headers.get('Origin')
            return (name == 'localhost' or bool(re.fullmatch(r'[\d.]+|[0-9a-f:]*:[0-9a-f:.]*', name))) and origin in (None, 'http://' + host)

        def do_GET(self):
            if not self.trusted():
                return self.reply(403, {'error': '허용하지 않는 주소에서 온 요청입니다'})
            p = urllib.parse.urlsplit(self.path).path
            if p in ('/', '/index.html', '/dashboard.html'):
                self.send_file(os.path.join(HERE, 'dashboard.html'), 'text/html; charset=utf-8', 'dashboard.html이 sector_muse.py와 같은 폴더에 없습니다')
            elif p in ('/api/data', '/dashboard_data.json'):
                self.send_file(os.path.join(out_dir, 'dashboard_data.json'), 'application/json; charset=utf-8', '아직 데이터가 없습니다. "실시간 업데이트"를 눌러 주세요')
            elif p == '/api/status':
                self.reply(200, runner.status())
            elif p == '/favicon.ico':
                self.reply(204, b'', 'image/x-icon')
            else:
                self.reply(404, {'error': '없는 주소입니다'})

        do_HEAD = do_GET

        def do_POST(self):
            n = int(num(self.headers.get('Content-Length')) or 0)
            if n > 10000:
                self.close_connection = True
                return self.reply(413, {'error': '요청이 너무 큽니다'})
            raw = self.rfile.read(n) if n > 0 else b''
            if urllib.parse.urlsplit(self.path).path != '/api/refresh':
                return self.reply(404, {'error': '없는 주소입니다'})
            if not self.trusted():
                return self.reply(403, {'error': '허용하지 않는 주소에서 온 요청입니다'})
            # JSON 본문만 받으면 다른 웹사이트가 사용자 몰래 갱신을 누를 수 없다(브라우저가 사전 확인을 요구)
            if (self.headers.get('Content-Type') or '').split(';')[0].strip().lower() != 'application/json':
                return self.reply(415, {'error': 'Content-Type: application/json 이 필요합니다'})
            try:
                over = json.loads(raw.decode('utf-8') or '{}')
                if not isinstance(over, dict):
                    raise ValueError('JSON 객체가 아닙니다')
                params(over)
            except ValueError as ex:
                return self.reply(400, {'error': '잘못된 설정: ' + str(ex)[:200]})
            if not runner.begin():
                return self.reply(409, {'error': '이미 갱신 중입니다', 'status': runner.status()})
            threading.Thread(target=runner.run, args=(over,), daemon=True).start()
            self.reply(202, {'ok': True, 'status': runner.status()})
    return H


class Server(ThreadingHTTPServer):
    daemon_threads = True
    allow_reuse_address = os.name != 'nt'   # Windows에서는 켜면 같은 포트에 두 서버가 붙는다

    def handle_error(self, request, client_address):
        if not isinstance(sys.exc_info()[1], ConnectionError):   # 브라우저가 창을 닫아 끊긴 연결은 오류가 아니다
            super().handle_error(request, client_address)


def serve(a):
    runner = Runner(a.out_dir)
    try:
        srv = Server((a.host, a.port), make_handler(runner))
    except OSError as ex:
        print('포트 {}을(를) 열 수 없습니다: {}'.format(a.port, ex), file=sys.stderr)
        return 1
    url = 'http://{}:{}/'.format('127.0.0.1' if a.host in ('0.0.0.0', '') else a.host, srv.server_address[1])
    print('대시보드: {}  (끝내려면 Ctrl+C)'.format(url), flush=True)
    if a.open:
        import webbrowser
        threading.Timer(0.5, webbrowser.open, [url]).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        srv.server_close()
    return 0


# =====================================================================
# 오실레이터 파라미터 점검
# =====================================================================
def check_problems(out, lag):
    """과거 점검 결과를 그대로 실어도 되는지. 문제가 있으면 이전 결과를 남긴다."""
    h = next(r for r in out['rows'] if r['params'] == out['used'])['turn']['h10']
    bad = []
    if out['stocks'] < 100:
        bad.append('수급 이력이 충분한 종목이 {}개뿐입니다(최소 100개)'.format(out['stocks']))
    if h['n'] < 300 or h['t'] is None or h['excessPct'] is None:
        bad.append('빈집 변곡 신호가 {}건뿐입니다(최소 300건)'.format(h['n']))
    if lag > 5:
        bad.append('수급 확정일이 {}거래일 전입니다'.format(lag))
    return bad


def osc_check(a):
    """시총 상위 종목의 약 300거래일 수급으로 파라미터별 '빈집 변곡' 신호 뒤의 초과수익을 잰다."""
    ctx = Ctx(lambda s, p, m: print('\r{:<60}'.format(m), end='', file=sys.stderr))
    P = params({})
    live = setup_market(ctx, P)
    secs = load_industries(ctx)
    warns = match_warnings(load_krx_warnings(ctx), secs)
    pool = sorted((x for s in secs for x in s['stocks'] if usable(x, warns)), key=lambda x: -x['cap'])[:200]
    prepare_stocks(ctx, P, pool, 5, live, 1, 0, 100)
    cal = P['cal']
    end = cal.index(P['flowDate'])
    pool = [x for x in pool if x['avgValue'] >= P['min_value'] and len(x['flow']) >= 200]
    pos = {d: i for i, d in enumerate(cal)}

    def fwd(x, i, h):   # 신호는 장 마감 뒤에 확정되므로 다음 거래일 종가에 산다고 본다
        a_, b_ = x['close'][i + 1], x['close'][i + 1 + h]
        return b_ / a_ - 1 if a_ and b_ else None
    res = []
    hs = (5, 10, 20)
    # 비교 기준: 같은 날 표본 전체의 평균 수익률
    base = {}
    for h in hs:
        for i in range(len(cal) - 1 - h):
            v = [r for r in (fwd(x, i, h) for x in pool) if r is not None]
            base[(h, i)] = mean(v) if v else None
    for prm in ((5, 20, 9), (12, 26, 9)):
        got = {'turn': [], 'deep': []}
        flips = seen = 0
        for x in pool:
            ds = [d for d in cal[:end + 1] if d >= min(x['flow'])]
            f = [sum(x['flow'].get(d, (0.0, 0.0))) / x['shares'] * 100 for d in ds]
            _, _, osc = flow_oscillator(f, prm)
            prev = None
            for t in range(OSC_WINDOW + 40, len(ds)):
                c = classify_osc(osc[:t + 1], f[:t + 1], P['osc_pct'])['status']
                seen += 1
                if osc[t] * osc[t - 1] < 0:
                    flips += 1
                if c in got and c != prev:
                    got[c].append((x, pos[ds[t]]))
                prev = c
        row = {'params': '/'.join(map(str, prm)), 'signFlipPct': rnd(flips / seen * 100, 1) if seen else None}
        for k, ev in got.items():
            row[k] = {'signals': len(ev)}
            for h in hs:
                by = {}
                for x, i in ev:
                    if i + 1 + h < len(cal):
                        r = fwd(x, i, h)
                        if r is not None and base[(h, i)] is not None:
                            by.setdefault(i, []).append(r - base[(h, i)])
                v = [y for z in by.values() for y in z]
                day = [mean(z) for z in by.values()]
                sd = math.sqrt(sum((y - mean(day)) ** 2 for y in day) / (len(day) - 1)) if len(day) > 2 else None
                row[k]['h{}'.format(h)] = {'n': len(v), 'excessPct': rnd(mean(v) * 100) if v else None, 'hitPct': rnd(sum(1 for y in v if y > 0) / len(v) * 100, 1) if v else None,
                                          # 보유 기간이 겹치는 날을 감안해 유효 표본 수를 h로 나눈다
                                          't': rnd(mean(day) / (sd / math.sqrt(max(1.0, len(day) / float(h))))) if sd else None}
        res.append(row)
    out = {'generatedAtKst': now_kst().strftime('%Y-%m-%d %H:%M'), 'stocks': len(pool), 'from': dash(cal[0]), 'to': dash(P['flowDate']), 'used': '/'.join(map(str, OSC_PARAMS)), 'rows': res,
           'note': '시총 상위 표본(현재 상장 종목 기준이라 생존 편향 있음). 신호 다음 거래일 종가 매수, 같은 날 표본 평균 대비 초과수익, 비용 미반영. |t|가 2 미만이면 우연과 구분되지 않는다.'}
    print('\n' + json.dumps(out, ensure_ascii=False, indent=1))
    bad = check_problems(out, len(cal) - 1 - end)
    if bad:
        print('결과를 저장하지 않았습니다(이전 점검 결과 유지): ' + ' / '.join(bad), file=sys.stderr)
        return 1
    atomic_write(os.path.join(a.out_dir, 'osc_check.json'), dump_json(out))
    return 0


# =====================================================================
# 자체 시험
# =====================================================================
def self_test():
    import unittest

    class At:
        """시험하는 동안 '지금'을 바꾼다."""

        def __init__(self, *t):
            self.t = datetime(*t)

        def __enter__(self):
            self.old = globals()['now_kst']
            globals()['now_kst'] = lambda: self.t

        def __exit__(self, *a):
            globals()['now_kst'] = self.old

    class T(unittest.TestCase):
        def test_sortino_known_value(self):
            r = [0.01, -0.02, 0.03, -0.01] * 5
            s = sortino(r, 0.0)
            dd = math.sqrt((0.02 ** 2 + 0.01 ** 2) / 4) * math.sqrt(252)   # 분모는 전체 관측일수
            self.assertAlmostEqual(s['downDev'], dd * 100)
            self.assertAlmostEqual(s['ratio'], 0.0025 * 252 / dd)

        def test_sortino_rf_and_edge(self):
            r = [0.01, -0.02, 0.03, -0.01] * 5
            self.assertLess(sortino(r, 5.0)['ratio'], sortino(r, 0.0)['ratio'])
            e = sortino([0.01] * 20, 3.0)
            self.assertIsNone(e['ratio'])
            self.assertIn('하방변동 없음', e['note'])
            self.assertIsNone(sortino([0.01] * 5, 3.0)['ratio'])

        def test_relative_strength(self):
            self.assertAlmostEqual(rel_strength(0.20, 0.10), (1.2 / 1.1 - 1) * 100)
            self.assertAlmostEqual(rel_strength(-0.1, -0.1), 0)
            self.assertIsNone(rel_strength(None, 0.1))

        def test_mansfield(self):
            self.assertAlmostEqual(mansfield([1.0] * 10, [2.0] * 10, 10), 0)
            self.assertAlmostEqual(mansfield([1, 1, 1, 2], [1, 1, 1, 1], 4), (2 / 1.25 - 1) * 100)
            self.assertIsNone(mansfield([1.0] * 5, [1.0] * 5, 10))

        def test_winsor_z(self):
            z = winsor_z([1, 2, 3, None, 4, 1000])
            self.assertIsNone(z[3])
            self.assertAlmostEqual(sum(x for x in z if x is not None), 0)
            self.assertEqual(winsor_z([5, 5, 5, 5]), [0, 0, 0, 0])

        def test_weights(self):
            w = capped_weights([90, 5, 3, 1, 1], 0.3)
            self.assertAlmostEqual(sum(w), 1)
            self.assertLessEqual(max(w), 0.3 + 1e-9)
            self.assertAlmostEqual(capped_weights([3, 1], 0.3)[0], 0.5)   # 종목이 적으면 1/n까지 허용

        def test_sector_returns_hold_price_while_halted(self):
            r = sector_returns([(1.0, [100.0, None, None, 110.0]), (1.0, [None, 100.0, 100.0, 100.0])], 4)
            self.assertEqual([round(x, 6) for x in r[:2]], [0.0, 0.0])       # 정지 중에는 0%, 상장 전 종목은 빠진다
            self.assertAlmostEqual(r[2], 0.05)                               # 재개일 +10%가 반영된다

        def test_sector_returns_skip_corporate_action(self):
            r = sector_returns([(10, [100, 110, 121]), (10, [100, 20, 20])], 3)   # 둘째 종목의 -80%는 제외
            self.assertAlmostEqual(r[0], 0.10)
            self.assertGreater(r[1], 0)

        def test_oscillator(self):
            _, _, o = flow_oscillator([0.0] * 80)
            self.assertTrue(all(abs(x) < 1e-12 for x in o))
            f = [0.1] * 60 + [-0.2] * 20
            self.assertLess(flow_oscillator(f)[2][-15], 0)
            self.assertGreater(flow_oscillator([-x for x in f])[2][-15], 0)
            m, s, o = flow_oscillator(f)
            self.assertAlmostEqual(o[-1], m[-1] - s[-1])

        def test_ema(self):
            self.assertEqual(ema([1, 1, 1], 5), [1, 1, 1])
            self.assertAlmostEqual(ema([0, 3], 5)[1], 1.0)

        def test_classify_turn(self):
            osc = [0.5] * 57 + [-1.0, -2.0, -1.8]
            c = classify_osc(osc, [-1.0] * 60, 25)
            self.assertEqual(c['status'], 'turn')
            self.assertEqual(c['reasons'], ['오실레이터가 전날보다 상승'])
            c = classify_osc([0.5] * 57 + [-1.0, -2.0, -2.1], [-1.0] * 59 + [2.0], 25)
            self.assertEqual((c['status'], c['flipDays']), ('turn', 1))

        def test_classify_deep_and_none(self):
            c = classify_osc([0.5] * 57 + [-1.0, -2.0, -3.0], [-1.0] * 60, 25)
            self.assertEqual(c['status'], 'deep')
            c = classify_osc([-0.5] * 57 + [1.0, 2.0, 3.0], [1.0] * 60, 25)
            self.assertEqual(c['status'], 'none')
            c = classify_osc([-5.0] * 40 + [-1.0] * 18 + [-0.9, -0.8], [1.0] * 60, 25)   # 음수지만 바닥권이 아님
            self.assertEqual(c['status'], 'none')

        def test_pct_rank(self):
            self.assertAlmostEqual(pct_rank([1, 2, 3, 4], 1), 12.5)
            self.assertAlmostEqual(pct_rank([1, 1, 1, 1], 1), 50)

        def test_revision(self):
            self.assertAlmostEqual(revision(110, 100)['pct'], 10)
            self.assertEqual(revision(50, -10), {'pct': None, 'dir': 1, 'note': '흑자전환'})
            self.assertEqual(revision(-20, -10)['dir'], -1)
            self.assertIsNone(revision(None, 10)['dir'])
            u, d, n = revision(110, 100), revision(90, 100), revision(None, 1)
            self.assertEqual([consensus_status(u, u), consensus_status(u, d), consensus_status(d, n), consensus_status(n, n)], ['up', 'mixed', 'down', 'none'])

        def test_revision_threshold(self):
            self.assertEqual([revision(x, 100)['dir'] for x in (100.5, 102, 98)], [0, 1, -1])

        def test_stage3_grade(self):
            def mk(**k):
                x = {'consensus': {'covered': True, 'status': 'up', 'primaryYear': 2027, 'target': {'chg3m': 5},
                                   'fy': [{'year': 2027, 'opRev3m': 5, 'opRev1m': 2, 'opYoY': 20, 'opRev3mNote': None}]},
                     'export': {'primary': {'yoyPct': 15}}, 'financials': {'ok': True, 'op': 1, 'ni': 1, 'debtRatio': 50},
                     'status': 'turn', 'turnReasons': ['a'], 'sector': '기계', 'flags': []}
                x.update(k)
                score_stage3(x, True)
                return x
            self.assertEqual(mk()['grade'], 'A')
            self.assertEqual(mk(status='deep')['grade'], 'B')
            self.assertEqual(mk(consensus={'covered': False}, export={'primary': None})['grade'], 'C')
            # 통관 수출이 없는 업종(7판): 남은 두 조건이 모두 맞아야 A, 하나라도 빠지면 C. B는 없다
            for kind in ('domestic', 'service'):
                x = mk(export={'kind': kind, 'primary': None})
                self.assertEqual((x['grade'], x['gradeText'], x['checks3']['export']), ('A', '적용 조건 모두 충족 (2/2 · 수출 해당 없음)', None))
                self.assertEqual([mk(export={'kind': kind, 'primary': None}, **k)['grade'] for k in ({'status': 'deep'}, {'consensus': {'covered': False}}, {'financials': {'ok': False, 'op': -1, 'ni': 1, 'debtRatio': 50}}, {'flags': [{'level': 'block', 'label': '투자경고', 'date': None}]})], ['C', 'C', 'C', 'X'])
            self.assertEqual(mk(export={'kind': 'goods', 'primary': None})['grade'], 'B')      # 수출 기업인데 통계만 없으면 그대로 B
            self.assertEqual(mk(consensus={'covered': False})['points']['consensus'], 0)   # 없는 데이터는 0점
            self.assertIsNone(mk(consensus={'covered': False})['checks3']['consensus'])
            self.assertEqual(mk(financials={'ok': False, 'op': -1, 'ni': 1, 'debtRatio': 50})['grade'], 'C')
            self.assertEqual(mk(flags=[{'level': 'block', 'label': '투자경고', 'date': None}])['grade'], 'X')
            x = mk()
            self.assertIs(x['checks3']['noWarning'], True)
            score_stage3(x, True, False)                                                     # 경고 목록을 받지 못한 날
            self.assertIsNone(x['checks3']['noWarning'])
            self.assertIn('미확인', x['gradeText'])

        def test_ten_day_yoy(self):
            def row(m, d, v):
                return dict([('priodMon', m), ('priodDt', d)] + [('itemUsdAmt{:02d}'.format(i), ' {:,}'.format(v)) for i in range(11)])
            it, last = ten_day_items([row('202512', '01~10', 1000), row('202512', '01~20', 2000), row('202612', '01~10', 1500), row('202612', '01~20', 5000)], 's', 'u')
            self.assertEqual(last, (202612, 2))
            self.assertAlmostEqual(it['semi']['yoyPct'], 150.0)
            self.assertEqual(it['semi']['valueMusd'], 5.0)
            self.assertEqual(ten_day_items([], 's', 'u'), ({}, None))

        def test_month_add(self):
            self.assertEqual([month_add(202601, -1), month_add(202612, 1), month_add(202611, -12)], [202512, 202701, 202511])

        def test_mapping_tables(self):
            keys = {k for k, _ in TEN_DAY} | {h[0] for h in HS_ITEMS}
            for v in list(SECTOR_EXPORT.values()) + [x[1] for x in STOCK_EXPORT.values()]:
                self.assertTrue(set(v) <= keys, v)
            self.assertFalse(set(SECTOR_EXPORT) & (SECTOR_DOMESTIC | SECTOR_SERVICE))
            self.assertEqual(map_export({'code': 'x', 'name': 'x'}, '은행', {})['kind'], 'domestic')

        def test_xss_escape(self):
            s = js_embed({'t': '</script><img src=x onerror=alert(1)>&\u2028'})
            for bad in ('<', '>', '&', '\u2028'):
                self.assertNotIn(bad, s)
            self.assertEqual(json.loads(s)['t'], '</script><img src=x onerror=alert(1)>&\u2028')
            page = open(os.path.join(HERE, 'dashboard.html'), encoding='utf-8').read()
            self.assertIn('function esc(', page)

        def test_json_nan(self):
            s = dump_json({'a': float('nan'), 'b': [float('inf'), 1.5], 'c': '한글', 'd': None})
            self.assertEqual(json.loads(s), {'a': None, 'b': [None, 1.5], 'c': '한글', 'd': None})

        def test_params(self):
            self.assertEqual(params({'lookback': '20', 'unknown': 1})['lookback'], 20)
            for bad in ({'lookback': 5}, {'rf': 'abc'}, {'rf': float('nan')}, {'top_sectors': 99}, {'w_rs': 0, 'w_sortino': 0, 'w_flow': 0}):
                self.assertRaises(ValueError, params, bad)

        def test_num(self):
            self.assertEqual([num('+1,234'), num('-5.5%'), num('-'), num('N/A'), num(None), num(' 5,271,795')], [1234.0, -5.5, None, None, None, 5271795.0])

        def test_ret_n(self):
            c = [100.0, 110.0, 121.0, 133.1]
            self.assertAlmostEqual(ret_n(c, 1), 10)
            self.assertAlmostEqual(ret_n(c, 3), 33.1)
            self.assertIsNone(ret_n(c, 4))                          # 이력 부족
            self.assertIsNone(ret_n([100.0, 110.0, None], 1))       # 마지막 날 시세 없음(거래정지)
            self.assertIsNone(ret_n([100.0, 20.0, 22.0], 2))        # 병합·분할 구간
            self.assertIsNone(ret_n([100.0, None, None, 110.0], 1, 1))
            self.assertAlmostEqual(ret_n([100.0, None, 110.0], 1, 1), 10)
            self.assertAlmostEqual(ret_n([100.0, None, 110.0], 1), 10)   # 하루 빠지면 그 앞 거래일과 비교

        def test_streak(self):
            self.assertEqual([streak(v) for v in ([1, 2, 3], [-1, 2, 3], [1, -2, -3], [1, 0], [], [5, -1])], [3, 2, -2, 0, 0, -1])

        def test_trend_state(self):
            up = list(range(1, 61))
            self.assertEqual(trend_state(up), '상승 추세')
            self.assertEqual(trend_state(up[::-1]), '하락 추세')
            self.assertEqual(trend_state(up[:-1] + [40]), '상승 추세 속 조정')
            self.assertEqual(trend_state(up[::-1][:-1] + [30]), '하락 추세 속 반등')

        def test_percentiles_and_rs(self):
            self.assertEqual([None if x is None else round(x, 9) for x in percentiles([10, None, 20, 20])], [round(100 / 6.0, 9), None, round(200 / 3.0, 9), round(200 / 3.0, 9)])
            r = rs_scores([(i, i) for i in range(200)] + [(None, 5)])
            self.assertEqual((r[0], r[199], r[200]), (1, 99, None))
            self.assertEqual(sorted(r[:200]), r[:200])

        def test_cond_stats(self):
            self.assertEqual(cond_stats([0.02, -0.01, 0.03, None, 0.01, 0.0, 0.9], [0.01] * 7, [0, 1, 2, 3, 4, 5]), [1.0, 0.0, 40])
            self.assertIsNone(cond_stats([0.01] * 9, [0.0] * 9, [0, 1, 2, 3]))    # 5일 미만
            self.assertIsNone(cond_stats([None] * 7 + [0.01] * 6, [0.0] * 13, list(range(13))))     # 해당 일수의 절반 미만
            self.assertEqual(cond_stats([None] * 6 + [0.01] * 6, [0.0] * 12, list(range(12))), [1.0, 1.0, 100])

        def test_theme_industries(self):
            def st(ind, *ud):
                return {'indId': ind, 'ud': list(ud)}
            m = [st('a', 0.01, 0.02, 0.03, 0.04, 0.05, 0.5), st('b', -0.01, -0.01, -0.01, -0.01, -0.01, 0.5), st('a', 0.03, 0.04, 0.05, 0.06, 0.07, 0.5), st('c', 0.0, None, None, None, None, 0.5), st('d', 0, 0, 0, 0, 0, 0)]
            self.assertEqual(theme_industries(m, [[0, 1, 2, 3, 4], [0, 1]], {'a': 7, 'b': 2, 'c': 3, 'd': 9}, [0.01] * 6),
                             [[7, 2, [4.0, None], [3.0, None]], [2, 1, [-1.0, None], [-2.0, None]], [3, 1, [None, None], [None, None]]])     # 종목 많은 순 3개, 5일 미만 상황과 시세가 절반도 없는 업종은 비운다

        def test_us_moves(self):
            # 월·화 KRX. 금요일 미국장(+10%)은 월요일에, 월요일 미국장(-5%)은 화요일에, 화요일 미국장(+2%)은 다음 거래일에 반영된다
            us = {20270107: 100.0, 20270108: 110.0, 20270111: 104.5, 20270112: 106.59}
            m = us_moves(us, [20270108, 20270111, 20270112])
            self.assertEqual([round(x, 6) for x in m], [10.0, -5.0, 2.0])
            self.assertEqual(us_moves({}, [1, 2]), [None, None])

        def test_market_headline(self):
            for a, w in (((1, 700, 300), '코스피는 올랐고 오른 종목이 더 많았습니다'), ((-1, 700, 300), '코스피는 내렸지만 오른 종목이 더 많았습니다'), ((-1, 300, 700), '코스피는 내렸고 내린 종목이 더 많았습니다'),
                         ((1, 300, 700), '코스피는 올랐지만 내린 종목이 더 많았습니다'), ((0, 500, 500), '코스피는 제자리였고 종목별로는 엇갈렸습니다'), ((0.1, 300, 700), '코스피는 제자리였지만 내린 종목이 더 많았습니다')):
                self.assertEqual(market_headline(*a), w)
            self.assertEqual(market_headline(1, 300, 700, True), '코스피는 오르고 있지만 내린 종목이 더 많습니다')
            self.assertIn('부족', market_headline(None, 1, 1))

        def test_rotation_sortino_mark(self):
            self.assertEqual(sortino_mark([0.01] * 20, 3.0), float('inf'))
            self.assertEqual(sortino_mark([0.01] * 5, 3.0), float('-inf'))           # 관측일 부족은 합격이 아니다
            r = [0.01, -0.02, 0.03, -0.01] * 5
            self.assertEqual(sortino_mark(r, 0.0), sortino(r, 0.0)['ratio'])

        def test_rotation_sector_trend(self):
            n = 130
            P = {'cal': list(range(n)), 'flowDate': n - 1, 'lookback': 60, 'rf': 3.0}

            def go(r):
                idx = [100.0]
                for x in r:
                    idx.append(idx[-1] * (1 + x))
                return sector_trend(P, {'id': 's', 'ret': r, 'idx': idx})[1]
            up, down = [0.01, -0.005] * 65, [-0.01, 0.005] * 65
            a = go(up[:n - 1])
            self.assertEqual((a['pass'], a['days'], a['gone'], a['over']), (True, PASS_DAYS, None, [1, 1, 1]))
            b = go(down[:n - 1])
            self.assertEqual((b['pass'], b['days'], b['gone'], b['over']), (False, 0, None, [0, 0, 0]))
            c = go(up[:n - 4] + [-0.2, 0.0, 0.0])                     # 사흘 전에 크게 빠져 조건을 벗어났다
            self.assertEqual((c['pass'], c['days'], c['gone']), (False, 0, 3))
            d = go([-0.001] * (n - 3) + [0.3, 0.001])                 # 이틀 전에 조건을 채웠다
            self.assertEqual((d['pass'], d['days'], d['gone']), (True, 2, None))
            near = [0.004, -0.0036] * 65
            f = [go([x + k * 1e-6 for x in near[:n - 1]]) for k in range(-40, 400)]
            self.assertTrue(any(0.95 < x['sortino'] < 1 for x in f) and all((x['sortino'] >= 1) == x['pass'] for x in f))      # 미달이 1.0으로 보이지 않는다
            e = go([0.01] * (n - 1))                                  # 내린 날이 없으면 비율을 낼 수 없지만 추세는 있다
            self.assertEqual((e['pass'], e['sortino']), (True, None))

        def test_rotation_sector_months(self):
            cal = [20261000 + 15, 20261030, 20261110, 20261127, 20261204, 20261230, 20270104]
            P = {'cal': cal, 'flowDate': 20261230, 'calc': [{'id': 'a', 'idx': [1.0, 1.0, 5.0, 1.1, 1.1, 1.1, 9.0]}, {'id': 'b', 'idx': [1.0, 2.0, 2.0, 2.0, 2.0, 3.0, 3.0]}]}
            self.assertEqual(sector_months(P), [['2026-12', [['b', 50.0], ['a', 0.0]]], ['2026-11', [['a', 10.0], ['b', 0.0]]]])      # 월말끼리만 견주고, 수급 확정일 뒤는 보지 않는다
            self.assertEqual(sector_months(P, 1, 1), [['2026-12', [['b', 50.0]]]])
            P['cal'] = [20260915, 20260930] + cal[2:]                      # 10월이 통째로 없으면 두 달 수익을 11월 것으로 싣지 않는다
            self.assertEqual([m for m, _ in sector_months(P)], ['2026-12'])

        def test_rotation_targets(self):
            def st(code, px, n, q=1e6):
                return {'code': code, 'shares': 1e6, 'close': [None] * (80 - n) + [px] * n, 'vol': [q] * 80}
            v = [st('A', 10000.0, 80), st('B', 30000.0, 80), st('C', 90000.0, 39), st('D', 50000.0, 80, 900.0)]
            self.assertEqual(pick_targets(v, 79), ['B', 'A'])          # C는 상장 40일 미만, D는 거래대금 부족
            v[1]['close'][79] = 5000.0
            self.assertEqual((pick_targets(v, 78), pick_targets(v, 79)), (['B', 'A'], ['A', 'B']))      # 그날까지의 값만 쓴다

        def test_rotation_lines(self):
            self.assertEqual(moving_avg([1.0, 2.0, 3.0, 4.0], 2), [None, 1.5, 2.5, 3.5])
            self.assertEqual(moving_avg([1.0, 2.0, None, 4.0, 6.0], 2), [None, 1.5, None, None, 5.0])      # 시세가 없는 날을 건너뛰어 평균 내지 않는다

            def bar(low, close, v=1.0):
                return (0, close, close, low, close, v)
            up, m = bar(105, 110), [100.0] * 4
            self.assertEqual(line_events([up, bar(100, 103), up, up], m), [(1, True)])              # 저가가 선에 꼭 닿아도 닿은 것이다
            self.assertEqual(line_events([up, bar(100.1, 103), up, up], m), [])
            self.assertEqual(line_events([up, bar(95, 100), bar(95, 99), bar(95, 101)], m), [(1, True)])      # 전날 종가가 선과 같으면 위에서 내려온 것이 아니다
            self.assertEqual(line_events([up, bar(95, 99), bar(90, 105), bar(99, 104)], m), [(1, False), (3, True)])
            self.assertEqual(line_events([up, bar(100, 103, 0.0), up, up], m), [])                  # 거래가 없던 날은 세지 않는다
            self.assertEqual(line_events([up, bar(95, 103), up], [None, 100.0, 100.0]), [])

        def test_rotation_line_part(self):
            days = list(range(20260101, 20260301))
            bars = [(d, 99.0 + i, 101.0 + i, 98.0 + i, 100.0 + i, 10.0) for i, d in enumerate(days)]
            s = line_part(bars, days)
            g = {x[0]: x for x in s['lines']}
            self.assertEqual([x[0] for x in s['lines']], list(LINE_DAYS))
            self.assertEqual(g[5][1], rnd(299 / 297.0 * 100 - 100))
            self.assertEqual((len(s['c']), len(s['o']), s['c'][-1], s['v'][-1]), (200, LINE_LOOK, 299.0, 100))
            self.assertEqual(g[5][2], [k + 1 for k in range(LINE_LOOK)])                     # 저가가 날마다 5일선까지 내려왔다가 그 위에서 끝난다
            short = {x[0]: x for x in line_part(bars[-50:], days)['lines']}
            self.assertEqual((short[60], short[45][1] is None), ([60, None, []], False))      # 이력이 모자란 선은 비운다
            hole = line_part([b for b in bars if b[0] != days[-5]], days)
            self.assertEqual([i for i, v in enumerate(hole['o']) if v is None], [LINE_LOOK - 5])      # 시세가 없는 날은 비워 둔다
            self.assertEqual([x[1] is None for x in hole['lines']], [True] * 8)                       # 그날이 낀 선도 비운다
            self.assertEqual(hole['lines'][0][2][-1], LINE_LOOK - 5)                                 # 빠진 날 앞의 기록은 남는다
            self.assertIsNone(line_part(bars[:-1], days))                                     # 기준일 시세가 없으면 그리지 않는다
            p = public_chart(s)
            self.assertEqual((p['c'][-1], p['c'][-2], p['lines']), (100.0, 99.5, s['lines']))
            self.assertTrue(all(abs(v / (w / 2.99) - 1) < 0.0026 for k in 'cohl' for v, w in zip(p[k], s[k])))      # 낮은 값도 같은 비율로 어림한다
            self.assertTrue(len(set(p['c'])) < len(set(s['c'])))
            self.assertEqual(s['c'][-1], 299.0)
            self.assertIsNone(public_chart(None))

        def test_rotation_month_high(self):
            cal = [20260000 + 100 * m + d for m in range(1, 13) for d in (5, 20, 28)]
            c = [100.0 + i for i in range(36)]
            self.assertTrue(month_high(cal, c))
            c[30] = 999.0                                                  # 월말이 아닌 날의 고점은 보지 않는다
            self.assertTrue(month_high(cal, c))
            c[32] = 136.0
            self.assertFalse(month_high(cal, c))
            c[35] = 136.0                                                  # 같으면 신고가로 친다
            self.assertTrue(month_high(cal, c))
            for i in (35, 32, 2):                                          # 기준일이나 월말 종가가 하나라도 없으면 앞날 값으로 대신하지 않는다
                self.assertIsNone(month_high(cal, [None if j == i else x for j, x in enumerate(c)]))
            self.assertIsNone(month_high([20250928] + cal[:3] + cal[6:], [1.0] + c[:3] + c[6:]))      # 달력에 한 달이 통째로 빠졌다
            self.assertIsNone(month_high(cal, [None] * 3 + c[3:]))         # 상장한 지 열두 달이 안 됐다
            self.assertIsNone(month_high(cal[3:], c[3:]))
            self.assertTrue(month_high([20251230] + cal, [9999.0] + [100.0 + i for i in range(36)]))      # 열두 달보다 오래된 고점은 보지 않는다

        def test_rotation_ohlc(self):
            cal = list(range(20261201, 20261211))
            ts = [int((datetime(2026, 12, d % 100) - datetime(1970, 1, 1)).total_seconds()) for d in cal]
            q = {'open': [10.0] * 10, 'high': [12.0] * 10, 'low': [9.0] * 10, 'close': [11.0] * 10, 'volume': [5] * 10}

            class C:
                text = '[["20261203", 10, 12, 9, 10.5, 7, 1.0],\n["20261204", 0, 0, 0, 11, 0, 1.0]]'

                def fetch_json(self, u, label=''):
                    return {'chart': {'result': [{'timestamp': ts, 'indicators': {'quote': [q]}}]}}

                def fetch(self, u, label=''):
                    return self.text
            x = {'code': 'A', 'name': 'A', 'market': 'KOSPI', 'closeBy': {d: 11.0 for d in cal}}
            b = load_ohlc(C(), x, cal, 20261209)
            self.assertEqual((len(b), b[-1]), (9, (20261209, 10.0, 12.0, 9.0, 11.0, 5.0)))      # 기준일 뒤의 봉은 버린다
            for k in ('close', 'low'):                                                                                # 종가만 있고 저가가 빠진 날도 종가로 대신하지 않는다
                keep, q[k][2] = q[k][2], None
                b = load_ohlc(C(), x, cal, 20261209)
                self.assertEqual((len(b), b[1][4], b[2]), (9, 11.0, (20261203, 10.0, 12.0, 9.0, 10.5, 7.0)))          # 빠진 날만 네이버로 채운다
                q[k][2] = keep
            q['open'][6] = None
            self.assertNotIn(20261207, [v[0] for v in load_ohlc(C(), x, cal, 20261209)])                               # 네이버에도 없으면 비워 둔다
            q['open'][6] = 10.0
            C.text = '[["20261203", 20, 21, 19, 20.5, 7, 1.0],\n["20261204", 0, 0, 0, 20, 0, 1.0],\n["20261207", 11, 11, 11, 11, 1, 1.0]]'
            b = load_ohlc(C(), dict(x, closeBy={d: 20.0 for d in cal}), cal, 20261209)
            self.assertEqual(b, [(20261203, 20.0, 21.0, 19.0, 20.5, 7.0), (20261204, 20.0, 20.0, 20.0, 20.0, 0.0)])      # 값이 크게 다르면 네이버만 쓰고, 네이버 봉도 크게 다르면 버린다
            q['low'][2] = None
            self.assertNotIn(20261203, [v[0] for v in load_ohlc(C(), x, cal, 20261209)])                               # 채울 봉의 종가가 이미 쓰는 종가와 크게 다르다
            q['low'][2], q['low'][8] = 9.0, None
            for c, n in ((11.5, 8), (11.1, 8), (11.0, 9)):                                                                        # 기준일 종가는 표와 같아야 한다
                C.text = '[["20261209", 11, 12, 9, {}, 7, 1.0]]'.format(c)
                self.assertEqual(len(load_ohlc(C(), x, cal, 20261209)), n)

        def test_us_month(self):
            k = lambda m, d, h, n=0: us_month(datetime(2027, m, d, h, n))
            self.assertEqual((k(1, 30, 2), k(1, 30, 7), k(1, 31, 12), k(2, 1, 8, 17), k(2, 2, 8)), (202701, 202702, 202702, 202702, 202702))      # 1월 마지막 미국 장은 한국 1/30 새벽에 닫힌다
            self.assertEqual((k(1, 1, 16), k(1, 29, 8)), (202701, 202701))

        def test_rotation_company_row(self):
            days = list(range(1, 121))
            x = {'code': 'A', 'name': 'A', 'market': 'KOSPI', 'last': 10.0, 'cap': 1.0, 'shares': 1e6, 'close': [10.0] * 120, 'closeBy': {d: 10.0 for d in days}, 'flow': {d: (100.0 * (d % 7), 50.0) for d in days}}
            P = {'flowDays': days}
            a = company_row(P, x, '1', '가', [])
            self.assertEqual((a['inst20Pct'], a['fill'] is None, a['series']['inst'][-1]), (0.1, False, 0.3))
            self.assertIsNone(company_row(P, dict(x, flow={d: (0.0, 0.0) for d in days}), '1', '가', [])['up'])      # 그대로면 방향을 적지 않는다
            del x['flow'][110]                          # 최근 20일 안에 하루가 빠졌다
            b = company_row(P, x, '1', '가', [])
            self.assertEqual((b['inst20Pct'], b['flow5Pct'] == a['flow5Pct'], b['fill'], b['series']['osc'][-1]), (None, True, None, None))      # 빠진 날을 0으로 보고 채움을 내지 않는다
            self.assertEqual([v is None for v in b['series']['inst']], [False] * 49 + [True] * 11)
            y = dict(x, flow={d: (100.0 * (d % 7), 50.0) for d in days if d > 40})              # 상장한 지 80일이면 채움까지, 20일이면 합계만 나온다
            self.assertIsNotNone(company_row(P, y, '1', '가', [])['fill'])
            y['flow'] = {d: (1.0, 50.0) for d in days[-20:]}
            self.assertEqual([company_row(P, y, '1', '가', [])[k] for k in ('fill', 'inst20Pct')], [None, 0.1])
            del x['flow'][120]                          # 기준일이 빠졌다
            c = company_row(P, x, '1', '가', [])
            self.assertEqual((c['inst20Pct'], c['flow5Pct'], c['fill'], c['up']), (None, None, None, None))

        def test_mood_numbers(self):
            rows = [(20260100 + 100 * i + d, c, c * 1.1) for i, c in enumerate((90.0, 100.0, 100.0, 100.0, 100.0, 100.0, 106.0)) for d in (10, 28)]
            g = month_gaps(rows, 202607)
            self.assertEqual((g['date'], g['open'], [r[0] for r in g['rows']]), ('2026-07-28', True, ['2026-06', '2026-07']))
            self.assertEqual(g['rows'][1][1:], [rnd(106 / 101.0 * 100 - 100)] * 2)          # 이번 달 값도 여섯 달 평균에 들어간다
            self.assertFalse(month_gaps(rows, 202608)['open'])
            self.assertIsNone(month_gaps(rows[:8], 202607))
            self.assertEqual(len(month_gaps(rows[:12], 202606)['rows']), 1)
            self.assertIsNone(month_gaps([r for r in rows if r[0] // 100 != 202603], 202607))      # 빠진 달이 있으면 여섯 달로 치지 않는다
            self.assertIsNone(month_gaps([r for r in rows if r[0] // 100 < 202607] + [(20260815, 1.0, 1.0)], 202608))      # 앞쪽에 온전한 여섯 달이 있어도 지난 값을 지금 값으로 내지 않는다
            late = [(20250100 + 10, 1.0, 1.0)] + rows
            self.assertEqual([r[0] for r in month_gaps(late, 202607)['rows']], ['2026-06', '2026-07'])      # 끊긴 달 앞은 버린다
            c = [100.0]
            for i in range(900):
                c.append(c[-1] * (1.01 if i % 2 else 1 / 1.01) ** (3 if i >= 880 else 1))
            v = vol_level(c, 20)
            self.assertTrue(2.9 < v['times'] < 3.1)
            self.assertIsNone(vol_level(c[:500], 20))
            self.assertEqual(fall_from_high([50.0, 100.0, 60.0, 80.0]), {'now': -20.0, 'worst': -40.0})
            self.assertEqual(fall_from_high([500.0] + [100.0] * 252), {'now': 0.0, 'worst': 0.0})      # 1년보다 오래된 고점은 보지 않는다

        def test_mood_videos(self):
            def item(i, title, badge='', kind='VIDEO'):
                return {'lockupViewModel': {'contentId': i, 'contentType': 'LOCKUP_CONTENT_TYPE_' + kind, 'badge': badge, 'metadata': {'lockupMetadataViewModel': {'title': {'content': title}, 'x': [{'content': '2일 전'}]}}}}
            j = {'a': [item('a' * 11, '공개 &lt;1&gt;'), item('b' * 11, '회원만 보는 것', '회원 전용'), {'lockupViewModel': {'contentId': 'c' * 11, 'contentType': 'LOCKUP_CONTENT_TYPE_VIDEO'}}, item('d' * 11, '묶음', kind='PLAYLIST'), item('"><script>1', '나쁜 번호'), item('가' * 11, '한글 번호'), item('e' * 11, '"둘"')]}
            p = '<script>var ytInitialData = ' + json.dumps(j) + ';</script>'
            self.assertEqual(channel_videos(p), [['a' * 11, '공개 <1>', '2일 전'], ['e' * 11, '"둘"', '2일 전']])
            self.assertEqual(channel_videos(p, 1), [['a' * 11, '공개 <1>', '2일 전']])
            for bad in (None, '', '<html>', '<script>var ytInitialData = {oops};</script>'):
                self.assertEqual(channel_videos(bad), [])

        def test_mood_keeps_old_videos(self):
            class C:
                def pmap(self, fn, items, *a):
                    return [fn(i) for i in items]

                def fetch_json(self, *a, **k):
                    return None

                def fetch(self, *a, **k):
                    return None
            n = 150
            P = {'cal': list(range(n)), 'flowDate': n - 1, 'calc': [{'idx': [100.0 + i for i in range(n)]}, {'idx': [500.0 - i for i in range(n)]}], 'bench': {'KOSPI': {'closes': [100.0] * n}}}
            old = {'mood': {'videos': {'at': '2026-12-31', 'rows': [['a' * 11, '가', None]]}}}
            m = mood_view(C(), P, old)
            self.assertEqual((m['videos'], m['months'], m['vol'], m['fall']['now']), (old['mood']['videos'], {'TIP': None, 'QQQ': None}, {'KOSPI': None, 'QQQ': None}, 0.0))
            self.assertEqual(m['breadth'][0], {'n': 10, 'now': 50.0, 'before': 50.0})
            self.assertIsNone(mood_view(C(), P, None)['videos'])

        def test_board_bars(self):
            j = {'chart': {'result': [{'timestamp': [1798416000, 1798502400, 1798588800], 'indicators': {'quote': [{'open': [10, 11, 12], 'high': [12, 12, 11], 'low': [9, 10, 12], 'close': [11, 12, 12.5], 'volume': [5, 0, 7]}]}}]}}
            d = [ymd(datetime(1970, 1, 1) + timedelta(seconds=t, hours=9)) for t in j['chart']['result'][0]['timestamp']]
            self.assertEqual(parse_ohlc(j, d[0]), {d[0]: (10.0, 12.0, 9.0, 11.0, 5.0), d[2]: (12.0, 12.5, 11.0, 12.5, 7.0)})      # 거래가 없던 날은 버리고, 고가·저가는 종가를 품게 한다
            self.assertEqual((list(parse_ohlc(j, d[1])), parse_ohlc(None, 0), parse_ohlc({'chart': {'result': [{}]}}, 0)), ([d[2]], {}, {}))
            cal = [1, 2, 3, 4]
            s = {'uc': [100.0, 101.0, 102.0, 110.0], 'oh': {1: (1, 1, 1, 100.0, 9.0), 2: (1, 1, 1, 103.0, 9.0), 4: (104.0, 108.0, 103.0, 107.0, 2.0)}, 'halt': False, 'val': 0.00000011 * 50, 'quote': 110.0}
            b = board_bars(s, cal, False)
            self.assertEqual(b, [(1, 1, 1, 100.0, 9.0), None, None, None])                     # 쓰고 있는 종가와 1% 넘게 다르면 버린다
            q = (105.0, 111.0, 104.0, 110.5, 3.0)
            self.assertEqual(board_bars(dict(s, now=q), cal, 'live')[-1], q)                   # 장중에는 실시간 한 묶음을 그대로 쓴다
            self.assertEqual(board_bars(s, cal, 'live')[-1], s['oh'][4])                       # 실시간을 못 받으면 야후의 한 묶음. 어림한 거래량은 쓰지 않는다
            self.assertIsNone(board_bars(dict(s, oh={}), cal, 'live')[-1])
            self.assertIsNone(board_bars(dict(s, now=q, halt=True), cal, 'live')[-1])
            self.assertEqual(board_bars(dict(s, now=q), cal, 'done')[-1], (105.0, 111.0, 104.0, 110.0, 3.0))      # 막 끝난 날: 야후가 1% 넘게 다르면 실시간 값에 정규장 종가를 쓴다
            self.assertEqual(board_bars(dict(s, now=q, uc=[100.0, 101.0, 102.0, 107.5]), cal, 'done')[-1], s['oh'][4])      # 야후 일봉이 맞으면 그것을 쓴다
            self.assertIsNone(board_bars(dict(s, now=q), cal, None)[-1])                       # 확정된 뒤에는 실시간을 쓰지 않는다
            x = {'day': '2027-01-04', 'px': 110.0, 'vol': 7.0, 'halt': False, 'ohl': [105.0, 109.0, 104.0]}
            self.assertEqual(quote_bar(x, '2027-01-04'), (105.0, 110.0, 104.0, 110.0, 7.0))
            self.assertEqual(quote_bar(dict(x, ohl=[0.0, None, None]), '2027-01-04'), (None, 110.0, 110.0, 110.0, 7.0))
            self.assertEqual([quote_bar(y, '2027-01-04') for y in (dict(x, day='2026-12-30'), dict(x, vol=0.0), dict(x, halt=True))], [None] * 3)

        def test_board_lists(self):
            def bars(*last, n=24, v=1e6):
                return [(10000.0, 10000.0, 10000.0, 10000.0, v)] * (n - len(last)) + list(last)
            B = {'up': bars((10000.0, 12900.0, 10000.0, 12900.0, 1e6)), 'touch': bars((10000.0, 13000.0, 10000.0, 12800.0, 1e6)), 'big': bars((10000.0, 10000.0, 9900.0, 9900.0, 1e7)),
                 'split': bars((20000.0, 20000.0, 20000.0, 20000.0, 2e7)), 'gone': bars(None)}
            x = board_lists(B, 23)
            self.assertEqual((x['limit'], x['touch'], x['vol'], x['dry']), (['up'], ['touch'], ['big'], {}))      # 하루 30.5%를 넘게 뛴 값은 권리락 등으로 보고 뺀다
            day = lambda c, v, o=None: (o or c, max(c, o or c), min(c, o or c), c, v)
            kind = lambda *a: dry_kind(bars(*a), 23)
            self.assertEqual(kind(day(10500.0, 2e6), day(10450.0, 6e5, 10550.0)), 'pre')           # 전날 2배로 늘었다가 30%로 줄고 음봉, 등락 -0.5%
            self.assertEqual(kind(day(11000.0, 2e6), (None, 11000.0, 11000.0, 11000.0, 5e5)), None)      # 시가를 모르면 전조인지 가릴 수 없다
            self.assertEqual(kind(day(10500.0, 2e6), day(10450.0, 6e5, 10400.0)), 'rest')          # 양봉이면 전조가 아니다
            self.assertEqual(kind(day(10500.0, 1.9e6), day(10450.0, 5e5, 10550.0)), 'rest')        # 전날 거래량이 2배에 못 미친다
            self.assertEqual(kind(day(11000.0, 2e6), day(11200.0, 6e5)), 'hold')
            self.assertEqual(kind(day(11000.0, 2e6), day(10800.0, 6e5)), 'fall')
            self.assertEqual([kind(day(10000.0, 2e6), day(c, 5e5, 10200.0)) for c in (9900.0, 10100.0, 9890.0, 10110.0)], ['pre', 'pre', 'rest', 'rest'])      # 꼭 -1%와 +1%도 전조다
            self.assertEqual([kind(day(11000.0, 2e6), day(c, 5e5)) for c in (10890.0, 10880.0)], ['hold', 'fall'])      # 꼭 -1%는 유지다
            self.assertEqual(kind(day(11000.0, 2e6), day(11200.0, 6.1e5)), None)                   # 30%를 넘으면 급감이 아니다
            self.assertEqual(dry_kind(bars(day(11000.0, 4e5), day(11200.0, 1e5)), 23), None)       # 전 거래일 거래대금 50억 미만
            self.assertEqual(dry_kind(bars(None, day(11000.0, 2e6), day(11200.0, 6e5)), 23), None)
            self.assertEqual(dry_kind([day(10000.0, 1e6), day(10500.0, 2e6), day(10450.0, 6e5, 10550.0)], 2), 'rest')      # 20일 이력이 없으면 전조를 따지지 않는다

        def test_board_close(self):
            cal = list(range(1, BOARD_BARS + 1))
            b = [(10000.0, 10000.0, 10000.0, 10000.0, 1e6)] * BOARD_BARS
            i = BOARD_BARS - 1

            def go(inst, **k):
                f = {cal[i - 5 + n]: (0.0, v) for n, v in enumerate(inst) if v is not None}
                return close_pass({'flow': f}, k.get('b', b), i, cal)
            self.assertTrue(go([-5, -5, 1, 6, 6, -999]))                        # 당일(-999) 수급은 보지 않는다
            self.assertFalse(go([-5, -5, -5, 6, 6]))                            # 5일 합계가 플러스가 아니다
            self.assertFalse(go([9, 9, 9, 0, 6]))                               # 이틀 연속이 아니다
            self.assertFalse(go([9, None, 9, 6, 6]))                            # 빠진 날이 있으면 판단하지 않는다
            self.assertFalse(go([9] * 5, b=b[:-1] + [(10000.0, 10000.0, 10000.0, 10000.0, 9e5)]))       # 거래대금 90억
            self.assertFalse(go([9] * 5, b=b[:-1] + [(10000.0, 13000.0, 10000.0, 13000.0, 1e6)]))       # 상한가
            self.assertEqual(inst_run({1: (0, 5), 2: (0, 5), 4: (0, 1), 5: (0, 2)}, [1, 2, 3, 4, 5]), 2)
            self.assertEqual(inst_run({5: (9, -1)}, [5]), 0)

        def test_board_money(self):
            days = list(range(1, 13))
            st = lambda c, f, cap=2000.0: {'code': c, 'cap': cap, 'shares': 100.0, 'last': 1e8, 'flow': dict(zip(days, [(x, 0.0) for x in f])), 'closeBy': {d: 1e8 for d in days}}
            a = st('A', [0] * 4 + [-1, -1, -1, -1, -1, 2, 2, 9])
            b = st('B', [1.0] * 12)
            c = st('C', [0] * 4 + [-1, -1, -1, -1, -1, 2, 2, 9], 900.0)
            d = st('D', [-1.0] * 12)
            P = {'flowDays': days, 'calc': [{'id': 's', 'fm': [a]}, {'id': 't', 'fm': []}]}
            m = board_money(P, [a, b, c, d])
            self.assertEqual(m['turn'], [['A', 11.0, 16.0, 2]])      # 5일 합계가 사흘 전까지 마이너스였다가 어제 플러스가 되어 이틀째다
            self.assertEqual(m['counts'], {'in': 0, 'out': 0, 'plus': 2, 'total': 3})
            self.assertEqual(m['ind'], [['s', 11.0, 16.0]])
            del a['flow'][6]                                         # 하루가 빠진 기업은 두 기간 모두에서 뺀다
            P['calc'] = [{'id': 's', 'fm': [a, b]}, {'id': 'u', 'fm': [a, a, b]}]
            self.assertEqual(board_money(P, [a, b, c, d])['ind'], [['s', 5.0, 0.0]])
            self.assertEqual(board_money(dict(P, stop={'B'}), [b])['counts']['total'], 0)
            self.assertEqual(board_money(dict(P, stop={'B'}), [a, b])['ind'], [])              # 거래가 멈춘 기업은 업종 수급에서도 뺀다

        def test_board_view(self):
            n = BOARD_BARS
            cal = [ymd(datetime(2026, 9, 1) + timedelta(days=i)) for i in range(n + 5)]

            def st(c, last, f=1.0, cap=2000.0, sh=1e7):
                px = [10000.0] * (n + 5 - len(last)) + [x[3] for x in last]
                oh = {d: (10000.0, 10000.0, 10000.0, 10000.0, 2e6) for d in cal}
                oh.update({d: x for d, x in zip(cal[-len(last):], last)})
                return {'code': c, 'name': c, 'indId': '1', 'cap': cap, 'shares': sh, 'uc': px, 'oh': oh, 'halt': False, 'val': 100.0, 'quote': px[-1], 'last': px[-1], 'flow': {d: (f, f) for d in cal}, 'closeBy': dict(zip(cal, px))}
            uni = [st('A', [(10000.0, 13000.0, 10000.0, 13000.0, 2e6), (14000.0, 14000.0, 12000.0, 12350.0, 2e6)]), st('B', [(10000.0, 10000.0, 10000.0, 10000.0, 2e6)]), st('C', [(10000.0, 10000.0, 10000.0, 10000.0, 2e6)], -1.0), st('D', [(10000.0, 10000.0, 10000.0, 10000.0, 2e6)])]

            class C:
                warn = staticmethod(lambda m: None)
                pmap = staticmethod(lambda fn, items, *a: [fn(x) for x in items])
            P = {'cal': cal, 'flowDays': cal, 'calc': [], 'todayFlowOk': True, 'bars': {s['code']: board_bars(s, cal, False) for s in uni}}
            g = globals()
            keep = g['load_financials'], g['now_kst']
            g['load_financials'] = lambda ctx, s, sec: {'ok': s['code'] != 'D'}
            try:
                x = board_view(C(), P, [{'id': '1', 'name': '은행'}], uni, {'B': [{'level': 'info', 'label': '투자주의'}]}, False)
                g['now_kst'] = lambda: datetime(2026, 11, 4, 9, 37)
                y = board_view(C(), P, [{'id': '1', 'name': '은행'}], uni, {'B': [{'level': 'block', 'label': '투자경고'}]}, True)
                g['now_kst'] = lambda: datetime(2026, 11, 4, 14, 47)
                z = board_view(C(), P, [{'id': '1', 'name': '은행'}], uni, {}, True)
                g['now_kst'] = keep[1]
                E = st('E', [(10000.0, 13000.0, 10000.0, 13000.0, 2e6), (13000.0, 16900.0, 13000.0, 16900.0, 2e6)], sh=3.5e6)      # 그제 350억, 어제 455억, 오늘 592억
                H = dict(st('H', [(10000.0, 10000.0, 10000.0, 10000.0, 2e6)]), halt=True)
                G = st('G', [(10000.0, 13000.0, 10000.0, 13000.0, 2e6), (14000.0, 14000.0, 14000.0, 14000.0, 2e6)])
                v = uni + [E, H, G]
                Q = dict(P, bars={s['code']: board_bars(s, cal, False) for s in v})
                Q['bars']['H'], Q['stop'] = Q['bars']['B'], {'H'}
                Q['bars']['G'] = Q['bars']['G'][:-1] + [(14000.0, 20000.0, 14000.0, 20000.0, 2e6)]      # 시가는 맞고 종가가 하루 제한폭을 넘는 오염된 값
                w = board_view(C(), Q, [{'id': '1', 'name': '은행'}], v, {}, False)
            finally:
                g['load_financials'], g['now_kst'] = keep
            self.assertEqual((x['day'], x['gapDay'], x['gapFrom'], x['flowDay'], x['open']), (dash(cal[-1]), dash(cal[-1]), dash(cal[-2]), dash(cal[-2]), False))
            self.assertEqual((sorted(x['close']), x['limit']), (['A', 'B'], []))                       # C는 기관 순매도, D는 재무 미달
            self.assertEqual(x['past'][0], [dash(cal[-1]), []])
            self.assertEqual((z['past'][0], y['past'][0]), ([dash(cal[-2]), [['A', 7.7, None]]],) * 2)      # 장중에는 다음 날 종가를 비우고, 오늘 상한가를 지난 상한가에 넣지 않는다
            self.assertEqual((w['limit'], [c[0] for c in w['past'][1][1]]), (['E'], ['A', 'G']))      # E는 어제 500억원에 못 미쳐 어제 목록에 없다
            self.assertNotIn('H', w['close'])                                                         # 거래가 멈춘 기업은 지금 목록에서 빼고
            self.assertIn('H', [r[0] for r in w['gap']['rows']])                                      # 아침 갭에는 남긴다
            self.assertEqual(w['gap']['close'], [0.0, 2, 2])                                          # 어제 후보는 B와 H. A·E·G는 상한가, C는 기관 순매도, D는 재무 미달
            self.assertIn(['G', ['limit'], 7.7, None], w['gap']['rows'])                              # 종가가 이상해도 시가는 남는다
            self.assertIn('G', w['facts'])
            self.assertEqual(x['past'][1], [dash(cal[-2]), [['A', 7.7, -5.0]]])                        # 상한가 다음 날 시가와 종가
            self.assertEqual(x['gap']['market'], rnd((14000 / 13000 - 1) * 100 / 4))
            self.assertEqual(x['gap']['rows'][0], ['A', ['limit'], 7.7, -5.0])
            self.assertEqual(x['rec'][0][:3], [dash(cal[-2]), x['gap']['market'], [7.69, 1]])
            self.assertEqual(len(x['rec']), REC_DAYS)
            f = dict(zip(x['cols'], x['facts']['B']))
            self.assertEqual((f['r'], f['val'], f['vol'], f['vx'], f['gap'], f['gapUp'], f['gapN']), (0.0, 200, 200, 100, 0.0, 0, GAP_LOOK))
            self.assertEqual(f['run'], n + 4)
            self.assertEqual((y['day'], y['limit'], y['close']), (dash(cal[-2]), ['A'], []))           # 아침에는 전 거래일 목록. 투자경고는 뺀다
            self.assertEqual((z['day'], z['open'], sorted(z['close'])), (dash(cal[-1]), True, ['A', 'B']))      # 마감 무렵에는 오늘 목록

        def test_flow_features(self):
            days = list(range(20260301, 20260331)) + list(range(20260401, 20260431)) + list(range(20260501, 20260531)) + list(range(20260601, 20260641))      # 130일
            f = {d: (1000.0 * math.sin(i / 5.0), 300.0 * math.cos(i / 3.0)) for i, d in enumerate(days)}
            run = lambda flow, **k: flow_features(days, flow, k.pop('shares', 1e6), 25, **k)
            q = run(f)
            use = days[-120:]                                            # 131일째보다 앞은 쓰지 않는다
            a = [sum(f[d]) / 1e6 * 100 for d in use]
            o = flow_oscillator(a)[2]
            c = classify_osc(o, a, 25)
            self.assertEqual((q['why'], q['n'], q['fill'], q['pct'], q['p3'], q['st']), (None, 120, int(round(c['pct'])), rnd(c['pct'], 1), rnd(c['pct3'], 1), FLOW_ST[c['status']]))
            self.assertEqual((q['up'], q['run'], q['runI'], len(q['osc']), q['max']), (int(o[-1] > o[-2]), streak(a[-20:]), streak([f[d][1] for d in use[-20:]]), 60, rnd(max(map(abs, o[-60:])), 5)))
            self.assertEqual((q['f5'], q['i20']), (rnd(sum(f[d][0] for d in days[-5:]) / 1e4, 3) + 0.0, rnd(sum(f[d][1] for d in days[-20:]) / 1e4, 3) + 0.0))
            self.assertEqual(q['show'], o[-60:])
            # 빠진 날을 0으로 채우지 않는다: 그 뒤로 이어진 날만 쓴다
            self.assertEqual(run({d: v for d, v in f.items() if d != days[-100]})['n'], 99)
            g = run({d: v for d, v in f.items() if d != days[-81]})
            self.assertEqual((g['why'], g['n'], g['osc'].count('.'), g['osc'][:39]), (None, 80, 39, '.' * 39))                   # 80일이면 끝의 21칸만 그린다
            self.assertEqual(run({d: f[d] for d in days[-119:]})['osc'].count('.'), 0)
            self.assertEqual(run({d: v for d, v in f.items() if d != days[-80]})['why'], ['gap', 79])
            self.assertEqual(run({d: f[d] for d in days[-79:]})['why'], ['short', 79])
            self.assertEqual(run({d: f[d] for d in days[:-1]})['why'], ['date', dash(days[-2])])
            x = run({d: f[d] for d in days[-60:]}, error=True)
            self.assertEqual((x['why'], x['st'], x['osc'], x['f5'] is None), (['fetch'], None, None, False))                     # 한 쪽만 받은 것을 신규 상장으로 적지 않는다
            self.assertEqual([run({})['why'], run({}, error=True)['why'], run(f, shares=0)['why'], run(None)['why']], [['nodata'], ['fetch'], ['nodata'], ['nodata']])
            self.assertEqual([run(f, stopped=True)['why'], run({}, stopped=True, error=True)['why'], run(f, stopped=True, shares=0)['why']], [['halt']] * 3)      # 거래정지가 맨 앞이다
            h = run({d: v for d, v in f.items() if d != days[-3]})
            self.assertEqual((h['f5'], h['f20'], h['run'], h['why']), (None, None, None, ['gap', 2]))
            self.assertIsNone(run({d: (5.0, -5.0) for d in days})['up'])
            self.assertEqual(run({d: (5.0, -5.0) for d in days})['osc'], '3' * 60)

        def test_flow_runs_without_line(self):
            """20일이 이어졌으면 오실레이터를 내지 못하는 기업도 연속 일수를 낸다. 19일이면 비운다."""
            days = list(range(1, 131))
            f = {d: (-5.0 if d > 127 else 5.0, 2.0) for d in days}
            for n in (19, 20, 59, 60, 79, 80):
                q = flow_features(days, {d: f[d] for d in days[-n:]}, 1e6, 25)
                self.assertEqual((q['why'], q['runF'], q['runI'], q['run']), (['short', n] if n < 80 else None,) + ((None,) * 3 if n < 20 else (-3, 20, -3)))
            g = flow_features(days, {d: v for d, v in f.items() if d != 100}, 1e6, 25)
            self.assertEqual((g['why'], g['runF']), (['gap', 30], -3))
            self.assertEqual(flow_features(days, f, 1e6, 25, stopped=True)['why'], ['halt'])

        def test_flow_states(self):
            days = list(range(1, 121))

            def st(tail):
                v = [(10.0, 10.0)] * (120 - len(tail)) + [(x / 2, x / 2) for x in tail]
                q = flow_features(days, dict(zip(days, v)), 1e6, 25)
                return q['st'], q['rsn'], q['flip']
            self.assertEqual(st([-100.0] * 8), (2, 4, 0))                                     # 계속 팔기만 한다
            self.assertEqual(st([-100.0] * 8 + [200.0]), (3, 3, 1))                           # 돌아서면서 순매수로 바뀌었다
            self.assertEqual(st([-100.0] * 12 + [-10.0])[:2], (3, 1))                         # 덜 팔기만 해도 오실레이터는 오른다
            self.assertEqual(st([100.0] * 8)[:2], (0, 6))
            self.assertEqual(FLOW_COLS[3], 'st')

        def test_osc_text(self):
            mx, t = osc_text([None, 1.0, -1.0, 0.0, 1e-9, -1e-9, 0.5])
            self.assertEqual((mx, len(t), t[:53], t[-7:]), (1.0, 60, '.' * 53, '.wA342' + OSC_CHARS[29 + 14]))      # 0이 아닌 값은 0으로 뭉개지 않는다
            self.assertEqual((len(OSC_CHARS), len(set(OSC_CHARS)), OSC_CHARS[29], OSC_MISS in OSC_CHARS), (59, 59, '3', False))
            self.assertEqual(json.dumps(OSC_CHARS + OSC_MISS), '"{}"'.format(OSC_CHARS + OSC_MISS))
            self.assertFalse(set('"\\<>&\'` ') & set(OSC_CHARS + OSC_MISS))
            self.assertEqual(osc_text([0.0] * 60), (0.0, '3' * 60))
            for sign in (1, -1):      # 최댓값이 반올림으로 0이 되면 되돌릴 때 부호가 사라진다
                self.assertEqual(osc_text([0.0] * 59 + [sign * 1e-7]), (0.00001, '3' * 59 + OSC_CHARS[29 + 29 * sign]))
            v = [math.sin(i) * 0.037 for i in range(1, 61)]
            m, s = osc_text(v)
            back = [(OSC_CHARS.index(ch) - 29) / 29 * m for ch in s]
            self.assertTrue(all(abs(x - y) <= m / 29 and x * y > 0 for x, y in zip(v, back)))

        def test_load_flows(self):
            every = [ymd(datetime(2026, 1, 1) + timedelta(days=i)) for i in range(400)]

            class C:
                def __init__(self, give):
                    self.give, self.urls = give, []

                def fetch_json(self, u, label='', left=None):
                    self.urls.append(u)
                    cur = int(u.split('bizdate=')[1]) if 'bizdate' in u else 99999999
                    return self.give(cur, len(self.urls))
            row = lambda d: {'bizdate': str(d), 'foreignerPureBuyQuant': '+1,000', 'organPureBuyQuant': '-20'}
            page = lambda days: lambda cur, n: [row(d) for d in reversed([d for d in days if d < cur][-60:])]
            s, c = {'code': 'A', 'name': 'A'}, C(page(every[:201]))
            load_flows(c, s, 2, False, every[200])                       # 장중: 확정되지 않은 오늘(every[200])을 건너뛰고 120일을 채운다
            self.assertEqual((len(s['flow']), max(s['flow']), s['flowPages'], s['flowFail']), (120, every[199], 2, False))
            self.assertEqual([u.split('&bizdate=')[1] for u in c.urls], [str(every[200]), str(every[140])])
            s, c = {'code': 'A', 'name': 'A'}, C(page(every[:201]))
            load_flows(c, s, 1, True, every[200])
            self.assertEqual((max(s['flow']), 'bizdate' in c.urls[0], s['flow'][every[200]]), (every[200], False, (1000.0, -20.0)))
            # 짧은 이력은 한 번만 묻는다
            s, c = {'code': 'A', 'name': 'A'}, C(page(every[:41]))
            load_flows(c, s, 1, False, every[200])
            load_flows(c, s, 2, False, every[200])
            self.assertEqual((len(s['flow']), len(c.urls), s['flowPages'], s['flowExhausted'], s['flowAsk']), (41, 1, 1, True, 1))
            # 목록이 아닌 응답은 실패로 남고, 다시 받으면 풀린다
            for junk in ({}, None, {'error': 1}, [{'x': 1}]):
                s, c = {'code': 'A', 'name': 'A'}, C(lambda cur, n, j=junk: j)
                load_flows(c, s, 2, False, every[200])
                self.assertEqual((s['flowFail'], s['flowPages'], len(c.urls), s['flow']), (True, 0, 1, {}))
                c.give = page(every[:201])
                load_flows(c, s, 2, False, every[200])
                self.assertEqual((s['flowFail'], s['flowPages'], len(s['flow'])), (False, 2, 120))
            s, c = {'code': 'A', 'name': 'A'}, C(lambda cur, n: page(every[:201])(cur, n) if n == 1 else None)
            load_flows(c, s, 2, False, every[200])
            self.assertEqual((s['flowFail'], s['flowPages'], len(s['flow'])), (True, 1, 60))
            # 같은 쪽만 되풀이해 주면 멈춘다
            s, c = {'code': 'A', 'name': 'A'}, C(lambda cur, n: [row(d) for d in every[100:160]])
            load_flows(c, s, 5, False, every[200])
            self.assertEqual((len(c.urls), s['flowExhausted'], len(s['flow'])), (2, True, 60))
            s, c = {'code': 'A', 'name': 'A'}, C(lambda cur, n: [])
            load_flows(c, s, 2, False, every[200])
            self.assertEqual((s['flowFail'], s['flow'], len(c.urls)), (False, {}, 1))      # 기록이 없는 것은 실패가 아니다
            # 값이 빈 날이 쪽의 끝에 있어도 다음 쪽은 원본의 가장 이른 날짜부터 묻는다
            s, c = {'code': 'A', 'name': 'A'}, C(lambda cur, n: [dict(x, organPureBuyQuant=None) if x['bizdate'] == str(every[140]) else x for x in page(every[:201])(cur, n)])
            load_flows(c, s, 2, False, every[200])
            self.assertEqual((c.urls[1].split('&bizdate=')[1], every[140] in s['flow'], len(s['flow'])), (str(every[140]), False, 119))

            # 둘째 쪽이 깨졌으면 세지 않고 자리도 옮기지 않는다. 다시 물으면 그 자리부터 이어 받는다
            for spoil in (lambda v: [{'bizdate': x['bizdate']} for x in v], lambda v: [dict(v[0], bizdate='20260231')] + v[1:], lambda v: v[:-1] + [dict(v[-1], organPureBuyQuant='많이')]):
                s, c = {'code': 'A', 'name': 'A'}, C(lambda cur, n, f=spoil: f(page(every[:201])(cur, n)) if n == 2 else page(every[:201])(cur, n))
                load_flows(c, s, 2, False, every[200])
                self.assertEqual((s['flowFail'], s['flowPages'], s['flowCursor'], len(s['flow'])), (True, 1, every[140], 60))
                load_flows(c, s, 2, False, every[200])
                self.assertEqual((s['flowFail'], s['flowPages'], len(s['flow']), c.urls[1] == c.urls[2]), (False, 2, 120, True))
            # 쉼표 자리가 틀린 수량은 첫 쪽이든 둘째 쪽이든 그 쪽을 통째로 실패로 남기고 자리를 옮기지 않는다
            for done in (0, 1):
                for v in ('1,2', '1,,234', '1,'):
                    s, c = {'code': 'A', 'name': 'A'}, C(page(every[:201]))
                    if done:
                        load_flows(c, s, 1, False, every[200])
                    at, c.give = s.get('flowCursor'), lambda cur, n, v=v: [dict(x, foreignerPureBuyQuant=v) if i == 7 else x for i, x in enumerate(page(every[:201])(cur, n))]
                    load_flows(c, s, done + 1, False, every[200])
                    self.assertEqual((s['flowFail'], s['flowPages'], s.get('flowCursor'), len(s['flow'])), (True, done, at, 60 * done), v)
            # 첫 쪽을 받는 사이에 시간이 다 되면 둘째 쪽은 묻지 않고 실패로 남긴다
            s, c = {'code': 'A', 'name': 'A'}, C(page(every[:201]))
            load_flows(c, s, 2, False, every[200], lambda: 1 - len(c.urls))
            self.assertEqual((s['flowFail'], s['flowPages'], len(c.urls)), (True, 1, 1))

        def test_flow_page(self):
            ok, day = {'bizdate': '20261230', 'foreignerPureBuyQuant': '+1,000', 'organPureBuyQuant': '-20'}, 20270102
            self.assertEqual((flow_page([ok], day), flow_page([], day)), ({20261230: (1000.0, -20.0)}, {}))
            self.assertEqual([flow_page([dict(ok, organPureBuyQuant=x)], day) for x in (None, '', ' - ')], [{20261230: (1000.0, None)}] * 3)      # 빈 수량은 0이 아니라 모르는 값이다
            for bad in (dict(ok, bizdate='20260231'), dict(ok, bizdate='20270103'), dict(ok, bizdate='2026-12-30'), dict(ok, bizdate=None), {'bizdate': '20261230'}, {k: v for k, v in ok.items() if k != 'organPureBuyQuant'},
                        dict(ok, organPureBuyQuant='많이'), dict(ok, organPureBuyQuant=True), dict(ok, organPureBuyQuant=[1]), 'x', None):
                self.assertIsNone(flow_page([ok, bad], day), bad)
            self.assertEqual([flow_page(x, day) for x in (None, {}, 'x', 3, {'error': 1})], [None] * 5)
            for x, want in (('0', 0), ('1234', 1234), ('-1,234', -1234), ('+12,345,678', 12345678), ('999', 999), ('1,234.5', 1234.5), (-20, -20), (3.5, 3.5)):
                self.assertEqual(flow_page([dict(ok, organPureBuyQuant=x)], day), {20261230: (1000.0, float(want))}, x)
            for x in ('1,2', '1,,234', '1,', ',123', '1234,567', '12,34', '0,123', '1,234,5', '1,2345', '1.', '.5', '1,234.', '--1', '+-1', '1 234', '1e3', '１２', 'nan', '-,'):
                self.assertIsNone(flow_page([ok, dict(ok, bizdate='20261229', organPureBuyQuant=x)], day), x)

        def test_fetch_deadline(self):
            """남은 시간이 다음 시도까지의 쉼보다 짧으면 다시 묻지 않는다."""
            for room, tries in ((0.5, 1), (None, 3)):
                ctx, n = Ctx(), []

                def read(*a):
                    n.append(a[-1])
                    raise OSError('막힘')
                ctx.read, keep = read, time.sleep
                time.sleep = lambda x: None
                try:
                    self.assertIsNone(ctx.fetch('https://example.invalid/a', left=None if room is None else lambda: room))
                finally:
                    time.sleep = keep
                self.assertEqual((len(n), n[0]), (tries, 15 if room is None else 1.0))
            # 쉼이 예정보다 길어져 깨어 보니 시간이 지났으면 다음 읽기를 시작하지 않는다
            for late, tries in ((0.02, 1), (0.0, 2)):
                ctx, n, now = Ctx(), [], [0.0]

                def read(*a):
                    n.append(now[0])
                    raise OSError('막힘')
                ctx.read, keep = read, time.sleep
                time.sleep = lambda x: now.__setitem__(0, now[0] + x + late)
                try:
                    self.assertIsNone(ctx.fetch('https://example.invalid/a', left=lambda: 0.61 - now[0]))
                finally:
                    time.sleep = keep
                self.assertEqual(len(n), tries)
                self.assertTrue(all(t < 0.61 for t in n))

        def flow_world(self, n=40):
            """모든 기업 수급을 시험할 작은 시장: (ctx, P, 기업, 시장 표)."""
            cal = [ymd(datetime(2026, 7, 1) + timedelta(days=i)) for i in range(130)]
            code = '{:05d}0'.format

            class C:
                row, asked, bad = {}, [], set()
                lock = threading.Lock()

                def fetch_json(self, u, label='', left=None):
                    c, cur = u.split('/stock/')[1][:6], int(u.split('bizdate=')[1])
                    with self.lock:
                        self.asked.append(c)
                        if c in self.bad:
                            self.row[urllib.parse.urlsplit(u).netloc] = self.row.get(urllib.parse.urlsplit(u).netloc, 0) + 1
                            return None
                        self.row = {}
                    return [{'bizdate': str(d), 'foreignerPureBuyQuant': (d * int(c[:5]) % 97) - 48, 'organPureBuyQuant': d * 7 % 31 - 15} for d in reversed([x for x in cal if x < cur and (c != code(3) or x >= cal[90])][-60:])]

                def pmap(self, fn, items, *a):
                    return [fn(x) for x in items]
            uni = [{'code': code(i), 'name': 'n', 'cap': 1000.0 - i, 'shares': 1e4, 'halt': i == 1, 'uc': [100.0] * 129 + [120.0]} for i in range(n)]
            P = {'cal': cal, 'flowDays': cal[:-1], 'flowDate': cal[-2], 'today': cal[-1], 'todayFlowOk': False, 'osc_pct': 25.0, 'stop': {code(2)}}
            C.row, C.asked, C.bad = {}, [], set()
            return C(), P, uni, {'universe': {'cols': UNI_COLS, 'rows': [[s['code']] + [None] * 14 for s in uni]}}

        def test_flow_all(self):
            c, P, uni, m = self.flow_world()
            one = flow_all(c, P, uni, m)
            codes = [s['code'] for s in uni]
            self.assertIsNone(flow_problem(one, codes))
            self.assertEqual((one['rows'][codes[1]], one['rows'][codes[2]], one['rows'][codes[3]]), (['halt'], ['halt'], ['short', 39]))      # 업종 목록 뒤에 멈춘 기업도 정지로 적는다
            self.assertEqual((one['asked'], one['missed'], one['reused'], codes[1] in c.asked), (37 * 2 + 1, 0, 0, False))
            self.assertEqual(flow_counts(one)['byWhy'], {'halt': 2, 'short': 1})
            k = dict(zip(FLOW_COLS, one['rows'][codes[5]]))
            self.assertEqual((k['m120'], m['universe']['rows'][5][-2:]), (0, [flow_pct(P['flowDays'], uni[5]['flow'], 1e4, n) for n in (5, 20)]))      # 확정일 종가로 재므로 오늘 오른 것은 들어가지 않는다
            self.assertEqual([m['universe']['rows'][i][-1] is None for i in (1, 3)], [True, False])      # 이력이 짧아도 20일 합계는 낸다
            # 같은 기준일이면 이어 쓴다. 이유만 있던 기업은 다시 묻는다
            old = json.loads(dump_json({'flow': public_flow_all(one, codes), 'market': m}))
            c, P, uni, m2 = self.flow_world()
            load_flows(c, uni[6], 1, False, P['today'])
            c.asked.clear()
            two = flow_all(c, P, uni, m2, old)
            self.assertEqual((two['rows'], m2['universe']), (one['rows'], m['universe']))
            self.assertEqual((two['reused'], two['asked'], set(c.asked)), (37, 1, {codes[3]}))
            # 그 사이 값이 고쳐졌거나 기준일·기준이 바뀌었으면 새로 센다
            c, P, uni, m2 = self.flow_world()
            load_flows(c, uni[6], 1, False, P['today'])
            uni[6]['flow'][P['flowDate']] = (999.0, 0.0)
            self.assertEqual(flow_all(c, P, uni, m2, old)['reused'], 36)
            for change in ({'osc_pct': 20.0}, {'flowDate': P['cal'][-3], 'flowDays': P['cal'][:-2]}):
                c, P, uni, m2 = self.flow_world()
                self.assertEqual(flow_all(c, dict(P, **change), uni, m2, old)['reused'], 0)
            broken = json.loads(dump_json(old))
            broken['flow']['rows'][codes[7]][0] = 400
            c, P, uni, m2 = self.flow_world()
            self.assertEqual(flow_all(c, P, uni, m2, broken)['reused'], 36)                       # 깨진 줄은 이어 쓰지 않는다

        def test_flow_reuse_conflicts(self):
            """직전 줄과 이번에 받은 자료가 조금이라도 어긋나면 이어 쓰지 않고 끝까지 받아 다시 센다."""
            c, P, uni, m = self.flow_world()
            one = flow_all(c, P, uni, m)
            k, day = uni[6]['code'], P['flowDays']
            old = json.loads(dump_json({'flow': one, 'market': m}))

            def go(change=None, prev=old, page=True, **kw):
                """(다시 낸 줄, 처음부터 다시 낸 줄, 이어 쓴 곳, 이 기업을 물은 횟수, 시장 표의 5일·20일)"""
                out = []
                for o in (prev, None):
                    c, P, uni, m2 = self.flow_world()
                    if page:
                        load_flows(c, uni[6], 1, False, P['today'])
                    if change:
                        change(uni[6])
                    c.asked.clear()
                    f = flow_all(c, P, uni, m2, o, **(kw if o else {}))
                    out.append((f['rows'][k], m2['universe']['rows'][6][-2:], f['reused'], c.asked.count(k)))
                self.assertEqual(out[0][:2], out[1][:2])      # 이어 썼든 아니든 처음부터 낸 것과 같다
                return (out[0][0],) + out[0][2:]
            self.assertEqual(go(), (one['rows'][k], 37, 0))
            r, n, q = go(lambda s: s['flow'].update({day[-2]: (s['flow'][day[-2]][0] + 1, s['flow'][day[-2]][1])}))      # 주식 1주(0.01%p) 차이
            self.assertEqual((n, q, r == one['rows'][k]), (36, 1, False))
            self.assertEqual(go(lambda s: s['flow'].pop(day[-30])), (['gap', 29], 36, 1))
            self.assertEqual(go(lambda s: s.update(flow={}, flowExhausted=True)), (['nodata'], 36, 0))      # 기록이 없다는 답을 받았다
            self.assertEqual(go(lambda s: s.update(shares=0), page=False), (['nodata'], 36, 2))
            # 120일선과의 거리는 늘 이번 종가로 다시 낸다
            far = FLOW_COLS.index('m120')
            r, n, q = go(lambda s: s['uc'].__setitem__(-2, 150.0), page=False)
            self.assertEqual((r[far], n, q, r[:far] == one['rows'][k][:far]), (49, 37, 0, True))
            r, n, q = go(lambda s: s['uc'].__setitem__(-9, None), page=False)
            self.assertEqual((r[far], n, q), (None, 37, 0))
            # 직전 결과 안에서 시장 표의 합계가 어긋나면 그 줄도 믿지 않는다. 합계가 없으면 두 칸을 더해 쓴다
            bad = json.loads(dump_json(old))
            bad['market']['universe']['rows'][6][-1] += 0.02
            self.assertEqual(go(prev=bad, page=False), (one['rows'][k], 36, 2))
            self.assertEqual(go(page=False, must=[k]), (one['rows'][k], 36, 2))                              # 대표 기업은 늘 원자료를 받는다

        def test_flow_failed_page_is_asked_again(self):
            """조회가 실패한 기업은 직전 줄이 있어도 이어 쓰지 않는다. 실패한 자리부터 다시 묻고, 끝내 못 받으면 실패로 남긴다."""
            c, P, uni, m = self.flow_world()
            old, k = {'flow': flow_all(c, P, uni, m), 'market': m}, uni[6]['code']
            old = json.loads(dump_json(dict(old, flow5=flow5_all(P, uni, m, None, old['flow']))))
            for done in (0, 1):
                for heals in (True, False):
                    c, P, uni, m = self.flow_world()
                    s, urls, ask = uni[6], [], c.fetch_json
                    if done:
                        load_flows(c, s, 1, False, P['today'])
                    c.bad.add(k)
                    load_flows(c, s, done + 1, False, P['today'])
                    self.assertEqual((s['flowFail'], s['flowPages']), (True, done))
                    at = s.get('flowCursor') or P['today']
                    if heals:
                        c.bad.clear()
                    c.fetch_json = lambda u, **kw: (urls.append(u), ask(u, **kw))[1]
                    f = flow_all(c, P, uni, m, old)
                    five, mine = flow5_all(P, uni, m, old, f)['rows'], [u for u in urls if '/stock/' + k in u]
                    self.assertEqual((f['reused'], mine[0].split('bizdate=')[1]), (36, str(at)))
                    self.assertEqual((f['rows'][k], five.get(k), f['missed'], len(mine)), (old['flow']['rows'][k], old['flow5']['rows'][k], 0, 2 - done) if heals else (['fetch'], None, 1, 2))
                    self.assertEqual({x: v for x, v in five.items() if x != k}, {x: v for x, v in old['flow5']['rows'].items() if x != k})

        def test_settle(self):
            """2단계가 끝난 뒤에 멈춘 기업은 후보와 로테이션 표시에서도 빠진다. 뒤늦게 다 받은 기업은 채워진다."""
            c, P, uni, m = self.flow_world()
            a, b, d = [uni[i] for i in (5, 6, 7)]
            a['flowFail'] = True
            for s in (b, d):
                load_flows(c, s, 2, False, P['today'])
            rot = {'rows': [dict(flow_part(P, s), code=s['code'], name='n') for s in (a, b)]}
            self.assertEqual([r['fill'] is None for r in rot['rows']], [True, False])
            load_flows(c, a, 2, False, P['today'])
            P['stop'].add(b['code'])
            rows2 = [{'code': s['code'], 'name': 'n', 'sector': '가', 'rank3': i + 1} for i, s in enumerate((b, d, a))]
            exc, picks, alts = [], [b['code'], d['code']], [a['code'], b['code']]
            settle(P, uni, rot, rows2, exc, picks, alts)
            self.assertEqual(([r['code'] for r in rows2], rows2[0]['rank3'], picks, alts), ([d['code'], a['code']], 1, [d['code']], [a['code']]))
            self.assertEqual(exc, [{'code': b['code'], 'name': 'n', 'sector': '가', 'reason': '거래정지'}])
            r, q = rot['rows'], flow_features(P['flowDays'], a['flow'], a['shares'], 25.0)
            self.assertEqual((r[0]['fill'], r[1]['fill'], r[1]['up'], set(r[1]['series']['osc']), r[0]['code']), (q['fill'], None, None, {None}, a['code']))
            settle(P, uni, None, [], [], [], [])
            settle(P, None, rot, [], [], [], [])

        def test_rank_peers(self):
            """늦게 멈춘 기업이 빠지면 '몇 곳 가운데 몇 위'도 남은 목록으로 다시 센다."""
            rows = [{'code': c, 'name': 'n', 'sector': '가', 'score3': s, 'state3': {'peer': p, 'peerRank': [9, 9]}} for c, s, p in (('a', 80, 'ce'), ('b', 60, 'ce'), ('c', 40, 'ce'), ('d', 70, 'cn'), ('e', 90, 'ce'), ('f', 10, 'ce'))]
            picks, alts, exc = ['a', 'b', 'c', 'd'], ['e', 'f'], []
            rank_peers(rows, picks, alts)
            self.assertEqual([r['state3']['peerRank'] for r in rows], [[1, 3], [2, 3], [3, 3], [1, 1], [1, 2], [2, 2]])
            settle({'stop': {'a', 'e'}}, None, None, rows, exc, picks, alts)
            rank_peers(rows, picks, alts)
            self.assertEqual({r['code']: r['state3']['peerRank'] for r in rows}, {'b': [1, 2], 'c': [2, 2], 'd': [1, 1], 'f': [1, 1]})
            self.assertTrue(rank_peers([{'code': 'a'}], ['a'], []))

        def test_flow5(self):
            """5일합 참고 게이지: 정지·부족 기업은 비우고, 이어 쓴 날에도 처음 받은 날과 같은 값을 낸다."""
            c, P, uni, m = self.flow_world()
            f, codes = flow_all(c, P, uni, m), [s['code'] for s in uni]
            one = flow5_all(P, uni, m, None, f)
            self.assertEqual((set(codes) - set(one['rows']), one['asOf']), ({codes[1], codes[2], codes[3]}, dash(P['flowDate'])))      # 정지 두 곳, 이력이 짧은 한 곳
            self.assertEqual((flow5_problem(one, codes, one['asOf']), public_flow5(one, codes, one['asOf'])), (None, one))
            s, closes = uni[5], dict(zip(P['cal'], uni[5]['uc']))
            self.assertEqual(one['rows'][codes[5]], [flow_osc_5d(P['flowDays'], s['flow'], closes, s['shares'], 25.0)[k] for k in ('fill', 'up', 'low')])
            old = json.loads(dump_json({'flow': f, 'flow5': one, 'market': m}))
            c, P, uni, m = self.flow_world()
            load_flows(c, uni[6], 1, False, P['today'])      # 한 쪽(60일)만 받은 기업도 직전 값을 이어 쓴다
            f2 = flow_all(c, P, uni, m, old)
            self.assertEqual((f2['reused'], uni[6]['flowPages'], flow5_all(P, uni, m, old, f2)), (37, 1, one))
            self.assertEqual(m['gaugeMarks'], old['market']['gaugeMarks'])      # 다음 계산도 이어 쓸 수 있다
            # 기준일·과매도 기준이 다르거나 깨진 직전 값은 이어 쓰지 않는다
            for bad in (dict(old, flow5=dict(one, asOf='2026-01-02')), dict(old, flow5=dict(one, ver=2)), dict(old, flow=dict(old['flow'], oscPct=20.0)), dict(old, flow5=None), dict(old, flow5=dict(one, rows={k: [1, True, 0] for k in codes})), {}, None):
                self.assertEqual(flow5_all(P, uni, m, bad, f2)['rows'], {})
            P['stop'].add(codes[6])      # 그 사이 멈춘 기업은 직전 값이 있어도 비운다
            self.assertEqual(set(one['rows']) - set(flow5_all(P, uni, m, old, f2)['rows']), {codes[6]})
            self.assertEqual(flow5_all(P, uni, m, old, dict(f2, rows=dict(f2['rows'], **{codes[7]: ['fetch']})))['rows'].get(codes[7]), None)
            self.assertIsNone(flow5_all(P, uni, None))

        def test_flow5_needs_same_prices(self):
            """직전 5일합은 그때와 같은 종가로 이번에 수급까지 이어 쓴 기업에만 쓴다."""
            c, P, uni, m = self.flow_world()
            f, k = flow_all(c, P, uni, m), uni[6]['code']
            old = json.loads(dump_json({'flow': f, 'flow5': flow5_all(P, uni, m, None, f), 'market': m}))
            was = old['flow5']['rows'][k]

            def go(change=lambda s: None, prev=old, flow=True):
                """(5일합 줄, 이어 쓴 곳, 이 기업을 물은 횟수). 이어 썼든 아니든 처음부터 낸 값과 같아야 한다"""
                out = []
                for o in (prev, None):
                    c, P, uni, m = self.flow_world()
                    change(uni[6])
                    f = flow_all(c, P, uni, m, o)
                    out.append((flow5_all(P, uni, m, o, f)['rows'].get(k), f['reused'], c.asked.count(k), f['rows'][k]))
                self.assertEqual((out[0][0], out[0][3]), (out[1][0], out[1][3]))
                return out[0][:3]
            self.assertEqual(go(), (was, 37, 0))
            self.assertEqual(go(lambda s: s['uc'].__setitem__(5, 1.0)), (was, 37, 0))                  # 120거래일보다 앞선 종가는 쓰지 않는다
            self.assertEqual(go(lambda s: s['uc'].__setitem__(-9, None)), (None, 37, 0))                # 최근 80거래일이 비면 값을 내지 않는다
            self.assertEqual(go(lambda s: s['uc'].__setitem__(-80, 0)), (None, 37, 0))
            self.assertEqual(go(lambda s: s['uc'].__setitem__(-82, None))[1:], (36, 2))                 # 80일은 이어졌지만 그때와 다르다
            for i, x in ((-2, 100.01), (-40, 300.0), (-100, 90.0)):                                     # 고쳐진 종가로 다시 낸다
                self.assertEqual(go(lambda s: s['uc'].__setitem__(i, x))[1:], (36, 2))
            for bad in (dict(old, market={k: v for k, v in old['market'].items() if k != 'gaugeMarks'}), dict(old, market=dict(old['market'], gaugeMarks=[1]))):      # 공개본처럼 식별값이 없으면 확인할 수 없다
                self.assertEqual(go(prev=bad), (was, 0, 2))
            self.assertEqual(go(prev=dict(old, market=dict(old['market'], gaugeMarks=dict(old['market']['gaugeMarks'], **{k: '0' * 16})))), (was, 36, 2))
            # 모든 기업 수급을 만들지 못했으면(flow 없음) 직전 값을 하나도 남기지 않는다
            for change in (lambda s: None, lambda s: s.update(flow={}, flowPages=1, flowExhausted=True, flowFail=False), lambda s: s.update(shares=0), lambda s: s.update(shares=-1), lambda s: s.update(shares=None)):
                c, P, uni, m = self.flow_world()
                change(uni[6])
                self.assertEqual(flow5_all(P, uni, m, old, None)['rows'], {})
                f = flow_all(c, P, uni, m, old)
                self.assertEqual(k in flow5_all(P, uni, m, old, f)['rows'], len(f['rows'][k]) == len(FLOW_COLS))
                self.assertEqual(set(flow5_all(P, uni, m, old, None)['rows']) - {x['code'] for x in uni if x.get('flowPages', 0) >= 2}, set())

        def test_asof_rebuilt_from_body(self):
            """기준일 묶음은 본문에서 다시 만든 것과 자료형까지 같아야 하고, 바탕이 되는 날짜도 실제로 있는 날이어야 한다."""
            ten, mon = {'freq': '10일 잠정', 'asOf': '2026-12-31', 'period': '2026-12 1~31일', 'late': False}, {'freq': '월간', 'asOf': '2026-11', 'period': '2026-11'}
            body = {'live': False, 'tradeDay': '2026-12-30', 'flowDate': '2026-12-30', 'consensusAsOf': '2026-12-30', 'market': {'us': [{'date': '2026-12-31', 'live': False}, {'date': None}]}, 'exports': [ten, mon],
                    'rotation': {'mood': {'months': {'TIP': {'date': '2026-12-31', 'rows': [['2026-11', 1], ['2026-12', 2]], 'open': False}, 'QQQ': {'date': '2026-12-31', 'rows': [['2026-12', 2]], 'open': True}}}}}
            good = asof_meta(body)
            self.assertIsNone(asof_problem(good, body))
            self.assertIsNone(asof_problem(json.loads(dump_json(good)), json.loads(dump_json(body))))
            self.assertIsNone(asof_problem(asof_meta(dict(body, consensusAsOf=None, exports=[], rotation=None, market={})), dict(body, consensusAsOf=None, exports=[], rotation=None, market={})))

            def at(v, path, x):
                v = json.loads(dump_json(v))
                w = v
                for q in path[:-1]:
                    w = w[q]
                w[path[-1]] = x
                return v
            for path, x in ((('kr', 'flow', 'final'), False), (('kr', 'flow', 'final'), 1), (('kr', 'consensus', 'date'), '1900-01-01'), (('kr', 'price', 'extra'), 1), (('us', 'index', 'date'), '2026-02-31'), (('us', 'index'), None),
                            (('us', 'months', 'SPY'), good['us']['months']['TIP']), (('us', 'months', 'TIP', 'month'), '[1234,5678]'), (('us', 'months', 'TIP'), None), (('export', 'tenDay', 'period'), 'RAW_678'), (('export', 'tenDay', 'late'), 0),
                            (('export', 'monthly', 'date'), '2026-13'), (('export', 'raw'), 1), (('raw',), 1)):
                self.assertIsNotNone(asof_problem(at(good, path, x), body), path)
            # 본문과 묶음이 함께 틀려도 잡는다
            for path, x in ((('live',), 0), (('tradeDay',), '2026-02-31'), (('flowDate',), None), (('consensusAsOf',), ''), (('market', 'us', 0, 'date'), '2026-02-31'), (('rotation', 'mood', 'months', 'SPY'), body['rotation']['mood']['months']['TIP']),
                            (('rotation', 'mood', 'months', 'TIP', 'rows'), [['[1234,5678]', 1]]), (('rotation', 'mood', 'months', 'TIP', 'date'), '2026-12-32'), (('exports', 0, 'period'), 'RAW_678'), (('exports', 0, 'period'), '2026-12 1~30일'),
                            (('exports', 0, 'asOf'), '2026-12-32'), (('exports', 1, 'asOf'), '2026-13'), (('exports', 1, 'period'), '2026-10'), (('exports', 1, 'freq'), None), (('market', 'us'), [1]), (('exports',), 3)):
                bad = at(body, path, x)
                try:
                    a = asof_meta(bad)
                except Exception:
                    a = good
                self.assertIsNotNone(asof_problem(a, bad), path)
            for a in (None, [], {}, 'x', 1):
                self.assertIsNotNone(asof_problem(a, body))

        def test_strict_json(self):
            self.assertEqual(strict_json('{"a":[{"b":1},{"b":2}],"c":null}'), {'a': [{'b': 1}, {'b': 2}], 'c': None})
            for bad in ('{"a":1,"a":1}', '{"x":[{"a":1,"\\u0061":2}]}', '{"a":NaN}', '[-Infinity]', '{"a":1', ''):
                with self.assertRaises(ValueError):
                    strict_json(bad)

        def test_public_flow5(self):
            """한 줄이라도 모양이 다르면 그 줄만 버리지 않고 통째로 막는다."""
            codes, good = ['000010', '0147B0', '000030'], {'ver': 1, 'asOf': '2026-12-30', 'rows': {'0147B0': [0, None, 1], '000010': [100, 1, 0]}}
            self.assertEqual(public_flow5(good, codes, '2026-12-30'), good)
            self.assertEqual(list(public_flow5(good, codes)['rows']), ['000010', '0147B0'])
            self.assertNotIn('비밀', dump_json(public_flow5(dict(good, raw='비밀'), codes)))
            for row in ([101, 1, 0], [-1, 1, 0], [True, 1, 0], [1.0, 1, 0], [1, 2, 0], [1, False, 0], [1, 1, None], [1, 1, True], [1, 1], [1, 1, 0, '비밀'], '비밀', None):
                self.assertIsNone(public_flow5(dict(good, rows=dict(good['rows'], **{'000030': row})), codes), row)
            self.assertEqual([public_flow5(x, codes, '2026-12-30') for x in (None, [], {}, dict(good, ver=True), dict(good, ver=2), dict(good, asOf='2026-12-29'), dict(good, asOf='2026-02-31'), dict(good, rows=[]), dict(good, rows={'999990': [1, 1, 0]}))], [None] * 9)
            self.assertIsNotNone(flow5_problem(dict(good, raw=1), codes))

        def test_flow_all_failures(self):
            c, P, uni, m = self.flow_world()
            codes = [s['code'] for s in uni]
            c.bad.add(codes[5])
            f = flow_all(c, P, uni, m)
            self.assertEqual((f['rows'][codes[5]], f['missed'], flow_gap(f), flow_problem(f, codes)), (['fetch'], 1, [], None))
            # 사이트가 막히면 얼마 안 가 그만 묻는다
            c, P, uni, m = self.flow_world()
            c.bad.update(codes)
            f = flow_all(c, P, uni, m)
            self.assertEqual((len(c.asked), f['missed'], len(flow_gap(f)), flow_counts(f)['byWhy']), (FLOW_STOP, 38, 1, {'halt': 2, 'fetch': 38}))
            # 단조 시계가 멈춘 사이(절전)에 벽시계만 흘러도 둘째 쪽은 묻지 않는다
            c, P, uni, m = self.flow_world(1)
            keep, now, ask = time.time, [0.0], c.fetch_json
            c.fetch_json = lambda u, **k: (now.__setitem__(0, now[0] + 2), ask(u))[1]
            time.time = lambda: now[0]
            try:
                f = flow_all(c, P, uni, m, budget=1)
            finally:
                time.time = keep
            self.assertEqual((len(c.asked), f['missed'], f['rows'][codes[0]]), (1, 1, ['fetch']))
            # 시간이 다 되면 남은 기업은 이유만 적는다
            c, P, uni, m = self.flow_world()
            f = flow_all(c, P, uni, m, budget=-1)
            self.assertEqual((c.asked, f['missed'], flow_problem(f, codes)), ([], 38, None))

        def test_public_flow_all(self):
            c, P, uni, m = self.flow_world()
            f = flow_all(c, P, uni, m)
            codes = [s['code'] for s in uni]
            self.assertEqual(public_flow_all(f, codes), f)
            self.assertNotIn('비밀', dump_json(public_flow_all(dict(f, note='비밀', raw=[1, 2]), codes)))
            self.assertEqual([public_flow_all(f, x) for x in (codes[:5], codes + ['999990'], codes + codes[:1], codes[1:] + ['비밀'])], [None] * 4)      # 시장 목록과 다르면 일부만 싣지 않는다
            self.assertEqual([public_flow_all(f, codes, x) is None for x in (25.0, 25, 30.0)], [False, False, True])
            good = f['rows'][codes[5]]
            put = lambda k, v: [v if n == k else x for n, x in zip(FLOW_COLS, good)]
            for bad in [put(k, None) for k in ('fill', 'z', 'run', 'runF', 'runI', 'f5', 'i5', 'f20', 'i20', 'max')] + [put('max', 0), put('pct', 41.77), put('f5', 0.0512), put('z', float('nan')), put('max', float('inf')), put('run', 1.0), put('osc', '.' * 59 + '3'), ['date', '2026-02-31'], ['short', 80], ['gap', True]]:
                self.assertEqual((flow_row_ok(bad), public_flow_all(dict(f, rows=dict(f['rows'], **{codes[5]: bad})), codes)), (False, None), bad)
            self.assertEqual([flow_row_ok(x) for x in (good, put('up', None), put('m120', None), ['date', '2026-12-29'], ['gap', 79])], [True] * 5)
            for bad in (good + [1], good[:-1] + ['<' * 60], good[:-1] + [good[-1][:-1]], [True] + good[1:], [101] + good[1:], good[:3] + [4] + good[4:], ['비밀'], ['halt', '비밀'], ['short', '41'], ['date', '어제'], [], None, 'halt', {'why': 1}):
                x = dict(f, rows=dict(f['rows'], **{codes[5]: bad}))
                self.assertIsNone(public_flow_all(x, codes))
                self.assertIsNotNone(flow_problem(x, codes))
            self.assertEqual([public_flow_all(x, codes) for x in (None, {}, dict(f, ver=2), dict(f, cols=f['cols'][:-1]), dict(f, asOf='비밀'), dict(f, asked='많이'))], [None] * 6)
            self.assertEqual([public_flow_all(dict(f, **x), codes) for x in ({'ver': True}, {'oscPct': -1}, {'oscPct': float('nan')}, {'oscPct': True}, {'reused': 41}, {'missed': -1}, {'asOf': '2026-02-31'}, {'need': 80.0})], [None] * 8)
            self.assertEqual([bool(flow_problem(x, codes)) for x in (f, dict(f, x=1), dict(f, ver=9), dict(f, rows={}))], [False, True, True, True])

        def test_universe_problem(self):
            row = lambda c: [c] + [None] * (len(UNI_COLS) - 1)
            u = {'cols': list(UNI_COLS), 'rows': [row('000010'), row('0147B0')]}
            self.assertIsNone(universe_problem(u))
            for bad in (None, {}, dict(u, x=1), dict(u, cols=u['cols'] + ['closeBy'], rows=[r + [1] for r in u['rows']]), dict(u, cols=u['cols'][::-1]), dict(u, rows=[]), dict(u, rows=u['rows'] + [row('000030') + [1]]),
                        dict(u, rows=u['rows'] * 2), dict(u, rows=[row('INVALID-CODE')]), dict(u, rows=[row('00001')]), dict(u, rows=[row(10)]), dict(u, rows=['000010'])):
                self.assertIsNotNone(universe_problem(bad), bad)

        def test_csv_cell(self):
            """CSV의 글은 수식으로 실행되지 않고, 숫자는 숫자 그대로다."""
            for x in ('=1+1', '+SUM(A1)', '-2+3', '@a', '\tx', '\r=1', '\n=1', '＝1', '＠x', '-', '-x', '+1-2', ' =1+1', '\ufeff=1', '\u3000＋1', ' \t@a'):
                self.assertEqual(csv_cell(x), "'" + x)
            same = ['-1.5', '+3', '-1,234', '-3.2%', -1.5, 3, '', '에이', 'a=b', ' 에이', '2026-12-30', '000010', True]
            self.assertEqual([csv_cell(x) for x in same], same)
            self.assertEqual(csv_text(['a', 'b'], [['=x', -1.5], ['가\r나', None]]), '\ufeffa,b\r\n\'=x,-1.5\r\n"가\r나",\r\n')

        def test_stage2_uses_flow_features(self):
            """2단계와 모든 기업 표가 같은 수를 낸다. 빠진 날이 있으면 둘 다 같은 이유로 뺀다."""
            cal = [ymd(datetime(2026, 7, 1) + timedelta(days=i)) for i in range(130)]
            P = {'cal': cal, 'flowDays': cal, 'flowDate': cal[-1], 'osc_pct': 25.0, 'min_cap': 1000.0, 'min_value': 20.0, 'todayFlowOk': True}

            def st(c, **k):
                return dict({'code': c, 'name': c, 'market': 'KOSPI', 'cap': 2000.0, 'shares': 1e5, 'halt': False, 'last': 10.0, 'stale': False, 'avgValue': 50.0, 'priceSrc': 'yahoo', 'pref': False, 'spac': False,
                             'close': [10.0] * 130, 'closeBy': {d: 10.0 for d in cal}, 'flow': {d: (float(d * 13 % 101 - 50), float(d * 7 % 53 - 26)) for d in cal[-120:]}, 'flowPages': 2}, **k)
            full = st('A')
            v = [full, st('B', flow={d: x for d, x in full['flow'].items() if d != cal[-60]}), st('C', flow={d: x for d, x in full['flow'].items() if d != cal[-100]}), st('D', flowFail=True, flowPages=2, flow=dict(list(full['flow'].items())[-60:])), st('E', flow=dict(list(full['flow'].items())[:-1]))]

            class C:
                pmap = staticmethod(lambda fn, items, *a: [fn(x) for x in items])
            rows, exc = stage2(C(), P, [{'id': 's', 'name': '가'}], {'s': {'eligible': v, 'stocks': v}}, {}, False)
            self.assertEqual(sorted(r['code'] for r in rows), ['A', 'C'])
            self.assertEqual([x['reason'] for x in exc], ['수급 기록이 빠진 날이 있어 이어진 날이 59일뿐(최소 80일 필요)', '수급 조회 실패', '수급 확정일이 {}로 기준일({})과 다름'.format(dash(cal[-2]), dash(cal[-1]))])
            for r in rows:
                x = next(s for s in v if s['code'] == r['code'])
                q = flow_features(cal, x['flow'], x['shares'], 25.0)
                self.assertEqual((FLOW_ST[r['status']], r['oscPct'], r['oscPct3'], r['oscZ'], r['rising'], r['flipDays'] or 0, r['streakForeign'], r['streakInst'], r['streakBoth']),
                                 (q['st'], q['pct'], q['p3'], q['z'], q['up'] == 1, q['flip'], q['runF'], q['runI'], q['run']))
                self.assertEqual((r['flow5Pct'], r['flow20Pct'], r['series']['osc'], len(r['series']['price'])), (rnd(sum(q['w5']), 3), rnd(sum(q['w20']), 3), [rnd(z, 4) for z in q['show']], 60))
                self.assertEqual((company_row(P, x, 's', '가', [])['fill'], company_row(P, x, 's', '가', [])['series']['osc']), (q['fill'], r['series']['osc']))
            for halt in (dict(stop={'A'}), dict()):
                one = dict(full, halt=not halt)
                left, out = stage2(C(), dict(P, **halt), [{'id': 's', 'name': '가'}], {'s': {'eligible': [one], 'stocks': [one]}}, {}, False)
                card = company_row(dict(P, **halt), one, 's', '가', [])
                self.assertEqual((left, [x['reason'] for x in out], card['fill'], card['up'], set(card['series']['osc'])), ([], ['거래정지'], None, None, {None}))
            self.assertEqual(next(r for r in rows if r['code'] == 'C')['series']['osc'][:20], [None] * 20)      # 이어진 99일 가운데 60일을 채운 날부터 그린다

        def test_flow_step_is_isolated(self):
            """모든 기업 수급 조회가 통째로 실패해도 앞 단계의 결과와 조회 성적은 그대로다."""
            from concurrent.futures import Future
            cal = [ymd(datetime(2026, 7, 1) + timedelta(days=i)) for i in range(130)]
            g, early = globals(), {}
            for k in ('warns', 'themes', 'flows', 'fx', 'us', 'hs', 'ten', 'wise'):
                early[k] = Future()
                early[k].set_result([])
            lead = {'leader': True, 'members': [], 'rank': 1, 'id': '1', 'name': '가'}

            def go(fail):
                ctx = Ctx()
                P = {'cal': cal, 'flowDate': cal[-1], 'flowDays': cal, 'consensusAsOf': None, 'weights': {}, 'mansfieldN': 1, 'bench': {}, 'xchk': {'checked': 0, 'mismatch': []}, 'todayFlowOk': True, **DEFAULTS}

                def last(c, p, uni, market, old=None, must=()):
                    for _ in range(50):
                        c.count('m.stock.naver.com', False, '새 조회')
                    if fail:
                        raise RuntimeError('막힘')
                    return {'asked': 100, 'missed': 50, 'rows': {}}
                fake = {'load_industries': lambda c: [], 'load_universe': lambda *a: [{'code': 'x'}], 'match_warnings': lambda *a: {}, 'stage1': lambda *a: ([lead], [], {}), 'stage2': lambda *a: ([], []), 'rotation_view': lambda *a: None,
                        'repair_universe': lambda *a: [{'code': 'x'}], 'board_load': lambda *a: None, 'market_view': lambda *a: {'themes': [0] * 300, 'universe': {'rows': []}}, 'export_and_pick': lambda *a: ({}, ['p'], []), 'flow_all': last}
                keep = {k: g[k] for k in fake}
                ctx.count('m.stock.naver.com', True)
                g.update(fake)
                try:
                    with contextlib.redirect_stderr(io.StringIO()):
                        return run_stages(ctx, P, False, '/없는 폴더', early), ctx
                finally:
                    g.update(keep)
            for fail in (False, True):
                d, ctx = go(fail)
                self.assertEqual((d['fetch']['requests'], d['fetch']['failures'], d['fetch']['byHost'], d['fetch']['failedSamples']), (1, 0, {'m.stock.naver.com': {'requests': 1, 'failures': 0}}, []))
                self.assertEqual((d['picks'], d['flow'] is None, any('50곳' in x for x in d['gaps'])), (['p'], fail, not fail))
                self.assertEqual(any('RuntimeError' in w for w in d['warnings']), fail)
                self.assertEqual(ctx.stats['m.stock.naver.com']['failures'], 50)

        def test_rank_order(self):
            self.assertEqual(rank_order([0.5, None, 2.0, -1.0]), [2, 4, 1, 3])

        def test_groups_and_conditions(self):
            names = [n for _, v in SECTOR_GROUPS for n in v]
            self.assertEqual(len(names), len(set(names)))
            self.assertEqual(len({c[0] for c in CONDITIONS}), len(CONDITIONS))
            f = {c[0]: c[3] for c in CONDITIONS}
            day = {'k': -2.5, 'q': 0.0, 'f': None, 'x': 0.3, 's': None}
            self.assertEqual({k for k in f if meets(f[k], day)}, {'down', 'crash', 'kq', 'ww'})    # 값이 없는 조건은 해당하지 않는다

        def test_next_trade_day(self):
            self.assertEqual([next_trade_day(d) for d in (20261230, 20270104, 20270108, 20270205)], [20270104, 20270105, 20270111, 20270210])

        def test_market_parts(self):
            a = {'ud': [0.01, None, 0.03], 'ur': {1: 1.0}, 'uc': [1.0] * 24 + [2.0]}
            b = {'ud': [0.03, 0.02, None], 'ur': {1: -1.0}, 'uc': [2.0] * 24 + [1.0]}
            c = {'ud': [0.02, 0.04, 0.05], 'ur': {1: None}, 'uc': [None] * 24 + [1.0]}
            self.assertEqual([None if x is None else round(x, 6) for x in daily_mean([a, b, c])], [0.02, None, None])   # 3종목 미만인 날은 비운다
            self.assertEqual(up_share([a, b, c], 1), 50)
            self.assertEqual(above_ma20([a, b, c], 2), [0.0, 50.0])

        def test_weak_bars(self):
            ok = [100.0 + i for i in range(61)]
            self.assertFalse(weak_bars(ok, 155.0))
            self.assertFalse(weak_bars(ok[:30] + [None] + ok[31:], 160.0))     # 하루쯤 빠진 것은 괜찮다
            self.assertTrue(weak_bars(ok[:-1] + [None], 160.0))                # 마지막 날이 없다
            self.assertTrue(weak_bars([None] * 60 + [100.0], 100.0))           # 하루치만 있다
            self.assertTrue(weak_bars(ok[:40] + [200.0] + ok[41:], 160.0))     # 가격제한폭을 넘게 튄다
            self.assertTrue(weak_bars(ok, 320.0))                              # 가격 수준이 네이버와 다르다

        def test_bars_checked_against_naver(self):
            cal = [20270104, 20270105, 20270106, 20270107, 20270108]
            ts = [int((datetime(2027, 1, d) - datetime(1970, 1, 1)).total_seconds()) for d in (4, 5, 6, 7, 8)]

            class C(Ctx):
                def fetch_json(self, url, **kw):
                    return {'chart': {'result': [{'timestamp': ts, 'indicators': {'quote': [{'close': self.c, 'volume': self.v}]}}]}}

                def fetch(self, url, **kw):
                    return ','.join('["202701{:02d}", 1, 1, 1, {}, 10, 1.0]'.format(d, v) for d, v in ((4, 101), (5, 104), (6, 107), (7, 111), (8, 113)))

            def bars(c, v, live=False, base=None):
                x, st = C(), {'code': '000010', 'name': '가', 'market': 'KOSPI', 'quote': 113.0, 'val': 1.0, 'halt': False}
                x.c, x.v = c, v
                load_bars(x, st, cal, live, {d: (p, 0.0) for d, p in zip(cal, base)} if base is not None else None)
                return st['close'], st['priceSrc']
            self.assertEqual(bars([100, 104, 107, 111, 112], [5] * 5), ([100, 104, 107, 111, 112], 'yahoo'))
            self.assertEqual(bars([100, 100, 100, 110, 112], [5, 0, 0, 5, 5]), ([100, 104, 107, 110, 112], 'naver'))     # 거래 없는 날로 채운 값은 버리고 네이버로 메운다
            self.assertEqual(bars([100, 104, 107, 111, 226], [5] * 5), ([101, 104, 107, 111, 113], 'naver'))             # 가격 수준이 틀리면 네이버만 쓴다
            self.assertEqual(bars([100, 104, 107, 111, None], [5, 5, 5, 5, None], True), ([100, 104, 107, 111, 113], 'yahoo'))   # 장중에 오늘 값이 아직 없으면 현재가
            self.assertEqual(mend({1: (100.0, 5.0)}, {}), {1: (100.0, 5.0)})       # 네이버가 막히면 야후 그대로
            one = ([None] * 4 + [112], [None] * 4 + [5])                           # 종목별 응답에 마지막 날만 담겨 왔다
            self.assertEqual(bars(*one), ([101, 104, 107, 111, 112], 'naver'))
            self.assertEqual(bars(*one, base=(100, 100, 100, 110)), ([100, 104, 107, 110, 112], 'naver'))                # 일괄 시세를 먼저 쓰고, 값이 그대로여서 거래가 있었는지 모르는 날만 네이버로 메운다
            self.assertEqual(bars(*one, base=()), ([None, None, None, None, 112], 'yahoo'))       # 야후에 하루뿐이면 섞지 않고 비운다
            self.assertEqual(bars(*one, base=(100, 103, 106, 110)), ([100, 103, 106, 110, 112], 'yahoo'))

        def test_bars_right_after_close(self):
            cal = [20270104, 20270105, 20270106, 20270107, 20270108]

            class C(Ctx):       # 야후와 네이버 모두 오늘(1월 8일) 일봉이 아직 없다
                def fetch_json(self, url, **kw):
                    return {'chart': {'result': [{'timestamp': [int((datetime(2027, 1, d) - datetime(1970, 1, 1)).total_seconds()) for d in (4, 5, 6, 7)], 'indicators': {'quote': [{'close': [100, 104, 107, 111], 'volume': [5] * 4}]}}]}}

                def fetch(self, url, **kw):
                    return ','.join('["202701{:02d}", 1, 1, 1, {}, 10, 1.0]'.format(d, v) for d, v in ((4, 101), (5, 104), (6, 107), (7, 111)))

            def bars(**k):
                st = dict({'code': '000010', 'name': '가', 'market': 'KOSPI', 'quote': 113.0, 'val': 1.13, 'halt': False}, **k)
                load_bars(C(), st, cal)
                return st['close'][-1], round(st['vol'][-1]), st['priceSrc']
            with At(2027, 1, 8, 15, 52):
                self.assertEqual(bars(), (113.0, 1000000, 'naver'))         # 어제 종가로 두지 않고 현재가를 쓴다
                self.assertEqual(bars(val=0.0), (None, 0, 'yahoo'))         # 오늘 거래가 없었으면 비워 둔다
                self.assertEqual(bars(halt=True), (None, 0, 'yahoo'))
            with At(2027, 1, 11, 8, 17):
                self.assertEqual(bars(), (None, 0, 'yahoo'))                # 다음 날 아침의 현재가는 그날 종가가 아니다

        def test_universe_loader(self):
            cal = [20270104, 20270105, 20270106, 20270107, 20270108]
            ts = [int((datetime(2027, 1, d) - datetime(1970, 1, 1)).total_seconds()) for d in (4, 5, 6, 7, 8)]
            gap, full, naver = [100.0, None, 120.0, 121.0, 122.0], [100.0, 110.0, 120.0, 121.0, 122.0], [50.0, None, 60.0, 61.0, 62.0]
            spark = {'000011': full, '000071': [100.0, 110.0, 120.0, 121.0, None], '000072': [None] * 4 + [122.0], '000073': [80.0, None, 120.0, 121.0, 122.0], '000074': [100.0, 110.0, 120.0, 121.0, 95.0]}
            asked = []

            class C(Ctx):
                def fetch_json(self, url, **kw):
                    if '/chart/' in url:
                        code = url.split('/chart/')[1][:6]
                        asked.append(code)
                        return None if code in ('000030', '000031') else {'chart': {'result': [{'timestamp': ts, 'indicators': {'quote': [{'close': full, 'volume': [1] * 5}]}}]}}
                    return {k: {'timestamp': ts, 'close': spark.get(k[:6], gap)} for k in url.split('symbols=')[1].split('&')[0].split(',') if k[:6] != '000030'}

                def fetch(self, url, **kw):
                    return ','.join('["202701{:02d}", 1, 1, 1, {}, 10, 1.0]'.format(d, v) for d, v in ((4, 50), (6, 60), (7, 61), (8, 62)))

            def st(code, mk='KOSPI', **k):
                return dict({'code': code, 'name': code, 'market': mk, 'cap': 1000.0, 'spac': False, 'pref': False, 'halt': False, 'quote': 130.0, 'val': 1.0}, **k)

            def load(stocks, live=False, x=None):
                x = x or C()
                del asked[:]
                return {s['code']: s['uc'] for s in repair_universe(x, load_universe(x, [{'name': '가', 'stocks': stocks}, {'name': '기타', 'stocks': [st('000090')]}], cal, live), cal, live)}
            u = load([st('000010'), st('000011'), st('000020', 'KOSDAQ', cap=400.0), st('000030', 'KOSDAQ'), st('000031'), st('000040', halt=True), st('000050', close=full), st('000060', spac=True), st('000065', pref=True)])
            self.assertEqual(u, {'000010': full, '000011': full, '000030': naver, '000031': gap, '000040': gap, '000050': gap})    # 시총 미달·스팩·우선주·기타 제외. 종목별 일봉도 막히면 일괄 시세, 그마저 없으면 네이버
            self.assertEqual(sorted(asked), ['000010', '000030', '000031'])         # 빠진 날이 없거나, 거래정지거나, 이미 받은 종목은 다시 묻지 않는다
            self.assertEqual(load([st('000010'), st('000040', halt=True)], True), {'000010': full[:4] + [130.0], '000040': gap})      # 장중에는 현재가, 거래정지 종목은 그대로
            x = C()
            self.assertEqual(load([st('000030', 'KOSDAQ')], False, x), {'000030': naver})        # 야후가 막히면 네이버 일봉
            self.assertTrue(x.warnings)
            weak = ('000071', '000072', '000073', '000074')     # 마지막 날 없음, 하루치뿐, 중간이 비어 튀어 보임, 가격 수준이 다름
            self.assertEqual(load([st(c) for c in weak]), {c: full for c in weak})
            self.assertEqual(load([st('000072')], True), {'000072': full[:4] + [130.0]})      # 장중에도 과거는 채우고 마지막은 현재가

        def test_flow_date_needs_most_stocks(self):
            def st(cap, *days):
                return {'cap': cap, 'flow': {d: (1.0, 1.0) for d in days}}
            old, new = 20270105, 20270106
            self.assertEqual(flow_date([st(1, old, new)] * 34 + [st(1, old)] * 66), old)      # 저녁에 셋 중 하나만 갱신된 날짜는 쓰지 않는다
            self.assertEqual(flow_date([st(1, old, new)] * 95 + [st(1, old)] * 5), new)
            self.assertEqual(flow_date([st(1, old, new)] * 99 + [st(50, old)]), old)          # 시총이 큰 종목이 빠져도 앞 날짜를 쓴다
            self.assertEqual(flow_date([st(1, new)] * 99 + [{'cap': 1, 'flow': {}}]), new)
            self.assertIsNone(flow_date([st(1, new)] * 90 + [{'cap': 100, 'flow': {}}] * 10))      # 조회에 실패한 종목도 분모에 넣는다
            self.assertIsNone(flow_date([]))

        def test_market_not_open_yet(self):
            days = [datetime(2027, 1, 4) - timedelta(days=i) for i in range(140)]

            class C(Ctx):
                def fetch_json(self, url, **kw):
                    return self.now if 'realtime' in url else [{'localDate': str(ymd(d)), 'closePrice': '100'} for d in days]

            def run(t, now):
                x, P = C(), {}
                x.now = now
                with At(2027, 1, 4, *t):
                    return setup_market(x, P), P['cal'][-1]
            shut = {'datas': [{'marketStatus': 'CLOSE', 'localTradedAt': '2026-12-30T20:15:00+09:00'}]}
            self.assertEqual(run((9, 37), shut), (False, 20270103))              # 10시에 여는 날: 오늘 칸을 버리고 전 거래일로 계산한다
            self.assertEqual(run((8, 17), shut), (False, 20270103))
            self.assertEqual(run((10, 37), {'datas': [{'marketStatus': 'OPEN', 'localTradedAt': '2027-01-04T10:37:01+09:00'}]}), (True, 20270104))
            self.assertEqual(run((15, 35), {'datas': [{'marketStatus': 'CLOSE', 'localTradedAt': '2027-01-04T15:30:01+09:00'}]}), (True, 20270104))
            self.assertEqual(run((9, 37), {'datas': [{'marketStatus': 'PREOPEN', 'localTradedAt': '2027-01-04T09:37:00+09:00'}]}), (False, 20270103))
            self.assertEqual(run((9, 37), None), (False, 20270103))
            self.assertEqual(run((9, 37), {'datas': [{'marketStatus': 'CLOSE', 'localTradedAt': '2027-01-04T09:30:00+09:00'}]}), (False, 20270103))
            self.assertEqual(run((11, 0), None), (True, 20270104))               # 확인하지 못하면 시각만으로 판단한다
            self.assertEqual(run((15, 52), shut), (False, 20270104))

        def test_krx_warnings(self):
            def tr(code, name, day):
                return '<tr><td>1</td><td title="{1}"><a onclick="companysummary_open(\'{0}\')">{1}</a></td><td></td><td class="txc">2026-12-30</td><td class="txc">{2}</td></tr></table>'.format(code, name, day)

            class C(Ctx):
                def reach(self, url):
                    return self.kind is not None

                def fetch(self, url, **kw):
                    return self.kind

                def fetch_json(self, url, **kw):
                    if 'management' in url:
                        return {'stocks': [{'itemCode': '900000', 'stockName': '관리'}]}
                    return [] if self.no_risk and 'alertType=03' in url else self.naver
                no_risk = False

            def load(x):
                return [r for r in load_krx_warnings(x) if r[2]['label'] != '관리종목']
            x = C()
            x.kind, x.naver = '<tr><th>번호</th></tr>' + tr('00454', '가나다우', '2026-12-17') + tr('00001', '라마바', '2027-01-04'), None
            with At(2026, 12, 31, 12, 0):
                self.assertEqual([(c, n, w['label'], w['date']) for c, n, w in load(x)][:2], [('00454', '가나다우', '투자위험', '2026-12-17'), ('00001', '라마바', '투자위험 예정', '2027-01-04')])
                self.assertTrue(x.krx_ok and not x.warnings)
                x = C()
                x.kind, x.naver = None, [{'itemcode': '000010', 'itemname': '라마바'}]       # KIND가 막히면 네이버의 현재 지정 목록
                self.assertEqual([(c, w['label'], w['level']) for c, _, w in load(x)], [('000010', '투자위험', 'block'), ('000010', '투자경고', 'block'), ('000010', '투자주의', 'info')])
                self.assertTrue(x.krx_ok and '투자위험·투자경고·투자주의' in x.warnings[0])
                self.assertTrue(x.krx_src.startswith('네이버'))
                x = C()
                x.kind, x.naver = None, None
                self.assertEqual((load(x), x.krx_ok), ([], False))              # 둘 다 막히면 '없음'이 아니라 '모름'
                x = C()
                x.kind, x.naver = '<html>점검 중</html>', None
                self.assertEqual((load(x), x.krx_ok), ([], False))              # 오류 화면을 '없음'으로 읽지 않는다
                x = C()
                x.kind, x.naver = '', []
                self.assertEqual((load(x), x.krx_ok), ([], False))              # 투자경고·투자주의가 한 종목도 없다는 답은 믿지 않는다
                x = C()
                x.kind, x.naver, x.no_risk = '', [{'itemcode': '000010', 'itemname': '라마바'}], True
                self.assertEqual((len(load(x)), x.krx_ok), (2, True))           # 투자위험만 정말 없는 날
                x = C()
                x.kind, x.naver = tr('00454', '가나다우', '2026-12-17').replace('</table>', ''), None
                self.assertEqual((load(x), x.krx_ok), ([], False))              # 중간에 끊긴 표는 쓰지 않는다

        def test_pending_designation_from_disclosure(self):
            class C(Ctx):
                def fetch_json(self, url, **kw):
                    return self.j

            def flags(day, *titles):
                x = C()
                x.j = [{'title': '(주)가나 ' + t, 'datetime': day + 'T20:00:00'} for t in titles]
                return [(f['label'], f['level'], f['date']) for f in load_disclosures(x, {'code': '000010', 'name': '가'})['flags']]
            with At(2026, 12, 31, 12, 0):
                self.assertEqual(flags('2026-12-30', '투자경고종목지정'), [('투자경고 예정', 'block', '2027-01-04')])
                self.assertEqual(flags('2026-12-30', '투자위험종목 지정'), [('투자위험 예정', 'block', '2027-01-04')])
                self.assertEqual(flags('2026-12-30', '[투자주의]투자경고종목 지정예고', '투자경고종목 지정해제', '[투자주의]투자경고종목 지정해제 및 재지정 예고'), [])
                self.assertEqual(flags('2026-12-29', '투자경고종목지정'), [])      # 12월 30일부터 이미 지정됐다. 현재 지정 목록에서 확인한다
            with At(2027, 1, 4, 8, 17):
                self.assertEqual(flags('2026-12-30', '투자경고종목지정'), [])

        def test_match_warnings(self):
            w = [{'level': 'block', 'label': str(i), 'date': None} for i in range(4)]
            secs = [{'stocks': [{'code': '004540', 'name': '가나다'}, {'code': '004545', 'name': '가나다우'}]}, {'stocks': [{'code': '950200', 'name': '소마젠'}, {'code': '000660', 'name': 'SK하이닉스'}]}]
            rows = [('00454', '가나다우', w[0]), ('USA15', '소마젠', w[1]), ('00066', '에스케이하이닉스', w[2]), ('000660', 'SK하이닉스', w[3]), ('00066', '에스케이하이닉스', w[2])]
            self.assertEqual(match_warnings(rows, secs), {'004545': [w[0]], '950200': [w[1]], '000660': [w[2], w[3]]})     # 이름 → 코드 순서로 찾고 같은 경고는 한 번만
            self.assertEqual(match_warnings(rows[:1], [{'stocks': [{'code': '004540', 'name': '가나다'}]}]), {})             # 우선주 지정을 보통주에 붙이지 않는다

        def test_blocked_site_is_skipped(self):
            def run(ex):
                class C(Ctx):
                    def read(self, *a):
                        self.n += 1
                        raise ex
                x = C()
                x.n = 0
                for _ in range(30):
                    self.assertIsNone(x.fetch('https://x.test/a?key=secret', tries=1))
                self.assertNotIn('secret', ' '.join(x.failed))
                return x.n, x.stats['x.test']['failures']
            self.assertEqual(run(ConnectionResetError()), (20, 30))                                             # 잇달아 막히면 나머지는 묻지 않는다
            self.assertEqual(run(urllib.error.HTTPError('https://x.test/a', 404, '', None, None)), (30, 30))    # 없는 주소는 막힌 것이 아니다

        def test_check_problems(self):
            def out(n, sig, t=0.3):
                return {'used': 'a', 'stocks': n, 'rows': [{'params': 'b'}, {'params': 'a', 'turn': {'h10': {'n': sig, 't': t, 'excessPct': 0.1}}}]}
            self.assertEqual(check_problems(out(200, 1800), 1), [])
            self.assertEqual([len(check_problems(*x)) for x in ((out(0, 0, None), 0), (out(200, 299), 0), (out(200, 1800, None), 0), (out(200, 1800), 6))], [2, 1, 1, 1])

        def test_reuse_exports(self):
            c = Ctx()
            old = {'exports': [{'key': 'semi', 'name': '반도체', 'period': '2026-12 1~20일', 'asOf': '2026-12-20', 'yoyPct': 1}, {'key': 'car', 'name': '승용차', 'period': '2026-11', 'asOf': '2026-11', 'yoyPct': 2}]}
            self.assertEqual(reuse_exports(c, {'semi': {'key': 'semi', 'asOf': '2026-12-20', 'yoyPct': 9}}, old)['semi']['yoyPct'], 9)     # 새로 받은 값이 우선
            self.assertIn('2026-11', c.warnings[0])
            self.assertEqual(reuse_exports(Ctx(), {}, None), {})
            self.assertEqual(reuse_exports(Ctx(), {'semi': {'key': 'semi', 'asOf': '2026-12-10', 'yoyPct': 9}}, old)['semi']['yoyPct'], 1)     # 직전 결과보다 오래된 응답은 쓰지 않는다
            with At(2027, 1, 22):
                self.assertTrue(reuse_exports(Ctx(), {'car': {'key': 'car', 'asOf': '2026-11'}}, None)['car']['late'])                          # 방금 받았어도 기한은 같다
            self.assertEqual([export_due({'asOf': x}) for x in ('2026-12-10', '2026-12-20', '2026-12-31', '2026-11')], [20261227, 20270107, 20270117, 20270121])

            def late(*t):
                c = Ctx()
                with At(*t):
                    it = reuse_exports(c, {}, old)
                e = map_export({'code': 'x', 'name': 'x'}, '반도체와반도체장비', it)
                return [k for k in ('semi', 'car') if it[k]['late']], e['primary'] and e['primary']['key'], any('판정에서' in w for w in c.warnings)
            self.assertEqual(late(2027, 1, 6), ([], 'semi', False))
            self.assertEqual(late(2027, 1, 7), (['semi'], None, True))                    # 1월 1일쯤 나왔을 통계를 이레째 받지 못했다
            self.assertEqual(late(2027, 1, 21)[0], ['semi', 'car'])
            old['exports'][0]['late'] = True
            self.assertEqual(late(2027, 1, 6)[0], [])                                     # 지난번 표시는 물려받지 않는다

        def test_public_copy_hides_third_party_data(self):
            cols = UNI_COLS
            uni = [['{:06d}'.format(i), 'n{}'.format(i), i // 10, 0, 100, 10, i, i, i, i, -1, 50, 1, None, None] for i in range(12)]
            r = {'code': 'x', 'sector': '기계', 'consensus': {'covered': True, 'status': 'up', 'primaryYear': 2027, 'asOf': '2026-12-30', 'sourceUrl': 'https://x', 'reason': None, 'fy': [{'op': 98765}], 'target': {'now': 43210},
                 'opinion': 4.0, 'analysts': 7, 'brokers': [{'broker': '비밀증권'}], 'targetUps30d': 1, 'targetDowns30d': 0}, 'financials': {'year': '2025-12', 'op': 55555.0, 'ni': 1.0, 'debtRatio': 61.7, 'reserveRatio': 900.0, 'ok': True, 'text': '부채비율 62%'},
                 'series': {'price': [None, 200.0, 220.0], 'osc': [1, 2, 3]}, 'reports': [{'title': '리포트제목'}], 'summary': [{'text': '요약'}], 'points': {'consensus': 12.3, 'turn': None}, 'score3': 44.6}
            d = {'stocks': [r], 'market': {'universe': {'cols': cols, 'rows': uni}, 'periods': [1, 5, 20, 60], 'themes': [{'id': '1', 'name': 't', 'r': [5.51, 5.58], 'up': [90], 'm': list(range(12)), 'ic': [[0, 9, [-0.2], [0.3]], [1, 2, [0.1], [0.5]], [2, 1, [9.9], [9.9]]]},
                 {'id': '2', 'name': 's', 'r': [1.0], 'up': [33], 'm': [0, 1, 2], 'ic': [[0, 2, [1.0], [1.0]]]}], 'index': {'KOSPI': [4000.0, 4100.0]}},
                 'flow': {'ver': FLOW_VER, 'asOf': '2026-12-30', 'oscPct': 25.0, 'need': FLOW_NEED, 'days': SERIES_DAYS, 'asked': 1, 'missed': 0, 'reused': 0, 'cols': FLOW_COLS, 'rows': {u[0]: ['halt'] for u in uni}, 'raw': '원자료수급'}, 'newThing': '새항목', 'params': {'oscPct': 25.0, 'hidden': '숨은설정'}, 'counts': {'leaders': 1, 'hidden': '숨은집계'}, 'exportAsOf': {'tenDay': None, 'hidden': '숨은수출'},
                 'fetch': {'requests': 1, 'failures': 0, 'byHost': {'h': 1}, 'failedSamples': ['z']}, 'priceCheck': {'checked': 1, 'samples': []}, 'sources': []}
            d['market']['gaugeMarks'] = {'000001': 'ab12cd34'}
            o = public_copy(d)
            t = dump_json(o)
            for bad in ('98765', '43210', '비밀증권', '리포트제목', '요약', '55555', '61.7', '900', '"brokers"', '"fy"', '"m":', 'byHost', 'samples', '원자료수급', '새항목', 'newThing', 'gaugeMarks', 'ab12cd34', 'hidden', '숨은'):
                self.assertNotIn(bad, t)
            x = o['stocks'][0]
            self.assertEqual((x['consensus']['status'], x['series']['price'], x['score3'], x['points']), ('up', [None, 100.0, 110.0], 45, {'consensus': 12, 'turn': None}))
            self.assertEqual(x['financials']['text'], '2025-12 영업·순이익 흑자, 부채비율 200% 미만')
            th = o['market']['themes'][0]
            self.assertEqual(th, {'id': '1', 'name': 't', 'n': 12, 'up': [90], 'r': [5.5, 5.6], 'ind': [0]})      # 기업이 두 곳뿐인 업종은 이름도 싣지 않는다
            self.assertEqual([o['market']['themes'][1][k] for k in ('n', 'up', 'ind')], [None, [None] * 4, [0]])      # 작은 테마는 종목 수도 싣지 않는다
            self.assertEqual(o['market']['index'], {'KOSPI': [100.0, 102.5]})
            self.assertEqual(len(o['flow']['rows']), 12)
            self.assertEqual([public_copy(dict(d, flow=x))['flow'] for x in (None, {'ver': 0}, dict(d['flow'], rows={**d['flow']['rows'], '999990': ['halt']}), dict(d['flow'], oscPct=30.0))], [None] * 4)
            # 7판 칸은 허용 목록에 있어 그대로 실리고, 없던 칸은 만들지 않는다
            self.assertEqual([k in o for k in ('flow5', 'asOf')], [False, False])
            f5, at = {'ver': 1, 'asOf': '2026-12-30', 'rows': {uni[3][0]: [55, None, 0]}}, {'kr': {'flow': {'date': '2026-12-30', 'final': True}}}
            o7 = public_copy(dict(d, flow5=dict(f5, raw='원자료수급'), asOf=at, flowDate='2026-12-30', osc5d=1))
            self.assertEqual((o7['flow5'], o7['asOf'], 'osc5d' in o7, v7_lost(dict(d, flow5=f5, asOf=at), o7)), (f5, at, False, []))
            self.assertEqual([public_copy(dict(d, flow5=x, flowDate='2026-12-30'))['flow5'] for x in (None, dict(f5, asOf='2026-12-29'), dict(f5, rows={'999990': [1, 1, 0]}))], [None] * 3)
            self.assertEqual(v7_lost(dict(d, flow5=f5, asOf=at), dict(o7, flow5=None, asOf=None)), ['5일합 수급', '자료별 기준일'])
            self.assertIn('m', d['market']['themes'][0])      # 원본은 그대로 둔다
            self.assertEqual(d['stocks'][0]['series']['price'][1], 200.0)

        def test_server_rejects_other_sites(self):
            import http.client
            import tempfile
            with tempfile.TemporaryDirectory() as d:
                run = Runner(d)
                run.begin = lambda: False                       # 실제 계산은 시작하지 않는다
                srv = Server(('127.0.0.1', 0), make_handler(run))
                threading.Thread(target=srv.serve_forever, daemon=True).start()
                port = srv.server_address[1]

                def ask(method, path, **h):
                    c = http.client.HTTPConnection('127.0.0.1', port, timeout=10)
                    try:
                        c.request(method, path, body='{}' if method == 'POST' else None, headers={k.replace('_', '-'): v for k, v in h.items()})
                        r = c.getresponse()
                        r.read()
                        return r.status
                    finally:
                        c.close()
                js, me = 'application/json', '127.0.0.1:{}'.format(port)
                try:
                    with contextlib.redirect_stderr(io.StringIO()):
                        got = [ask('GET', '/api/status'), ask('GET', '/api/status', Host='evil.example'), ask('POST', '/api/refresh', Content_Type=js, Origin='http://' + me),
                               ask('POST', '/api/refresh', Content_Type=js, Origin='https://evil.example'), ask('POST', '/api/refresh', Content_Type='text/plain; x=application/json')]
                finally:
                    srv.shutdown()
                    srv.server_close()
                self.assertEqual(got, [200, 403, 409, 403, 415])

        def test_gaps(self):
            self.assertEqual(expected_days(datetime(2027, 1, 4, 8, 17)), (20261230, 20261230))
            self.assertEqual(expected_days(datetime(2027, 1, 4, 11, 0)), (20261230, 20261230))
            self.assertEqual(expected_days(datetime(2027, 1, 4, 16, 0)), (20270104, 20261230))
            self.assertEqual(expected_days(datetime(2027, 1, 4, 19, 7)), (20270104, 20270104))
            ok = [{'consensus': {'covered': False, 'reason': '증권사 추정치 없음(커버리지 없음)'}, 'financials': {'year': '2025-12', 'op': 1.0, 'ni': None}}] * 10
            bad = [{'consensus': {'covered': False, 'reason': '조회 실패'}, 'financials': {'year': '2025-12', 'op': None, 'ni': None}}] * 10
            n = datetime(2027, 1, 4, 19, 7)
            self.assertEqual(find_gaps(n, 20270104, 20270104, ok, 260, 3, 600), [])
            self.assertEqual(find_gaps(datetime(2027, 1, 4, 11, 0), 20270104, 20261230, ok, 260, 0, 600), [])
            self.assertEqual(len(find_gaps(n, 20270104, 20261230, bad, 0, 600, 3)), 5)
            self.assertIn('1/4 종가', find_gaps(n, 20261230, 20261230, ok, 260, 0, 0)[0])

        def test_atomic_and_lock(self):
            import tempfile
            with tempfile.TemporaryDirectory() as d:
                p = os.path.join(d, 'a.json')
                atomic_write(p, '1')
                atomic_write(p, '2')
                self.assertEqual(open(p).read(), '2')
                self.assertEqual(os.listdir(d), ['a.json'])
                with ScanLock(d):
                    self.assertRaises(Busy, ScanLock(d).__enter__)
                self.assertEqual(os.listdir(d), ['a.json'])
    r = unittest.TextTestRunner(verbosity=2).run(unittest.defaultTestLoader.loadTestsFromTestCase(T))
    return 0 if r.wasSuccessful() else 1


def print_summary(d):
    c = d['counts']
    print('\n기준: 거래일 {} ({}) / 수급 확정 {} / 컨센서스 {} / 수출 {} · 월간 {}'.format(d['tradeDay'], d['session'], d['flowDate'], d['consensusAsOf'], d['exportAsOf']['tenDay'], d['exportAsOf']['monthly']))
    print('업종 {}개 중 {}개 비교, 2단계 {}종목 분석(변곡 {}, 깊은 빈집 {}), 소요 {}초, 조회 {}건 중 실패 {}건'.format(
        c['industries'], c['sectorsCompared'], c['stage2Analyzed'], c['turn'], c['deep'], d['elapsedSec'], d['fetch']['requests'], d['fetch']['failures']))
    if d.get('flow'):
        k, f = flow_counts(d['flow']), d['flow']
        print('모든 기업 수급: {}곳 중 {}곳 계산(변곡 {}, 깊은 빈집 {}, 과매도권 {}), 계산하지 못한 이유 {}, 새로 물은 횟수 {}, 받지 못한 곳 {}, 이어 쓴 곳 {}'.format(
            k['total'], k['valid'], k['turn'], k['deep'], k['zone'], k['byWhy'], f['asked'], f['missed'], f['reused']))
    print('\n[1단계] 주도업종')
    for r in d['sectors']:
        if r['leader']:
            print(' {:>2} {} 종합 {} | RS20 {} RS60 {} | 소르티노 {} | 20일 외 {} 기 {}억 ({}%) | {}'.format(r['rank'], r['name'], r['score'], r['rs20'], r['rs60'], r['sortino'], r['foreign20'], r['inst20'], r['flow20Pct'], r['quality']))
    st = {r['code']: r for r in d['stocks']}
    print('\n[3단계] 빈집 종목 우선순위')
    for x in d['picks'][:15]:
        r = st[x]
        print(' {:>2} [{}] {} {} ({}) {}점 | {} {}% | 컨센 {} | 수출 {}'.format(r['rank3'], r['grade'], r['code'], r['name'], r['sector'], r['score3'], r['status'], r['oscPct'],
                                                                    r['consensus'].get('status') or r['consensus'].get('reason'), r['export']['primary']['yoyPct'] if r['export']['primary'] else r['export']['note']))
    print('\n[참고] 수급 중립·강세:', ', '.join(st[x]['name'] for x in d['alternates']) or '없음')
    for w in d['warnings']:
        print(' ! ' + w)
    if d['fetch'].get('failedSamples'):
        print('실패한 조회: ' + ', '.join(k + (' ×{}'.format(n) if n > 1 else '') for k, n in Counter(d['fetch']['failedSamples']).most_common(15)))


def main():
    for s in (sys.stdout, sys.stderr):
        if hasattr(s, 'reconfigure'):
            s.reconfigure(encoding='utf-8', errors='replace')
    p = argparse.ArgumentParser(description='주도업종 → 수급 빈집 → 수출·컨센서스 3단계 스크리너(공개 데이터 전용)')
    p.add_argument('--mode', choices=['scan', 'serve', 'osc-check'])
    p.add_argument('--out-dir', default=os.path.join(HERE, 'data'))
    p.add_argument('--host', default='127.0.0.1')
    p.add_argument('--port', type=int, default=8765)
    p.add_argument('--open', action='store_true', help='서버를 켠 뒤 브라우저를 연다')
    p.add_argument('--self-test', action='store_true')
    for k, v in DEFAULTS.items():
        p.add_argument('--' + k.replace('_', '-'), type=float, default=None, help='기본 {:g}, 범위 {:g}~{:g}'.format(v, *LIMITS[k]))
    a = p.parse_args()
    if a.self_test:
        return self_test()
    if not a.mode:
        p.error('--mode 또는 --self-test가 필요합니다')
    a.out_dir = os.path.abspath(os.path.expanduser(a.out_dir))
    os.makedirs(a.out_dir, exist_ok=True)
    if a.mode == 'serve':
        return serve(a)
    if a.mode == 'osc-check':
        return osc_check(a)
    over = {k: getattr(a, k) for k in DEFAULTS if getattr(a, k) is not None}
    try:
        params(over)
    except ValueError as ex:
        p.error(str(ex))
    r = Runner(a.out_dir)
    r.begin()
    last = [0]

    def show(stage, pct, msg):
        if time.time() - last[0] > 2:
            last[0] = time.time()
            print('[{}/3] {:3.0f}% {}'.format(stage, pct, msg), file=sys.stderr, flush=True)
    d = r.run(over, show)
    if d is None:
        print('실패: ' + str(r.status()['error']), file=sys.stderr)
        return 1
    print_summary(d)
    return 0


if __name__ == '__main__':
    sys.exit(main())
