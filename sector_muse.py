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
from datetime import datetime, timedelta, timezone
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
ROT_HIST = 35              # 핵심 섹터와 종목 상태를 며칠 전부터 이어서 따지는가
ROT_GAUGE = 120            # 주식 비중을 며칠 전부터 이어서 따지는가
PASS, FAIL = 1.0, 0.0      # 섹터 소르티노 합격선, 핵심 섹터에서 빼는 선
W_STEP, W_GAP = 20, 12     # 주식 비중 단위(%), 계산값이 지금 비중과 이만큼(%p) 벌어져야 바꾼다
CORE_MAX, CORE_KEEP = 4, 8 # 핵심 섹터 수, 이 순위 밖으로 밀리면 뺀다
TARGETS, TARGET_VALUE = 5, 50.0      # 섹터마다 타겟 기업 수, 20일 평균 거래대금 하한(억원)
EMPTY, FULL = 25.0, 75.0   # 수급이 비었다, 찼다고 보는 60일 백분위
ROT_SLOTS = 10             # 한 종목 한도 = 주식 비중 ÷ 이 값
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

    def fetch(self, url, post=None, headers=None, tries=3, timeout=15, label=None, quiet=False, check=None):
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
                time.sleep(pause * a)
            pause = 0.6
            try:
                body = self.read(url, post.encode('utf-8') if post is not None else None, h, timeout).decode('utf-8', 'replace')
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


def classify_osc(osc, f, osc_pct):
    """2단계 판정: turn(빈집 변곡), deep(깊은 빈집), zone(과매도권이지만 두 조건 미달), none."""
    w = osc[-OSC_WINDOW:]
    t = osc[-1]
    p = pct_rank(w, t)
    m = mean(w)
    sd = math.sqrt(mean([(x - m) ** 2 for x in w]))
    p3 = min(pct_rank(w, x) for x in osc[-3:])
    rising = osc[-1] > osc[-2]
    flip = None
    for k in range(3):   # 최근 1~3거래일 안에 순매도 → 순매수로 바뀌고 이후 합계도 순매수
        if f[-1 - k] > 0 and f[-2 - k] <= 0 and sum(f[len(f) - 1 - k:]) > 0:
            flip = k + 1
            break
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
            fails.append('오실레이터가 0 이상(수급이 이미 들어온 상태)')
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
        s['thin'] = t.get('thin')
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
    y = parse_yahoo(ctx.fetch_json(yahoo_url(st, cal), label='야후 일봉 ' + st['name']) or {})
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
                out[d['itemCode']] = {'day': str(d.get('localTradedAt') or '')[:10], 'px': px, 'prev': px - chg if chg is not None else None, 'vol': num(d.get('accumulatedTradingVolumeRaw')) or 0.0,
                                      'halt': (d.get('tradeStopType') or {}).get('name') not in ('TRADING', None)}
    return out


def load_flows(ctx, st, pages, today_ok):
    """일별 외국인·기관 순매수 주식 수. 확정되지 않은 당일 행은 today_ok일 때만 쓴다."""
    rows = st.get('flow') or {}
    done = st.get('flowPages', 0)
    while done < pages:
        cur = min(rows) if rows else None
        u = NAVER + 'stock/{}/trend?pageSize=60'.format(st['code']) + ('&bizdate={}'.format(cur) if cur else '')
        j = ctx.fetch_json(u, label='네이버 수급 ' + st['name'])
        if j is None:
            st['flowFail'] = True
            break
        done += 1
        before = len(rows)
        for r in j if isinstance(j, list) else []:
            f, o = num(r.get('foreignerPureBuyQuant')), num(r.get('organPureBuyQuant'))
            d = int(r.get('bizdate') or 0)
            if d and f is not None and o is not None and (d < ymd(now_kst()) or today_ok):
                rows[d] = (f, o)
        if len(rows) == before or len(j) < 60:
            done = max(done, pages)
    st['flow'] = rows
    st['flowPages'] = done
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
    at = cal.index(P['flowDate']) + 1
    for end in sorted({n - t for t in range(1, HIST_DAYS + 1)} | {at - t for t in range(ROT_HIST)}):
        if end not in ranks:
            ranks[end] = rank_order([x['score'] for x in score_sectors(P, [sector_features(P, c, end) for c in calc])])
    hist = [ranks[n - t] for t in range(HIST_DAYS, -1, -1)]
    P['calc'], P['ranks'] = calc, ranks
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
    need = [s for s in stocks if s.get('flowPages', 0) < pages]

    def bars(s):
        return load_bars(ctx, s, cal, live)

    def fl(s):
        return load_flows(ctx, s, pages, P['todayFlowOk'])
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
        if x['halt']:
            why = '거래정지'
        elif not x['last']:
            why = '시세 조회 실패'
        elif x['stale']:
            why = '{} 종가를 받지 못함'.format(dash(P['cal'][-1]))
        elif x['avgValue'] < P['min_value']:
            n = sum(1 for v in x['close'][-20:] if v)
            why = '20일 평균 거래대금 {:.1f}억(기준 {:g}억 미만{})'.format(x['avgValue'], P['min_value'], '' if n >= 15 else ', 시세가 있는 날 {}일'.format(n))
        elif not x['flow']:
            why = '수급 조회 실패'
        elif P['flowDate'] not in x['flow']:
            why = '수급 확정일이 {}로 기준일({})과 다름'.format(dash(max(x['flow'])), dash(P['flowDate']))
        else:
            first = min(x['flow'])
            use = [d for d in days if d >= first]
            miss = sum(1 for d in use if d not in x['flow'])
            if len(use) < OSC_WINDOW + 20:
                why = '수급 이력 {}일(최소 {}일 필요: 신규 상장 등)'.format(len(use), OSC_WINDOW + 20)
            elif miss > 5:
                why = '수급 기록이 {}일 비어 있음'.format(miss)
        if why:
            excluded.append({'code': x['code'], 'name': x['name'], 'sector': x['sector'], 'reason': why})
            continue
        ff = [x['flow'].get(d, (0.0, 0.0))[0] / x['shares'] * 100 for d in use]
        oo = [x['flow'].get(d, (0.0, 0.0))[1] / x['shares'] * 100 for d in use]
        f = [a + b for a, b in zip(ff, oo)]
        macd, sig, osc = flow_oscillator(f)
        c = classify_osc(osc, f, P['osc_pct'])
        s5, s20 = flow_sums(x, use[-5:]), flow_sums(x, use[-20:])
        cl = [v for v in x['close'] if v]
        px = [x['closeBy'].get(d) for d in use[-SERIES_DAYS:]]      # 그림의 가로축은 수급 확정일까지의 거래일
        rows.append({
            'code': x['code'], 'name': x['name'], 'market': x['market'], 'sector': x['sector'], 'sectorId': x['sectorId'],
            'price': rnd(x['last'], 1), 'priceSrc': x['priceSrc'], 'capEok': rnd(x['cap'], 0), 'avgValueEok': rnd(x['avgValue'], 1),
            'ret1': rnd(ret_n(x['close'], 1)), 'ret5': rnd(ret_n(x['close'], 5)), 'ret20': rnd(ret_n(x['close'], 20)), 'ret60': rnd(ret_n(x['close'], 60)),
            'fromHigh60': rnd((cl[-1] / max(cl[-60:]) - 1) * 100),
            'streakForeign': streak(ff[-HIST_DAYS:]), 'streakInst': streak(oo[-HIST_DAYS:]), 'streakBoth': streak(f[-HIST_DAYS:]),
            'status': c['status'], 'osc': rnd(c['osc'], 5), 'oscPrev': rnd(osc[-2], 5), 'oscPct': rnd(c['pct'], 1), 'oscPct3': rnd(c['pct3'], 1), 'oscZ': rnd(c['z']),
            'macd': rnd(macd[-1], 5), 'signal': rnd(sig[-1], 5), 'rising': c['rising'], 'flipDays': c['flipDays'], 'turnReasons': c['reasons'], 'failReasons': c['fails'],
            'foreign5': rnd(s5[2], 1), 'inst5': rnd(s5[3], 1), 'flow5Pct': rnd((s5[0] + s5[1]) / x['shares'] * 100, 3),
            'foreign20': rnd(s20[2], 1), 'inst20': rnd(s20[3], 1), 'flow20Pct': rnd((s20[0] + s20[1]) / x['shares'] * 100, 3),
            # signal = macd - osc. 자료 크기를 줄이려고 따로 싣지 않는다
            'series': {'osc': [rnd(v, 4) for v in osc[-SERIES_DAYS:]], 'macd': [rnd(v, 4) for v in macd[-SERIES_DAYS:]], 'flowPct': [rnd(v, 3) for v in f[-SERIES_DAYS:]], 'price': [rnd(v, 1) for v in px]},
            'flags': list(warns.get(x['code'], [])), '_st': x})
    order = {'turn': 0, 'deep': 1, 'zone': 2, 'none': 3}
    rows.sort(key=lambda r: (order[r['status']], r['oscPct'], r['code']))
    return rows, excluded


# =====================================================================
# 로테이션: 시장 추세 → 주식 비중 → 핵심 섹터 → 타겟 기업
# =====================================================================
# 화면 규칙 그대로 과거에 적용한 결과(2027-01-01 시험). 현재 상장 종목만으로 한 시험이라 실제보다 좋게 나올 수 있다.
# year는 연 수익률 %, fall은 최대 낙폭 %. range는 비중 단위·자리 수를 바꾼 tries가지 설정의 연 수익률 범위다.
ROT_CHECK = {
    'market': {'from': '2017-11-13', 'to': '2026-12-30', 'year': 14.4, 'fall': -22.6, 'holdYear': 12.6, 'holdFall': -50.5, 'avgWeight': 51},
    'stock': {'from': '2022-06-27', 'to': '2026-12-30', 'trades': 529, 'win': 39, 'mean': 0.86, 'median': -1.53, 'days': 6.6, 't': 1.3, 'year': 9.1, 'fall': -15.1, 'kospiYear': 19.2, 'kospiFall': -48.5, 'range': [5.1, 16.4], 'tries': 10}}
ROT_RULES = {'ver': 4, 'pass': PASS, 'fail': FAIL, 'step': W_STEP, 'gap': W_GAP, 'coreMax': CORE_MAX, 'coreKeep': CORE_KEEP, 'targets': TARGETS, 'valueEok': TARGET_VALUE, 'empty': EMPTY, 'full': FULL, 'slots': ROT_SLOTS, 'histDays': ROT_HIST}


def sortino_mark(r, rf):
    """합격 판정에 쓰는 소르티노. 하방변동이 없어 비율을 낼 수 없으면 무위험수익률을 넘었는지로 +∞/-∞를 준다."""
    s = sortino(r, rf)
    if s['ratio'] is not None:
        return s['ratio']
    return float('inf') if s['annRet'] is not None and s['annRet'] > rf else float('-inf')


def weight_raw(share, above):
    """합격 비율(0~1)과 코스피가 웃도는 이동평균선 수(0~3) → 주식 비중 계산값(%)."""
    return (clip((share - 0.2) / 0.4, 0, 1) + above / 3.0) * 50


def weight_path(raw, start=None):
    """W_STEP 단위로 반올림한 비중. 계산값이 지금 비중에서 W_GAP 이상 벌어진 날만 바꿔 잦은 변경을 막는다. start=(번호, 비중)이면 그날 값을 이어받는다."""
    cur, out = None, []
    for t, x in enumerate(raw):
        if start and t == start[0]:
            cur = start[1]
        elif cur is None or abs(x - cur) >= W_GAP - 1e-9:
            cur = int(x / W_STEP + 0.5 + 1e-9) * W_STEP
        out.append(cur)
    return out


def trend_name(share):
    return '상승' if share >= 0.6 else '중립' if share >= 0.4 else '하락'


def core_path(days, start=None):
    """날마다 [(순위, 소르티노), …](업종 순서 고정) → 날마다 핵심 섹터 번호 목록.

    이미 들어온 섹터는 순위 CORE_KEEP 안이고 소르티노가 FAIL 이상이면 유지하고, 빈자리만 합격한 섹터로 순위대로 채운다. start=(번호, 섹터 번호들)이면 그날 값을 이어받는다.
    """
    cur, out = [], []
    for t, row in enumerate(days):
        if start and t == start[0]:
            cur = list(start[1])
            out.append(list(cur))
            continue
        cur = [i for i in cur if row[i][0] <= CORE_KEEP and row[i][1] >= FAIL]
        for i in sorted(range(len(row)), key=lambda i: row[i][0]):
            if len(cur) >= CORE_MAX or row[i][0] > CORE_KEEP:
                break
            if i not in cur and row[i][1] >= PASS:
                cur.append(i)
        out.append(list(cur))
    return out


def flat():
    """보유 없음. at: 산 날 번호(체결일), left: 남은 비율, size: 산 금액(전체 투자금의 %), out: 팔기로 한 이유, cut: 절반 팔기로 함(둘 다 다음 거래일에 체결되기 전까지)."""
    return {'at': None, 'left': 0.0, 'size': 0.0, 'out': None, 'cut': False}


def step(days, t, h):
    """종목 하나의 t번째 날 저녁 판단 (할 일, 이유). 보유 상태 h를 그날까지 넘긴다. 사기는 후보로만 돌려준다(한도는 portfolio가 본다).

    days: 날마다 {fill: 수급 채움 0~100, rise/fall: 오실레이터가 전날보다 오름/내림, neg: 오실레이터 음수, above/below: 20일선 위/아래, traded: 그날 거래됨,
    core: 핵심 섹터, open: 주식 비중 > 0, block: 투자경고 등, target: 그날의 타겟 기업}.
    타겟 여부와 경고는 새로 살 때만 본다. 산 뒤에는 타겟에서 밀려도 팔기 신호까지 이어서 따진다.
    """
    x = days[t]
    if not x.get('traded', True):
        if h['at'] == t:             # 사기로 한 날 거래가 없었으면 사지 못한 것이다
            h.update(flat())
        elif h['out']:               # 팔기로 한 날 거래가 없었으면 다음 거래일로 미룬다
            return 'sell', h['out']
    elif h['out']:
        h.update(flat())
    else:
        h['cut'] = False
    f3 = [d['fill'] for d in days[max(0, t - 2):t + 1] if d['fill'] is not None]
    known = x['fill'] is not None
    turned = known and min(f3) <= EMPTY and x['neg'] and x['rise']
    if h['at'] is not None:
        why = None
        if not x['core']:
            why = 'sector'
        elif x.get('below', x['above'] is False):
            why = 'trend'
        elif not x['open']:
            why = 'closed'
        if why:
            if h['cut']:             # 절반도 아직 못 판 상태에서 모두 팔기로 바뀌었다
                h.update(left=1.0, cut=False)
            h['out'] = why
            return 'sell', why
        if h['cut']:
            return 'trim', 'full'
        if h['left'] == 1 and known and max(f3) >= FULL and x.get('fall', not x['rise']):
            h.update(left=0.5, cut=True)
            return 'trim', 'full'
        return 'hold', 'nodata' if not known or x['above'] is None else 'half' if h['left'] < 1 else 'trend'
    if not x['core']:
        return 'wait', 'sector'
    if not x.get('target', True):
        return 'wait', 'outside'
    if not known or x['above'] is None:
        return 'wait', 'nodata'
    if x['block']:
        return 'wait', 'block'
    if turned and x['above']:
        return ('buy', 'turn') if x['open'] else ('ready', 'closed')
    return 'wait', 'below' if turned else ('zero' if x['rise'] else 'falling') if x['fill'] <= EMPTY else 'full' if x['fill'] >= FULL else 'middle'


def rotate(days, start=None):
    """한도를 빼고 종목 하나만 따질 때. start=(번호, 산 날 번호 또는 None, 남은 비율)이면 그날 저녁의 상태를 이어받는다."""
    h, res = flat(), None
    for t in range(len(days)):
        if start and t <= start[0]:
            h.update(at=start[1], left=start[2])
            continue
        act, why = step(days, t, h)
        res = {'act': act, 'why': why, 'at': h['at'], 'left': h['left']}
        if act == 'buy':
            h.update(at=t + 1, left=1.0)
    return res


def portfolio(plan, weights, first=0, held=None, reserve=0.0, on_day=None):
    """규칙대로 굴린 한 계좌. 저녁에 신호를 보고 다음 거래일 종가에 체결한 것으로 본다 → {종목: (할 일, 이유, 보유 상태)}.

    plan: [(종목, days, 날마다의 사는 순서 또는 None)]. 팔 것을 먼저 빼고, 한 종목에 비중/ROT_SLOTS씩 순서대로 사되 가진 금액과 합쳐 비중을 넘으면 사지 않는다('limit').
    first: 이 날부터 따진다. held: 그 전날 저녁의 보유 상태. reserve: 자료가 없어 plan에 넣지 못한 보유 금액(%).
    """
    st = {c: dict((held or {}).get(c) or flat()) for c, _, _ in plan}
    res = {}
    for t in range(first, len(weights)):
        res = {c: step(d, t, st[c]) for c, d, _ in plan}
        used, z = reserve + sum(h['size'] * h['left'] for h in st.values() if h['at'] is not None and not h['out']), weights[t] / float(ROT_SLOTS)
        for c in sorted((c for c, r in res.items() if r[0] == 'buy'), key=lambda c, o={c: o for c, _, o in plan}: o[c][t]):
            if used + z > weights[t] + 1e-9:
                res[c] = ('wait', 'limit')
            else:
                used += z
                st[c] = {'at': t + 1, 'left': 1.0, 'size': z, 'out': None, 'cut': False}
        if on_day:
            on_day(t, res, st)
    return {c: res[c] + (st[c],) for c in res}


def flow_osc(P, x):
    """(거래일 목록, 일별 순매수 비율, 오실레이터). 수급이 없거나 이력이 모자라면 None."""
    if not x['flow']:
        return None
    first = min(x['flow'])
    use = [d for d in P['flowDays'] if d >= first]
    if len(use) < OSC_WINDOW + 20 or sum(1 for d in use if d not in x['flow']) > 5:
        return None
    f = [sum(x['flow'].get(d, (0.0, 0.0))) / x['shares'] * 100 for d in use]
    return use, f, flow_oscillator(f)[2]


def carried(x):
    """거래가 없던 날은 앞 종가를 이어 쓴 일별 종가."""
    out, last = [], None
    for c in x['close']:
        last = c or last
        out.append(last)
    return out


def pick_targets(stocks, t):
    """t번째 거래일 저녁 기준 타겟 기업: 상장 40거래일 이상, 20일 평균 거래대금 하한을 넘는 기업 가운데 시가총액 상위."""
    v = []
    for x in stocks:
        last = next((c for c in reversed(x['close'][:t + 1]) if c), None)
        value = mean([(c or 0) * q for c, q in zip(x['close'][max(0, t - 19):t + 1], x['vol'][max(0, t - 19):t + 1])]) / 1e8
        if last and value >= TARGET_VALUE and sum(1 for c in x['close'][max(0, t - 59):t + 1] if c) >= 40:
            v.append((-last * x['shares'], x['code']))
    return [c for _, c in sorted(v)[:TARGETS]]


def blocked_on(flags, day, undated=False):
    """투자경고·위험이 그날 이미 지정돼 있었는가. 지정일을 모르면 undated를 따른다(과거에는 적용하지 않는다)."""
    days = [re.sub(r'\D', '', str(w.get('date') or '')) for w in flags if w['level'] == 'block']
    return any(int(d) <= day if len(d) == 8 else undated for d in days)


def target_days(P, x, core, opened, pick, flags, act_day):
    """종목 하나의 최근 ROT_HIST 거래일 판단 재료. core·opened·pick은 날마다의 핵심 섹터 여부, 주식 비중 > 0 여부, 타겟 여부. act_day는 신호를 따를 날."""
    cal = P['cal']
    e = cal.index(P['flowDate'])
    held = carried(x)[:e + 1]
    fo, fill, osc = flow_osc(P, x), {}, {}
    if fo:
        use, _, o = fo
        for i in range(OSC_WINDOW - 1, len(use)):
            fill[use[i]] = pct_rank(o[i - OSC_WINDOW + 1:i + 1], o[i])
        osc = dict(zip(use, o))

    def gap(i):      # 20일 평균선과의 거리(%)
        w = held[i - 19:i + 1]
        return (held[i] / mean(w) - 1) * 100 if len(w) == 20 and all(w) else None
    days = []
    for k in range(ROT_HIST):
        i = e - ROT_HIST + 1 + k
        d, p, g, on = cal[i], cal[i - 1], gap(i), bool(x['close'][i])
        ok = d in fill and p in osc and all(c in x['flow'] for c in cal[i - 3:i + 1])      # 최근 수급이 빠졌으면 0으로 보지 않고 판단을 미룬다
        days.append({'fill': fill[d] if ok else None, 'rise': ok and osc[d] > osc[p], 'fall': ok and osc[d] < osc[p], 'neg': ok and osc[d] < 0,
                     'above': g > 0 if on and g is not None else None, 'below': on and g is not None and g < 0, 'traded': on, 'core': core[k], 'open': opened[k], 'target': pick[k],
                     'block': blocked_on(flags, act_day if k == ROT_HIST - 1 else d, k == ROT_HIST - 1)})
    return {'days': days, 'fo': fo, 'fill': fill, 'osc': osc, 'held': held, 'gap': gap(e)}


def target_row(P, x, sec, q, pick, flags, act, why, h):
    """타겟 기업 한 줄. q는 target_days의 결과, h는 보유 상태(at은 거래일 번호)."""
    cal, fo, days = P['cal'], q['fo'], q['days']
    e = cal.index(P['flowDate'])
    own = h['at'] is not None and h['at'] <= e
    buy = q['held'][h['at']] if own else None
    s5 = flow_sums(x, P['flowDays'][-5:]) if fo else None
    show, known = P['flowDays'][-SERIES_DAYS:], days[-1]['fill'] is not None
    pct = dict(zip(fo[0], fo[1])) if fo else {}

    def got(src, d, n):
        return rnd(src.get(d), n) if d in x['flow'] else None
    return {
        'code': x['code'], 'name': x['name'], 'market': x['market'], 'sectorId': sec['id'], 'sector': sec['name'], 'pick': pick, **now_part(x),
        'act': act, 'why': why, 'left': h['left'] if own else None, 'since': dash(cal[h['at']]) if own else None, 'sinceRet': rnd((q['held'][e] / buy - 1) * 100) if buy else None,
        'fill': rnd(days[-1]['fill'], 0), 'fillPrev': rnd(days[-2]['fill'], 0), 'rise': days[-1]['rise'] if known else None, 'ma20Gap': rnd(q['gap'], 1),
        'foreign5': rnd(s5[2], 1) if fo else None, 'inst5': rnd(s5[3], 1) if fo else None, 'flow5Pct': rnd((s5[0] + s5[1]) / x['shares'] * 100, 3) if fo else None,
        'series': {'osc': [got(q['osc'], d, 4) for d in show], 'flowPct': [got(pct, d, 3) for d in show], 'price': [rnd(x['closeBy'].get(d), 1) for d in show], 'fill': [got(q['fill'], d, 0) for d in show]},
        'flags': flags}


def lost_row(P, code, v, act, why, flags):
    """보유 중인데 업종 목록이나 시세에서 사라진 기업. 말없이 지우지 않고 아는 것만 적어 남긴다."""
    none = [None] * len(P['flowDays'][-SERIES_DAYS:])
    return dict({k: None for k in ('price', 'capEok', 'avgValueEok', 'ret1', 'ret5', 'ret20', 'ret60', 'sinceRet', 'fill', 'fillPrev', 'rise', 'ma20Gap', 'foreign5', 'inst5', 'flow5Pct')},
                code=code, name=v['name'], market=v['market'], sectorId=v['sectorId'], sector=v['sector'], pick=False, act=act, why=why, left=v['left'], since=v['since'],
                series={k: list(none) for k in ('osc', 'flowPct', 'price', 'fill')}, flags=flags)


def now_part(x):
    """장중에도 새로 바뀌는 값: 현재가와 기간 등락률."""
    return {'price': rnd(x['last'], 1), 'capEok': rnd(x['cap'], 0), 'avgValueEok': rnd(x['avgValue'], 0), 'ret1': rnd(ret_n(x['close'], 1)), 'ret5': rnd(ret_n(x['close'], 5)), 'ret20': rnd(ret_n(x['close'], 20)), 'ret60': rnd(ret_n(x['close'], 60))}


def carry_state(P, old):
    """직전 결과에서 이어받을 상태 {t: 거래일 번호, cores, weight, held: {종목코드: 보유 상태}, raw}. 없거나 오래됐으면 None.

    최근 35일만 다시 따지면 오래 들고 있던 기업이 팔기 신호 없이 사라질 수 있어, 전날 저녁의 상태에서 하루씩 이어 간다.
    같은 날 다시 계산할 때는 그 결과가 쓴 바로 전 상태(base)를 쓴다.
    """
    cal, e = P['cal'], P['cal'].index(P['flowDate'])
    try:
        if old['rules'] != ROT_RULES:
            return None
        b = old['base'] if old['asOf'] == dash(cal[e]) else {'asOf': old['asOf'], 'cores': [c['id'] for c in old['cores']], 'weight': old['weight'], 'held': old['held']}
        t = cal.index(int(b['asOf'].replace('-', '')))
        if not e - ROT_HIST + 2 < t < e:
            return None
        held = {}
        for k, v in b['held'].items():
            day = int(v['since'].replace('-', '')) if v['since'] else cal[t + 1]      # since가 비어 있으면 그날 저녁에 사기로 한 것
            held[k] = dict(v, at=next(i for i, d in enumerate(cal) if d >= day), left=float(v['left']), size=float(v['size']), cut=bool(v['cut']), since=dash(day))
        return dict(t=t, cores=list(b['cores']), weight=int(b['weight']), held=held, raw=b)
    except (KeyError, TypeError, ValueError, AttributeError, IndexError, StopIteration):
        return None


def kept_rotation(ctx, P, old, by, warns, live):
    """수급이 확정된 날 저녁에 정한 판단을 다음 수급이 확정될 때까지 그대로 쓴다(밤, 휴일, 개장 전, 장중). 시총·거래량·구성 변화로 신호가 흔들리지 않게 하려는 것이다.

    현재가와 경고만 새로 바꾸고, 새로 경고가 붙은 기업의 사기 신호는 거둔다. 이어 쓸 수 없으면 None.
    """
    if max(P['cal'][-1], ymd(now_kst())) <= P['flowDate'] or not isinstance(old, dict) or old.get('asOf') != dash(P['flowDate']) or old.get('rules') != ROT_RULES or not isinstance(old.get('rows'), list):
        return None
    stocks = {x['code']: x for s in by.values() for x in s['stocks']}
    prepare_stocks(ctx, P, [stocks[r['code']] for r in old['rows'] if r['code'] in stocks], 1, live, 2, 62, 63)
    rows = []
    for r in old['rows']:
        r, x = dict(r, flags=list(warns.get(r['code'], []))), stocks.get(r['code'])
        r.update(now_part(x) if x and x['last'] and not x['stale'] else {k: None for k in ('price', 'ret1', 'ret5', 'ret20', 'ret60')})
        if r['act'] in ('buy', 'ready') and blocked_on(r['flags'], int(old['actOn'].replace('-', '')), True):
            r['act'], r['why'] = 'wait', 'block'
        rows.append(r)
    stop = {r['code'] for r in rows if r['why'] == 'block'}
    return dict(old, rows=rows, held={k: v for k, v in old['held'].items() if k not in stop}, check=ROT_CHECK)


def rotation_view(ctx, P, rows1, by, warns, live, old=None):
    """수급이 확정된 마지막 거래일 저녁 기준. 장중에도 판단이 바뀌지 않게 그날까지의 값만 쓴다."""
    cal, calc, kc = P['cal'], P['calc'], P['bench']['KOSPI']['closes']
    e = cal.index(P['flowDate'])
    kept = kept_rotation(ctx, P, old, by, warns, live)
    if kept:
        return kept
    if e - ROT_HIST + 1 < 120:
        raise ScanError('코스피 이력이 {}거래일뿐이라 추세와 비중을 이어서 따질 수 없습니다'.format(e + 1))
    span = range(max(120, P['lookback'], e - ROT_GAUGE + 1), e + 1)
    so = {t: [sortino_mark(c['ret'][:t][-P['lookback']:], P['rf']) for c in calc] for t in span}
    share = {t: sum(1 for x in so[t] if x >= PASS) / float(len(calc)) for t in span}
    line = {t: [kc[t] / mean(kc[t - w + 1:t + 1]) - 1 for w in (20, 60, 120)] for t in span}
    raw = [weight_raw(share[t], sum(1 for g in line[t] if g > 0)) for t in span]
    base = carry_state(P, old)
    w = weight_path(raw, base and (base['t'] - span[0], base['weight']))
    weight = dict(zip(span, w))
    win = range(e - ROT_HIST + 1, e + 1)
    at = {c['id']: i for i, c in enumerate(calc)}
    path = core_path([list(zip(P['ranks'][t + 1], so[t])) for t in win], base and (base['t'] - win[0], [at[c] for c in base['cores'] if c in at]))
    name = {r['id']: r for r in rows1}
    opened = [weight[t] > 0 for t in win]
    now, dropped = path[-1], []
    for k in range(ROT_HIST - 1, ROT_HIST - 6, -1):        # 최근 5거래일 안에 빠지고 아직 돌아오지 않은 섹터
        for i in path[k - 1]:
            if i not in path[k] and i not in now and i not in [x[0] for x in dropped]:
                dropped.append((i, k))
    act_day = cal[e + 1] if e + 1 < len(cal) else next_trade_day(cal[e])
    first = base['t'] - win[0] + 1 if base else 0
    was, plan = base['held'] if base else {}, []
    for i in sorted({i for p in path[max(0, first - 1):] for i in p} | {at[v['sectorId']] for v in was.values() if v['sectorId'] in at}):      # 따질 날에 하루라도 핵심이었던 섹터에서, 하루라도 타겟이었거나 이미 들고 있는 기업
        sec = by[calc[i]['id']]
        ids = {x['code'] for x in sec['members']}
        m = sec['members'] + [x for x in sec['stocks'] if x['code'] in was and x['code'] not in ids]
        prepare_stocks(ctx, P, m[len(sec['members']):], 2, live, 2, 62, 63)
        day = [pick_targets([x for x in sec['members'] if x['last'] and not x['stale'] and not x['halt']], t) if k >= first and i in path[k] else [] for k, t in enumerate(win)]
        plan += [(i, x, day) for x in m if x['last'] and (x['code'] in was or any(x['code'] in v for v in day))]
    prepare_stocks(ctx, P, [x for _, x, _ in plan], 2, live, 2, 62, 63)
    made, seen = [], {x['code'] for _, x, _ in plan}
    for i, x, day in plan:
        flags = list(warns.get(x['code'], []))
        q = target_days(P, x, [i in p for p in path], opened, [x['code'] in v for v in day], flags, act_day)
        made.append((i, x, q, [(path[k].index(i), v.index(x['code'])) if x['code'] in v else None for k, v in enumerate(day)], flags))
    lost = {c: v for c, v in was.items() if c not in seen and not v['out']}
    done = portfolio([(x['code'], q['days'], o) for _, x, q, o, _ in made], [weight[t] for t in win], first, {c: {'at': v['at'] - win[0], 'left': v['left'], 'size': v['size'], 'out': v['out'], 'cut': v['cut']} for c, v in was.items()},
                     sum(v['size'] * v['left'] for v in lost.values()))
    rows, held = [], {}
    for i, x, q, o, flags in made:
        act, why, h = done[x['code']]
        h = dict(h, at=None if h['at'] is None else h['at'] + win[0])
        r = target_row(P, x, {'id': calc[i]['id'], 'name': name[calc[i]['id']]['name']}, q, o[-1] is not None, flags, act, why, h)
        if h['at'] is not None:
            held[x['code']] = {'since': r['since'], 'left': h['left'], 'size': h['size'], 'out': h['out'], 'cut': h['cut'], 'name': x['name'], 'market': x['market'], 'sectorId': r['sectorId'], 'sector': r['sector']}
        if r['pick'] or act in ('hold', 'trim', 'sell'):
            rows.append(r)
    for c, v in lost.items():
        act, why = ('sell', 'sector') if v['sectorId'] not in [calc[i]['id'] for i in now] else ('hold', 'nodata') if opened[-1] else ('sell', 'closed')
        rows.append(lost_row(P, c, v, act, why, list(warns.get(c, []))))
        held[c] = dict({k: v[k] for k in ('since', 'left', 'size', 'cut', 'name', 'market', 'sectorId', 'sector')}, out=why if act == 'sell' else None)
    rows.sort(key=lambda r: -(r['capEok'] or 0))
    order = sorted(range(len(calc)), key=lambda i: P['ranks'][e + 1][i])

    def days_in(i):
        return next((k for k, p in enumerate(reversed(path)) if i not in p), ROT_HIST)

    def mark(x):
        return None if math.isinf(x) else rnd(x)
    return {
        'base': base and base['raw'], 'asOf': dash(cal[e]), 'actOn': dash(act_day), 'held': held,
        'weight': w[-1], 'weightPrev': w[-2], 'weightRaw': rnd(raw[-1], 0), 'weightDays': next((k for k, x in enumerate(reversed(w)) if x != w[-1]), len(w)),
        'weightBefore': next((x for x in reversed(w) if x != w[-1]), None), 'perStock': rnd(w[-1] / float(ROT_SLOTS), 1),
        'passed': sum(1 for x in so[e] if x >= PASS), 'total': len(calc), 'passPct': rnd(share[e] * 100, 1), 'trend': trend_name(share[e]),
        'lines': [{'days': n, 'gap': rnd(g * 100, 2), 'above': g > 0} for n, g in zip((20, 60, 120), line[e])],
        'hist': {'dates': [dash(cal[t]) for t in span][-60:], 'pass': [rnd(share[t] * 100, 1) for t in span][-60:], 'weight': w[-60:]},
        'marks': [[calc[i]['id'], mark(so[e][i]), so[e][i] >= PASS] for i in sorted(range(len(calc)), key=lambda i: -so[e][i])],
        'cores': [{'id': calc[i]['id'], 'rank': P['ranks'][e + 1][i], 'sortino': mark(so[e][i]), 'days': days_in(i)} for i in sorted(now, key=lambda i: P['ranks'][e + 1][i])],
        'next': [calc[i]['id'] for i in order if i not in now and so[e][i] >= PASS and P['ranks'][e + 1][i] <= CORE_KEEP],
        'dropped': [{'id': calc[i]['id'], 'date': dash(cal[win[k]]), 'rank': P['ranks'][win[k] + 1][i], 'sortino': mark(so[win[k]][i])} for i, k in dropped],
        'rows': rows, 'check': ROT_CHECK,
        'rules': ROT_RULES}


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

    def flow_pct(s, n):
        return rnd(sum(sum(s['flow'].get(d, (0.0, 0.0))) for d in fd[-n:]) / s['shares'] * 100, 2) if s.get('flow') and P['flowDate'] in s['flow'] else None
    rows = [[s['code'], s['name'], pos[s['indId']], 0 if s['market'] == 'KOSPI' else 1, rnd(s['cap'], 0), rnd(next((x for x in reversed(s['uc']) if x), None), 0)]
            + [rnd(s['ur'][n], 1) for n in PERIODS] + [rnd(s['uh'], 1), s['us'], rnd(s['val'], 0), flow_pct(s, 5), flow_pct(s, 20)] for s in uni]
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
    if block:
        g = 'X'
    elif ck['fin'] and hits == 3:
        g = 'A'
    elif ck['fin'] and hits == 2:
        g = 'B'
    else:
        g = 'C'
    r['grade'] = g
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
    picks = sorted((r for r in rows if r['status'] in ('turn', 'deep')), key=lambda r: ('ABCX'.index(r['grade']), -r['score3'], r['code']))
    alt = [r for r in rows if r['status'] not in ('turn', 'deep') and r['checks3']['consensus'] and r['checks3']['fin'] and r['checks3']['noWarning'] is not False
           and (r['checks3']['export'] or r['export']['kind'] in ('domestic', 'service'))]
    alt = sorted(alt, key=lambda r: (-r['score3'], r['code']))[:15]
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
    return st == 'OPEN' or not st.startswith('PRE') and at >= n.strftime('%Y-%m-%d')


def setup_market(ctx, P):
    k, q = load_index(ctx, 'KOSPI'), load_index(ctx, 'KOSDAQ')
    n = now_kst()
    hm = n.hour * 100 + n.minute
    if ymd(n) in k and (hm < 900 or hm < 1540 and not opened_today(ctx)):      # 아직 열리지 않은 오늘 칸은 버린다
        k.pop(ymd(n)), q.pop(ymd(n), None)
    if len(k) < 130:
        raise ScanError('KOSPI 지수 이력을 받지 못했습니다(받은 일수 {})'.format(len(k)))
    cal = sorted(k)
    P['cal'] = cal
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
    rotation = extra('로테이션 계산', rotation_view, ctx, P, rows1, by, warns, live, (read_json(os.path.join(out_dir, 'dashboard_data.json')) or {}).get('rotation'), screen='로테이션')

    def market_part():
        full = repair_universe(ctx, uni, P['cal'], live)
        return market_view(ctx, P, secs, rows1, full, early['themes'].result(), warns, live, early['flows'].result(), early['fx'].result(), early['us'].result())
    with ThreadPoolExecutor(max_workers=1) as side:      # 시장·테마 계산은 3단계 조회와 서로 기다릴 일이 없다
        job = side.submit(extra, '시장 상황 계산', market_part) if uni else None
        items, picks, alts = export_and_pick(ctx, P, secs, rows1, rows2, leaders, out_dir, early)
        if job and not job.done():
            ctx.progress(3, 98, '시장 상황·테마 집계')
        market = job.result() if job else None
    x = P['xchk']
    if x['mismatch']:
        ctx.warn('정규장 종가 대조: {}종목 중 {}종목에서 야후와 네이버 전일 기준가가 0.5% 넘게 다릅니다({})'.format(
            x['checked'], len(x['mismatch']), ', '.join(m['name'] for m in x['mismatch'][:5])))
    used = {m['code'] for r in rows1 for m in r['members']} | {r['code'] for r in rows2}
    nv = sum(1 for s in by.values() for m in s['stocks'] if m.get('priceSrc') == 'naver' and m['code'] in used)
    if nv:
        ctx.warn('{}종목은 야후 일봉이 비거나 틀려 네이버 일봉으로 보완했습니다(2026-09-14 이후 종가에 NXT 가격이 섞일 수 있음)'.format(nv))
    req, bad = sum(s['requests'] for s in ctx.stats.values()), sum(s['failures'] for s in ctx.stats.values())
    if bad:
        ctx.warn('조회 {}건 중 {}건 실패. 해당 항목은 "-"로 표시됩니다'.format(req, bad))
    cov = sum(1 for r in rows2 if r['consensus'].get('covered'))
    n = now_kst()
    cal = P['cal']
    gaps = find_gaps(n, cal[-1], P['flowDate'], rows2, len((market or {}).get('themes') or []), P.get('oldQuotes', 0), P.get('newQuotes', 0))
    if nv > len(used) * 0.3:
        gaps.append('야후 시세를 받지 못해 {}종목 중 {}종목은 네이버 종가로 계산했습니다. 네이버 종가에는 시간외 거래(NXT) 가격이 섞일 수 있습니다.'.format(len(used), nv))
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
        'rotation': rotation, 'market': market, 'sectors': rows1, 'excludedSectors': exc1, 'stocks': rows2, 'excludedStocks': exc2, 'picks': picks, 'alternates': alts,
        'exports': sorted(items.values(), key=lambda v: (v['freq'] == '월간 통계', -(v['yoyPct'] if v['yoyPct'] is not None else -1e9))),
        'priceCheck': {'checked': x['checked'], 'mismatched': len(x['mismatch']), 'samples': x['mismatch'][:10]},
        'fetch': {'requests': req, 'failures': bad, 'byHost': ctx.stats, 'failedSamples': ctx.failed[:30]},
        'warnings': ctx.warnings, 'gaps': gaps, 'oscCheck': read_json(os.path.join(out_dir, 'osc_check.json')),
        'sources': [
            {'what': '업종 분류·구성종목·관리종목·재무·공시·리포트', 'name': '네이버 증권', 'url': 'https://finance.naver.com/sise/sise_group.naver?type=upjong'},
            {'what': '기관·외국인 일별 순매수', 'name': '네이버 증권(확정 {})'.format(dash(P['flowDate'])), 'url': 'https://finance.naver.com/item/frgn.naver'},
            {'what': '정규장 일봉', 'name': 'Yahoo Finance(지수와 일부 종목 보완은 네이버)', 'url': 'https://finance.yahoo.com'},
            {'what': '컨센서스·목표주가', 'name': WISE_SRC + ' ' + (P['consensusAsOf'] or ''), 'url': 'https://navercomp.wisereport.co.kr'},
            {'what': '수출', 'name': '관세청 수출입무역통계', 'url': 'https://www.tradedata.go.kr'},
            {'what': '투자주의·경고·위험', 'name': ctx.krx_src, 'url': 'https://kind.krx.co.kr' if ctx.krx_src.startswith('KRX') else 'https://stock.naver.com/market/stock/kr/management/investmentAlert'}],
        'disclaimer': '공개 데이터 기반 정량 스크리닝 도구이며 매수 추천이 아닙니다.'}
    return data


THEME_TOP = 8
MIN_THEMES = 150      # 평소 260개 안팎


def rebase(p, d=2):
    """과거 시세를 첫 값=100으로 환산한다."""
    base = next((x for x in p if x), None)
    return [rnd(x / base * 100, d) if x and base else None for x in p]


def theme_top(mem, rets):
    """기간별 상위 종목. 네 기간을 합쳐도 구성종목의 3분의 2를 넘지 않게 개수를 줄인다(전체 구성이 드러나지 않게)."""
    order = [sorted(r, key=lambda i: -r[i]) for r in rets]
    limit = min(len(mem) - 1, max(3, len(mem) * 2 // 3))
    for k in range(THEME_TOP, 0, -1):
        top = [o[:k] for o in order]
        if len({i for t in top for i in t}) <= limit:
            return top
    keep = []
    for t in top:                       # 아주 작은 테마: 가까운 기간의 1위부터 한도까지만 싣는다
        keep += [i for i in t if i not in keep and len(keep) < limit]
    return [[i for i in t if i in keep] for t in top]


def public_copy(data):
    """공개 사이트용 사본. 계산 결과(수익률·순위·점수·방향)와 종가만 남기고 제3자 원자료는 뺀다.

    빼는 것: FnGuide 추정치·상향률·목표주가·투자의견·증권사 이름, 증권사 리포트 제목, 재무 금액, 종목·지수의 과거 시세(60일 전=100으로 환산), 테마 전체 구성종목(기간별 상위 일부와 업종별 집계만).
    """
    d = json.loads(dump_json(data))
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
        r['series']['price'] = rebase(r['series']['price'], 0)      # 1단위로 반올림해 과거 종가를 되살리지 못하게 한다
    m = d.get('market')
    if m:
        col ={k: i for i, k in enumerate(m['universe']['cols'])}
        rows = m['universe']['rows']
        rk = [col['r{}'.format(n)] for n in m['periods']]
        for t in m['themes']:
            mem = t.pop('m')
            t['n'] = len(mem)
            by = {}
            for i in mem:
                by.setdefault(rows[i][col['ind']], []).append(rows[i])
            t['ind'] = [[k, len(v)] + [rnd(mean(x), 1) if x else None for x in ([q[c] for q in v if q[c] is not None] for c in rk)] for k, v in sorted(by.items(), key=lambda kv: (-len(kv[1]), kv[0]))[:6]]
            t['top'] = theme_top(mem, [{i: rows[i][c] for i in mem if rows[i][c] is not None} for c in rk])
        m['index'] = {k: rebase(v) for k, v in (m.get('index') or {}).items()}
    d['fetch'] = {k: d['fetch'][k] for k in ('requests', 'failures')}
    d['priceCheck'].pop('samples', None)
    return d


def read_json(path):
    try:
        with open(path, encoding='utf-8') as f:
            return json.load(f)
    except (OSError, ValueError):
        return None


def csv_text(head, rows):
    b = io.StringIO()
    w = csv.writer(b, lineterminator='\r\n')
    w.writerow(head)
    for r in rows:
        w.writerow(['' if x is None else x for x in r])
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

        def test_rotation_weight(self):
            self.assertEqual([round(weight_raw(*x), 6) for x in ((0.1, 0), (0.2, 3), (0.4, 0), (0.6, 3), (0.9, 1))], [0, 50, 25, 100, round(50 + 50 / 3.0, 6)])
            self.assertEqual(weight_path([50, 51, 39]), [60, 60, 40])                # 정중앙은 올림, 12%p 넘게 벌어져야 바뀐다
            self.assertEqual(weight_path([23.5, 9.3, 8.1, 6.9, 18.0, 23.5]), [20, 20, 20, 0, 20, 20])
            self.assertEqual(weight_path([0, 100, 0]), [0, 100, 0])
            self.assertEqual([trend_name(x) for x in (0.0, 0.39, 0.4, 0.59, 0.6)], ['하락', '하락', '중립', '중립', '상승'])

        def test_rotation_sortino_mark(self):
            self.assertEqual(sortino_mark([0.01] * 20, 3.0), float('inf'))
            self.assertEqual(sortino_mark([0.01] * 5, 3.0), float('-inf'))           # 관측일 부족은 합격이 아니다
            r = [0.01, -0.02, 0.03, -0.01] * 5
            self.assertEqual(sortino_mark(r, 0.0), sortino(r, 0.0)['ratio'])

        def test_rotation_core_path(self):
            inf = float('inf')
            a = [(1, 2.0), (2, 0.5), (3, 1.0), (4, inf), (5, 1.5), (6, 1.2), (7, 3.0), (8, 3.0), (9, 5.0)]
            b = [(8, 0.0), (1, 1.0), (9, 2.0), (2, -0.1), (3, 1.5), (4, 1.2), (5, 3.0), (6, 3.0), (7, 5.0)]
            p = core_path([a, b])
            self.assertEqual(p[0], [0, 2, 3, 4])          # 2위는 소르티노 미달, 네 자리가 차면 멈춘다
            self.assertEqual(p[1], [0, 4, 1, 5])          # 8위·소르티노 0은 유지, 9위와 음수는 탈락, 빈자리는 순위대로
            self.assertEqual(core_path([[(9, 9.0), (1, 0.9)]]), [[]])

        def test_rotation_rules(self):
            def day(fill, rise, **k):
                return dict({'fill': fill, 'rise': rise, 'neg': fill is not None and fill < 50, 'above': True, 'core': True, 'open': True, 'block': False}, **k)

            def last(*d):
                s = rotate(list(d))
                return s['act'], s['why'], s['left']
            empty, turn, up, full, fade = day(10, False), day(20, True), day(50, True), day(90, True), day(80, False)
            self.assertEqual(last(empty), ('wait', 'falling', 0.0))
            self.assertEqual(last(empty, turn)[:2], ('buy', 'turn'))
            self.assertEqual(last(empty, turn, up), ('hold', 'trend', 1.0))
            self.assertEqual(rotate([empty, turn, up])['at'], 2)                      # 신호 다음 거래일 종가에 산다
            self.assertEqual(last(empty, turn, up, full, fade), ('trim', 'full', 0.5))
            self.assertEqual(last(empty, turn, up, full, fade, fade), ('hold', 'half', 0.5))      # 절반은 한 번만 판다
            self.assertEqual(last(empty, turn, up, dict(up, above=False))[:2], ('sell', 'trend'))
            self.assertEqual(last(empty, turn, up, dict(up, core=False))[:2], ('sell', 'sector'))
            self.assertEqual(last(empty, turn, dict(up, above=False), up)[:2], ('wait', 'middle'))      # 판 뒤에는 다시 신호를 기다린다
            self.assertEqual(last(empty, dict(turn, open=False))[:2], ('ready', 'closed'))
            self.assertEqual(last(empty, dict(turn, open=False), up)[:2], ('wait', 'middle'))           # 비중 0%에서는 산 것으로 치지 않는다
            self.assertEqual(last(empty, turn, dict(up, open=False))[:2], ('sell', 'closed'))            # 비중이 0%가 되면 모두 판다
            self.assertEqual(last(empty, dict(turn, block=True))[:2], ('wait', 'block'))
            self.assertEqual(last(empty, dict(turn, above=False))[:2], ('wait', 'below'))
            self.assertEqual(last(empty, dict(turn, neg=False))[:2], ('wait', 'zero'))
            self.assertEqual(last(empty, day(None, False))[:2], ('wait', 'nodata'))                      # 수급이 없으면 판정을 미룬다
            self.assertEqual(last(empty, turn, day(None, False))[:2], ('hold', 'nodata'))
            self.assertEqual(last(empty, turn, day(None, False, above=False))[:2], ('sell', 'trend'))    # 가격 규칙은 수급이 없어도 지킨다
            self.assertEqual(last(empty, dict(turn, target=False))[:2], ('wait', 'outside'))             # 그날 타겟이 아니면 사지 않는다
            self.assertEqual(last(empty, turn, dict(up, target=False, block=True))[:2], ('hold', 'trend'))      # 산 뒤에는 타겟에서 밀려도 이어서 본다
            self.assertEqual(last(day(5, False), day(5, False), day(5, False), day(40, True))[:2], ('buy', 'turn'))
            self.assertEqual(last(day(5, False), day(40, True, neg=False), day(40, True, neg=False), day(40, True))[:2], ('wait', 'middle'))    # 3일이 지난 바닥은 쓰지 않는다

        def test_rotation_carries_state(self):
            up = {'fill': 50, 'rise': True, 'neg': True, 'above': True, 'core': True, 'open': True, 'block': False}
            s = rotate([up, up, up], (1, -40, 0.5))
            self.assertEqual((s['act'], s['why'], s['at'], s['left']), ('hold', 'half', -40, 0.5))      # 창보다 먼저 산 기업도 이어서 본다
            self.assertEqual(rotate([up, up, dict(up, above=False)], (1, 2, 1.0))['act'], 'sell')
            self.assertEqual(rotate([dict(up, fill=10), dict(up, fill=20), up], (1, None, 0.0))['at'], None)
            self.assertEqual(weight_path([50, 50, 45, 20], (1, 40)), [60, 40, 40, 20])
            self.assertEqual(core_path([[(1, 2.0), (2, 0.5)]] * 3, (1, [1])), [[0], [1], [1, 0]])
            P = {'cal': list(range(20261001, 20261061)), 'flowDate': 20261060}
            old = {'rules': ROT_RULES, 'asOf': dash(20261059), 'weight': 60, 'cores': [{'id': '7'}], 'rows': [], 'held': {'A': {'since': None, 'left': 1.0, 'size': 6.0, 'out': None, 'cut': False}, 'B': {'since': dash(20261040), 'left': 0.5, 'size': 4.0, 'out': None, 'cut': True}}}
            b = carry_state(P, old)
            self.assertEqual((b['t'], b['cores'], b['weight'], b['held']['A']['at'], b['held']['B']['at'], b['held']['B']['left']), (58, ['7'], 60, 59, 39, 0.5))
            again = json.loads(json.dumps(dict(old, asOf=dash(20261060), base=b['raw'], rows=[])))
            self.assertEqual(carry_state(P, again), b)                                                    # 같은 날 다시 계산해도 출발점이 같다
            for bad in (None, {}, dict(old, rules=1), dict(old, asOf='2026-10-02'), dict(old, asOf=dash(20261060), base=None)):
                self.assertIsNone(carry_state(P, bad))

        def test_rotation_portfolio(self):
            e, b, u = ({'fill': f, 'rise': r, 'neg': True, 'above': True, 'core': True, 'open': True, 'block': False} for f, r in ((10, False), (20, True), (50, True)))
            order = [(0, 0)] * 3
            p = [(str(i), [e, b, u], [(0, i)] * 3) for i in range(12)]
            r = portfolio(p, [20, 20, 20])
            self.assertEqual([r[str(i)][0] for i in range(12)], ['hold'] * 10 + ['wait'] * 2)      # 한 종목 2%씩 열 개면 비중 20%가 찬다
            self.assertEqual(portfolio(p, [20, 20])['11'][:2], ('wait', 'limit'))
            self.assertEqual(portfolio(p, [20, 20], reserve=17.0)['1'][:2], ('wait', 'limit'))
            self.assertEqual(portfolio([('A', [e, b], order)], [60, 60])['A'][2], {'at': 2, 'left': 1.0, 'size': 6.0, 'out': None, 'cut': False})
            halt = dict(u, traded=False, above=None, fill=None)
            self.assertEqual(portfolio([('A', [e, b, halt], order)], [60] * 3)['A'][2]['at'], None)                                       # 거래가 없던 날에는 사지 못한다
            out = dict(u, above=False)
            r = portfolio([('A', [e, b, u, out, halt], order + order)], [60] * 5)['A']
            self.assertEqual((r[0], r[1], r[2]['at']), ('sell', 'trend', 2))                                                                # 팔지 못했으면 팔기가 이어진다
            self.assertEqual(portfolio([('A', [e, b, u, out, halt, u], order + order)], [60] * 6)['A'][2]['at'], None)
            top, fade = dict(u, fill=90), dict(u, fill=80, rise=False)
            go = lambda *v: portfolio([('A', [e, b, u, top, fade] + list(v), [(0, 0)] * 9)], [60] * (5 + len(v)))['A']
            self.assertEqual([go(*v)[:2] for v in ((), (halt,), (halt, u), (u,))], [('trim', 'full')] * 2 + [('hold', 'half')] * 2)       # 절반도 거래가 없으면 미룬다
            r = go(dict(halt, open=False))
            self.assertEqual((r[0], r[1], r[2]['left']), ('sell', 'closed', 1.0))
            same = dict(u, above=False, below=False)
            self.assertEqual(portfolio([('A', [e, b, u, same], order + order)], [60] * 4)['A'][0], 'hold')                                  # 20일선과 꼭 같으면 팔지 않는다
            flat_top = dict(u, fill=90, rise=False, fall=False)
            self.assertEqual(portfolio([('A', [e, b, u, flat_top], order + order)], [60] * 4)['A'][0], 'hold')                              # 내리지 않았으면 꺾인 것이 아니다

        def test_rotation_targets(self):
            def st(code, px, n, q=1e6):
                return {'code': code, 'shares': 1e6, 'close': [None] * (80 - n) + [px] * n, 'vol': [q] * 80}
            v = [st('A', 10000.0, 80), st('B', 30000.0, 80), st('C', 90000.0, 39), st('D', 50000.0, 80, 900.0)]
            self.assertEqual(pick_targets(v, 79), ['B', 'A'])          # C는 상장 40일 미만, D는 거래대금 부족
            v[1]['close'][79] = 5000.0
            self.assertEqual((pick_targets(v, 78), pick_targets(v, 79)), (['B', 'A'], ['A', 'B']))      # 그날까지의 값만 쓴다
            w = [{'level': 'block', 'label': '투자경고', 'date': '2026-12-29'}]
            self.assertEqual([blocked_on(w, d) for d in (20261228, 20261229)], [False, True])
            self.assertEqual([blocked_on([dict(w[0], date='')], 20261229, u) for u in (False, True)], [False, True])

        def test_rotation_kept_until_new_flows(self):
            x = {'code': 'A', 'close': [100.0] * 60 + [110.0], 'vol': [1.0] * 61, 'last': 110.0, 'stale': False, 'cap': 1.0, 'avgValue': 1.0, 'flow': {1: (0, 0)}, 'flowPages': 1, 'flowFail': False}
            P = {'cal': list(range(20261001, 20261062)), 'flowDate': 20261060, 'flowDays': []}
            old = {'asOf': dash(20261060), 'actOn': dash(20261061), 'held': {'A': {}}, 'rules': json.loads(json.dumps(ROT_RULES)), 'weight': 40, 'rows': [{'code': 'A', 'act': 'buy', 'why': 'turn', 'price': 100.0, 'fill': 20, 'flags': []}]}

            class C:
                def pmap(self, fn, items, *a):
                    return [fn(i) for i in items]
            go = lambda o, warns={}, p=P: kept_rotation(C(), p, o, {'s': {'stocks': [x]}}, warns, True)
            k = go(old)
            self.assertEqual((k['weight'], k['rows'][0]['act'], k['rows'][0]['price'], k['rows'][0]['ret1'], k['rows'][0]['fill']), (40, 'buy', 110.0, 10.0, 20))
            self.assertEqual(go(old, {'A': [{'level': 'block', 'label': '투자경고'}]})['rows'][0]['why'], 'block')
            self.assertEqual((go(old)['held'], go(old, {'A': [{'level': 'block', 'label': '투자경고'}]})['held']), ({'A': {}}, {}))
            self.assertIsNotNone(go(old, p=dict(P, cal=P['cal'][:-1])))      # 개장 전과 휴일에도 저녁 판단을 그대로 둔다
            self.assertEqual(old['rows'][0]['price'], 100.0)
            self.assertIsNone(go(old, p=dict(P, flowDate=20261061)))      # 오늘 수급이 확정되면 새로 계산한다
            self.assertIsNone(go(dict(old, rules={})))
            self.assertIsNone(go(None))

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
            uni = [['00000{}'.format(i), 'n{}'.format(i), i % 2, 0, 100, 10, i, i, i, i, -1, 50, 1, None, None] for i in range(12)]
            r = {'code': 'x', 'sector': '기계', 'consensus': {'covered': True, 'status': 'up', 'primaryYear': 2027, 'asOf': '2026-12-30', 'sourceUrl': 'https://x', 'reason': None, 'fy': [{'op': 98765}], 'target': {'now': 43210},
                 'opinion': 4.0, 'analysts': 7, 'brokers': [{'broker': '비밀증권'}], 'targetUps30d': 1, 'targetDowns30d': 0}, 'financials': {'year': '2025-12', 'op': 55555.0, 'ni': 1.0, 'debtRatio': 61.7, 'reserveRatio': 900.0, 'ok': True, 'text': '부채비율 62%'},
                 'series': {'price': [None, 200.0, 220.0], 'osc': [1, 2, 3]}, 'reports': [{'title': '리포트제목'}], 'summary': [{'text': '요약'}], 'points': {'consensus': 12.3, 'turn': None}, 'score3': 44.6}
            d = {'stocks': [r], 'market': {'universe': {'cols': cols, 'rows': uni}, 'periods': [1, 5, 20, 60], 'themes': [{'id': '1', 'name': 't', 'm': list(range(12))}], 'index': {'KOSPI': [4000.0, 4100.0]}},
                 'fetch': {'requests': 1, 'failures': 0, 'byHost': {'h': 1}, 'failedSamples': ['z']}, 'priceCheck': {'checked': 1, 'samples': []}, 'sources': []}
            o = public_copy(d)
            t = dump_json(o)
            for bad in ('98765', '43210', '비밀증권', '리포트제목', '요약', '55555', '61.7', '900', '"brokers"', '"fy"', '"m":', 'byHost', 'samples'):
                self.assertNotIn(bad, t)
            x = o['stocks'][0]
            self.assertEqual((x['consensus']['status'], x['series']['price'], x['score3'], x['points']), ('up', [None, 100.0, 110.0], 45, {'consensus': 12, 'turn': None}))
            self.assertEqual(x['financials']['text'], '2025-12 영업·순이익 흑자, 부채비율 200% 미만')
            th = o['market']['themes'][0]
            self.assertEqual((th['n'], th['ind'][0][:2], th['top'][0]), (12, [0, 6], [11, 10, 9, 8, 7, 6, 5, 4]))
            self.assertEqual(o['market']['index'], {'KOSPI': [100.0, 102.5]})
            self.assertIn('m', d['market']['themes'][0])      # 원본은 그대로 둔다
            self.assertEqual(d['stocks'][0]['series']['price'][1], 200.0)

        def test_theme_top_never_reveals_all(self):
            import random
            g = random.Random(7)
            for n in range(2, 60):
                mem = list(range(n))
                top = theme_top(mem, [{i: g.random() for i in mem} for _ in range(4)])
                seen = {i for t in top for i in t}
                self.assertTrue(0 < len(seen) < n and len(seen) <= max(3, n * 2 // 3), (n, len(seen)))
                self.assertTrue(top[0] and all(len(t) <= THEME_TOP for t in top))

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
