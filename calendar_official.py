"""앞으로 2주 공식 정형 일정 생성기 (`calendar.json`, 회원 355개 일정 복사 금지).

공식 규칙·기관 공지로 날짜가 정해지는 일정만 수록하고, 모든 항목에 [확정]/[예정] 확실성 라벨과 공식 URL을 붙인다.
"""
import argparse, calendar as calmod, datetime as dt, json, os

KST = dt.timezone(dt.timedelta(hours=9))

# 2027년 KRX 휴장일 (정부 공휴일 + 근로자의 날 + 연말 휴장; 공식 거래소 공지 확인 필요 항목은 '예정')
KRX_HOLIDAYS_2027 = {
    "2027-01-01": ("신정 휴장", "확정"),
    "2027-02-06": ("설날 연휴", "확정"),
    "2027-02-07": ("설날", "확정"),
    "2027-02-08": ("설날 연휴", "확정"),
    "2027-02-09": ("설날 대체공휴일", "확정"),
    "2027-03-01": ("삼일절 휴장", "확정"),
    "2027-05-01": ("근로자의 날", "확정"),
    "2027-05-05": ("어린이날 휴장", "확정"),
    "2027-05-13": ("부처님오신날 휴장", "확정"),
    "2027-06-06": ("현충일", "확정"),
    "2027-08-15": ("광복절", "확정"),
    "2027-08-16": ("광복절 대체공휴일", "확정"),
    "2027-09-14": ("추석 연휴", "확정"),
    "2027-09-15": ("추석", "확정"),
    "2027-09-16": ("추석 연휴", "확정"),
    "2027-10-03": ("개천절", "확정"),
    "2027-10-04": ("개천절 대체공휴일", "확정"),
    "2027-10-09": ("한글날", "확정"),
    "2027-10-11": ("한글날 대체공휴일", "확정"),
    "2027-12-25": ("성탄절", "확정"),
    "2027-12-31": ("연말 휴장", "예정"),
}

# 2027년 첫 개장일(10시 개장)
LATE_OPEN_2027 = {
    "2027-01-04": ("연초 첫 개장일 (10:00 개장)", "확정"),
}

# 2027년 연준 FOMC 발표일 (미국 동부 기준 종료일, 한국시간 익일 새벽; 연준 공식 캘린더 기준)
FOMC_2027 = [
    ("2027-01-27", "FOMC 회의 결과 발표 (한국 1/28 새벽)"),
    ("2027-03-17", "FOMC 회의 결과·점도표 발표 (한국 3/18 새벽)"),
    ("2027-04-28", "FOMC 회의 결과 발표 (한국 4/29 새벽)"),
    ("2027-06-09", "FOMC 회의 결과·점도표 발표 (한국 6/10 새벽)"),
    ("2027-07-28", "FOMC 회의 결과 발표 (한국 7/29 새벽)"),
    ("2027-09-15", "FOMC 회의 결과·점도표 발표 (한국 9/16 새벽)"),
    ("2027-10-27", "FOMC 회의 결과 발표 (한국 10/28 새벽)"),
    ("2027-12-08", "FOMC 회의 결과·점도표 발표 (한국 12/9 새벽)"),
]

# 2027년 한국은행 금융통화위원회 통화정책방향 결정회의 (한은 공식 연간 일정)
BOK_MPC_2027 = [
    "2027-01-14", "2027-02-25", "2027-04-08", "2027-05-27",
    "2027-07-15", "2027-08-26", "2027-10-14", "2027-11-25",
]

URLS = {
    "krx": "https://kind.krx.co.kr/",
    "fomc": "https://www.federalreserve.gov/monetarypolicy/fomccalendars.htm",
    "bok": "https://www.bok.or.kr/portal/singl/crncyPolicyDrcMtg/listYear.do?menuNo=200755&mtgSe=A&pYear=2027",
    "customs": "https://www.customs.go.kr/kcs/na/ntt/selectNttList.do?mi=2891&bbsId=1362",
    "tw": "https://data.gov.tw/dataset/18420",
}


def is_kr_bizday(d):
    return d.weekday() < 5 and d.strftime("%Y-%m-%d") not in KRX_HOLIDAYS_2027


def next_bizday(d):
    cur = d
    while not is_kr_bizday(cur):
        cur += dt.timedelta(days=1)
    return cur


def prev_bizday(d):
    cur = d
    while not is_kr_bizday(cur):
        cur -= dt.timedelta(days=1)
    return cur


def second_thursday(year, month):
    first = dt.date(year, month, 1)
    offset = (3 - first.weekday()) % 7  # Thursday = 3
    d = first + dt.timedelta(days=offset + 7)
    return prev_bizday(d)


def build_events_for_year(year):
    evs = []
    # 1. 휴장/늦은 개장
    for ds, (title, cert) in KRX_HOLIDAYS_2027.items():
        if ds.startswith(f"{year}-"):
            d = dt.date.fromisoformat(ds)
            if d.weekday() < 5:
                evs.append({"d": ds, "cat": "장운영", "t": title, "c": cert, "src": "국내 증시 휴장", "u": URLS["krx"]})
    for ds, (title, cert) in LATE_OPEN_2027.items():
        if ds.startswith(f"{year}-"):
            evs.append({"d": ds, "cat": "장운영", "t": title, "c": cert, "src": "국내 증시 운영", "u": URLS["krx"]})
    # 2. 선물·옵션 만기일 + 관세청 수출 발표 창 + 대만 월매출 마감
    for m in range(1, 13):
        exp = second_thursday(year, m)
        is_quad = m in (3, 6, 9, 12)
        evs.append({
            "d": exp.strftime("%Y-%m-%d"),
            "cat": "파생만기",
            "t": "선물·옵션 동시만기일" if is_quad else "옵션 만기일",
            "c": "확정",
            "src": "정기 만기 규칙",
            "u": URLS["krx"],
        })
        # 관세청 1·11·21일 수출입 현황 공표 창 (영업일 기준)
        for day_num, label in ((1, "전월 수출입 잠정 발표 창"), (11, "1~10일 수출입 현황 발표 창"), (21, "1~20일 수출입 현황 발표 창")):
            bd = next_bizday(dt.date(year, m, day_num))
            evs.append({
                "d": bd.strftime("%Y-%m-%d"),
                "cat": "수출",
                "t": f"관세청 {label}",
                "c": "예정",
                "src": "관세청 보도자료",
                "u": URLS["customs"],
            })
        # 대만 상장·장외 월매출 공시 마감 (매월 10일, 주말 시 익영업일)
        tw_d = dt.date(year, m, 10)
        while tw_d.weekday() >= 5:
            tw_d += dt.timedelta(days=1)
        prev_m = 12 if m == 1 else m - 1
        evs.append({
            "d": tw_d.strftime("%Y-%m-%d"),
            "cat": "공급망",
            "t": f"대만 기업 {prev_m}월 매출 공시 마감",
            "c": "예정",
            "src": "TWSE·TPEx 규정",
            "u": URLS["tw"],
        })
    # 3. FOMC
    for ds, title in FOMC_2027:
        if ds.startswith(f"{year}-"):
            evs.append({"d": ds, "cat": "금리", "t": title, "c": "확정", "src": "미 연준", "u": URLS["fomc"]})
    # 4. 한국은행 금통위
    for ds in BOK_MPC_2027:
        if ds.startswith(f"{year}-"):
            evs.append({"d": ds, "cat": "금리", "t": "한국은행 금통위 통화정책방향 결정", "c": "예정", "src": "한국은행", "u": URLS["bok"]})
    evs.sort(key=lambda x: (x["d"], x["cat"], x["t"]))
    return evs


def build_calendar(today=None, horizon_days=21):
    now = dt.datetime.now(KST)
    base = today or now.date()
    end = base + dt.timedelta(days=horizon_days)
    all_evs = build_events_for_year(base.year)
    if end.year != base.year:
        all_evs.extend(build_events_for_year(end.year))
    lo, hi = base.strftime("%Y-%m-%d"), end.strftime("%Y-%m-%d")
    upcoming = [e for e in all_evs if lo <= e["d"] <= hi]
    return {
        "schemaVersion": 1,
        "asOf": lo,
        "horizonDays": horizon_days,
        "generatedAtKst": now.strftime("%Y-%m-%d %H:%M:%S"),
        "note": "공식 기관 공지와 정기 규칙으로 날짜가 정해지는 일정만 수록합니다. [예정] 일정은 기관 사정에 따라 바뀔 수 있으니 원문 링크를 확인하세요.",
        "events": upcoming,
    }


def self_test():
    c = build_calendar(dt.date(2027, 1, 2), horizon_days=21)
    assert len(c["events"]) >= 5
    dates = [e["d"] for e in c["events"]]
    assert "2027-01-04" in dates  # 10시 개장일
    assert "2027-01-14" in dates  # 옵션만기 + 금통위
    for e in c["events"]:
        assert e["c"] in ("확정", "예정")
        assert e["u"].startswith("https://")
    print(f"calendar_official self-test OK ({len(c['events'])} upcoming events from 2027-01-02)")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--out", help="calendar.json 출력 경로")
    ap.add_argument("--days", type=int, default=21)
    args = ap.parse_args()
    if args.self_test:
        self_test()
        return
    c = build_calendar(horizon_days=args.days)
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(c, f, ensure_ascii=False, separators=(",", ":"))
    print(f"wrote {args.out}: events={len(c['events'])} bytes={os.path.getsize(args.out)}")


if __name__ == "__main__":
    main()
