"""월말 공개 스냅샷 기록기 (`snapshots/monthly_YYYY-MM.json`).

목적: 과거 자료가 없어 시험하지 못했던 추세 섹터·12개월 신고가·컨센서스 방향·수출 증가 여부를
매월 말 공개 허용 필드만으로 누적 기록해, 추후 1·3·6·12개월 실제 성적표 검증을 가능하게 한다.
제3자 원자료(FnGuide 수치·목표주가·리포트 본문·과거 원종가·테마 구성)는 절대 저장하지 않는다.
"""
import argparse, datetime as dt, json, os

KST = dt.timezone(dt.timedelta(hours=9))


def extract_monthly_snapshot(data):
    trade_day = str(data.get("tradeDay") or "")
    ym = trade_day[:7]
    if len(ym) != 7:
        raise ValueError(f"유효하지 않은 tradeDay: {trade_day}")
    rot = data.get("rotation") or {}
    sectors_pass = [
        {"id": s["id"], "sortino": s.get("sortino"), "ret20": s.get("ret20")}
        for s in (rot.get("sectors") or []) if s.get("pass")
    ]
    high12_rows = [
        {
            "code": r["code"],
            "sectorId": r.get("sectorId"),
            "price": r.get("price"),
            "fill": r.get("fill"),
            "inst20Pct": r.get("inst20Pct"),
            "dist120": r.get("dist120"),
        }
        for r in (rot.get("rows") or []) if r.get("high12")
    ]
    stocks_by_code = {s["code"]: s for s in (data.get("stocks") or []) if isinstance(s, dict) and s.get("code")}
    picks_summary = []
    for p in (data.get("picks") or []):
        obj = p if isinstance(p, dict) else stocks_by_code.get(str(p), {"code": str(p)})
        c3 = obj.get("checks3") or {}
        picks_summary.append({
            "code": obj["code"],
            "sectorId": obj.get("sectorId"),
            "grade": obj.get("grade"),
            "csUp": bool(c3.get("consensusUp")),
            "expUp": bool(c3.get("exportUp")),
            "noWarn": c3.get("noWarning"),
        })
    bm = data.get("benchmark") or {}
    return {
        "schemaVersion": 1,
        "month": ym,
        "tradeDay": trade_day,
        "recordedAtKst": dt.datetime.now(KST).strftime("%Y-%m-%d %H:%M:%S"),
        "kospi": (bm.get("KOSPI") or {}).get("close"),
        "kosdaq": (bm.get("KOSDAQ") or {}).get("close"),
        "passedSectorCount": len(sectors_pass),
        "passedSectors": sectors_pass,
        "high12Count": len(high12_rows),
        "high12": high12_rows,
        "picksCount": len(picks_summary),
        "picks": picks_summary,
    }


def write_snapshot(data_path, archive_dir, force=False):
    with open(data_path, "r", encoding="utf-8") as f:
        data = json.load(f)
    snap = extract_monthly_snapshot(data)
    os.makedirs(archive_dir, exist_ok=True)
    out = os.path.join(archive_dir, f"monthly_{snap['month']}.json")
    if os.path.exists(out) and not force:
        with open(out, "r", encoding="utf-8") as f:
            prev = json.load(f)
        if prev.get("tradeDay", "") >= snap["tradeDay"]:
            return out, False, snap
    with open(out, "w", encoding="utf-8") as f:
        json.dump(snap, f, ensure_ascii=False, indent=2)
    return out, True, snap


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", required=True, help="공개 site/data.json 경로")
    ap.add_argument("--archive-dir", required=True, help="snapshots 디렉터리")
    ap.add_argument("--force", action="store_true")
    args = ap.parse_args()
    out, written, snap = write_snapshot(args.data, args.archive_dir, force=args.force)
    print(f"snapshot {out}: written={written} month={snap['month']} tradeDay={snap['tradeDay']} sectors={snap['passedSectorCount']} high12={snap['high12Count']} picks={snap['picksCount']}")


if __name__ == "__main__":
    main()
