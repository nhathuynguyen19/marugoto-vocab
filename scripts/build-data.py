#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Build dữ liệu Marugoto — gộp staging + JSON hiện có, dedup lúc build.
Giai đoạn 4b (2026-12-04): thay thế việc trình duyệt tự dọn trùng lúc
chạy (khoPruneDuplicates, đợt 2e) bằng dedup ở bước build, TRƯỚC KHI
deploy. Dữ liệu cào mới (A1-1 đang cào, rồi A1-2, A2-4, ...) đưa vào Kho
QUA BUILD (staging -> build -> JSON), không merge trực tiếp nữa.

Luật dedup (quyết định "xóa bản sau ở mọi bài", luật 2e):
  - Cùng chữ + cùng cách đọc (chuẩn hóa) + CÙNG NGHĨA (giống hệt nhau)
    -> xóa bản sau, giữ bản sớm nhất.
  - Khác nghĩa thật -> GIỮ CẢ HAI (cặp khác nghĩa), chỉ ghi vào báo cáo
    mục "needsReview" để người kiểm chứng (không tự xóa — nghĩa "gần
    giống" cần người quyết, như đợt 2e đã làm bằng danh sách DELETE
    do người kiểm chứng).
  - Khác cách đọc -> không bao giờ dedup.
  - Thứ tự "sớm nhất": khóa A1-1 -> A1-2 -> A2-1 -> A2-2 -> A2-3 ->
    A2-4, rồi số bài L1 -> L18, Katsudoo trước Rikai, rồi chỉ số trong bài.
  - Luật TOÀN CỤC, không phân biệt base/staging: từ ở khóa sớm hơn
    thắng từ ở khóa sau hơn khi trùng hệt nhau — kể cả khi từ bị xóa
    là từ trong data/vocab.json hiện có (đã triển khai, đã gắn tiến
    độ) và từ giữ là từ staging mới. Tiến độ của từ bị xóa chuyển
    sang bản giữ qua tombstone (xem khoApplyTombstones trong
    index.html). Chỉ gán id ổn định mới cho từ staging khi merge vào
    JSON (spec 2i §2).

Cách chạy (từ thư mục gốc của repo):
  python3 scripts/build-data.py --check
      Chỉ kiểm tra, không ghi file. In báo cáo JSON ra stdout.
      Trả 0 nếu đạt, 1 nếu lỗi (không deploy).
  python3 scripts/build-data.py --write
      Ghi data/vocab.json + data/grammar.json (chỉ khi nội dung đổi),
      data/build-report.json, data/tombstones.json.
      Trả 0 nếu đạt, 1 nếu lỗi (KHÔNG ghi gì cả khi lỗi).
  python3 scripts/build-data.py --check --staging <file> [...]
      Kiểm tra cả việc merge thêm file staging (không ghi).
  python3 scripts/build-data.py --write --staging staging-A1-1.json
      Merge một khóa đã cào xong rồi ghi (quy trình mỗi khóa cào xong:
      staging -> checkpoint -> build -> kiểm chứng -> push JSON).

Kiểm chứng toàn vẹn (fail -> KHÔNG deploy, exit 1):
  1. Không mất từ nào: số từ vào = số từ ra + số từ bị xóa (từng bài).
  2. Mọi từ bị xóa đều còn một bản giữ trong bộ mới (cùng chữ + đọc
     chuẩn hóa + nghĩa, ở vị trí sớm hơn theo thứ tự trên).
  3. Các cặp KHÁC NGHĨA của đợt 2e (danh sách KEEP) vẫn còn đủ 2 bản.
  4. Không id nào trong danh sách 208 id đã xóa ở 2e còn xuất hiện
     (theo posId) trong bộ mới.
  5. Mọi id đều duy nhất, đều là UUID v4 hợp lệ; mọi posId đều duy nhất.
  6. Ngữ pháp: không trùng điểm (khóa, bài, trang, tiêu đề).
  7. Checksum md5/sha256 của 2 file JSON sau build, ghi vào báo cáo.
  8. Baseline: số từ từng bài + tổng không giảm so với
     build-report.json lần trước (data/build-report.json), trừ mức
     giảm đã ghi trong removed (từ bị dedup xóa có bản giữ). Bắt từ bị
     xóa lặng khỏi file vocab ĐẦU VÀO (lỗ C8b của tester 4b): kiểm tra
     1 chỉ so trong lúc build nên không thấy từ đã mất trước khi build.
"""
import argparse
import hashlib
import json
import re
import sys
import uuid
from collections import defaultdict
from datetime import datetime, timezone, timedelta

COURSE_ORDER = ["A1-1", "A1-2", "A2-1", "A2-2", "A2-3", "A2-4"]
CIDX = {c: i for i, c in enumerate(COURSE_ORDER)}
VALID_SOURCES = ["tu-vung-chinh", "bai-tap", "bai-hoc", "kanji", "tu-tao"]
UUID_RE = re.compile(r"^[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$", re.I)
POS_RE = re.compile(r"^A\d-\d/L\d+ (Katsudoo|Rikai)/\d+$")
LESSON_RE = re.compile(r"^L(\d+)\s+(Katsudoo|Rikai)$")

# Namespace UUID cố định cho id ổn định của từ staging (uuid5, xác định
# — cùng nội dung staging luôn cho cùng UUID khi build lại).
BUILD_NS = uuid.uuid5(uuid.NAMESPACE_URL, "https://nhathuynguyen19.github.io/marugoto-vocab/")

# Cặp KHÁC NGHĨA phải còn nguyên cả 2 bản sau dedup (đợt 2e, đã kiểm
# chứng bằng tay). Mỗi cặp là (word, reading hiệu dụng = reading, nếu
# trống thì lấy word).
# Đợt sửa dữ liệu kanji + cách đọc (2026-12-04, sau audit):
# - XÓA ("あきます", "あきます"): 2 từ あきます đã tách thành 2 kanji khác
#   nhau (開きます "mở", 飽きます "chán") — không còn từ nào là あきます,
#   cặp KEEP không còn gì để bảo vệ.
# - XÓA ("上", "うえ") và ("下", "した"): auditor xếp 2 nhóm này vào 130
#   nhóm cùng khái niệm (nghĩa "trên"/"phía trên"/"lớn hơn, trên" và
#   "dưới"/"phía dưới"/"nhỏ hơn" là một khái niệm), anh Huy đã duyệt gộp;
#   sau gộp mỗi nhóm chỉ còn 1 bản nên KEEP không còn ý nghĩa.
# - ĐỔI ("あげます", "あげます") -> ("上げます", "あげます"): chữ viết đã
#   thành kanji; 3 nghĩa phân biệt còn nguyên (đưa / nâng lên, giơ lên /
#   tặng, cho).
# - GIỮ ("早い", "はやい"): cặp này khớp 2 từ 早い sẵn có ở A2-3/L5 (KD +
#   RK), KHÔNG khớp từ はやい (A1-1/L6) — sau khi はやい -> 早い vẫn còn
#   3 bản phân biệt, check KEEP vẫn đạt; KHÔNG xóa.
# - THÊM 6 cặp mới theo khuyến nghị keep_add của audit (nghĩa khác hẳn):
#   (月, つき), (切ります, きります), (掛けます, かけます),
#   (取ります, とります), (漬けます, つけます), (空きます, すきます).
KEEP = [
    ("いやあ", "いやあ"), ("どうも", "どうも"),
    ("もう", "もう"), ("ゲーム", "ゲーム"), ("ボランティア", "ボランティア"),
    ("早い", "はやい"),
    ("沖縄ガラス", "おきなわガラス"), ("聞きます", "ききます"),
    ("金", "きん"), ("高い", "たかい"),
    ("上げます", "あげます"), ("お茶", "おちゃ"), ("よく", "よく"),
    ("コース", "コース"),
    ("月", "つき"), ("切ります", "きります"), ("掛けます", "かけます"),
    ("取ります", "とります"), ("漬けます", "つけます"), ("空きます", "すきます"),
]

# Thứ tự key trong JSON đầu ra — giữ đúng như file hiện có để build
# không đổi dữ liệu thì file ra byte-identical (không gây diff nhiễu).
VOCAB_WORD_KEYS = ["id", "legacyId", "word", "reading", "meaning", "custom", "source", "posId"]
GRAMMAR_POINT_KEYS = ["page", "title", "url", "formula", "usage", "examples"]


def now_iso():
    tz = timezone(timedelta(hours=7))
    return datetime.now(tz).strftime("%Y-%m-%dT%H:%M:%S+07:00")


def norm_reading(word, reading):
    """Cách đọc chuẩn hóa để ghép cặp trùng — port từ khoNormReading
    trong index.html (đợt 2e): đọc trống thì lấy chữ (bỏ hậu tố trong
    ngoặc như (します)/(な)); katakana đổi sang hiragana."""
    r = reading if (isinstance(reading, str) and reading) else (word or "")
    r = re.sub(r"\([^)]*\)", "", r)
    out = []
    for ch in r:
        c = ord(ch)
        out.append(chr(c - 0x60) if 0x30A1 <= c <= 0x30F3 else ch)
    return "".join(out)


def eff_reading(word, reading):
    """Reading hiệu dụng (định nghĩa đợt 2e): reading, nếu trống lấy word."""
    return reading if (isinstance(reading, str) and reading) else (word or "")


def pos_key(course, lesson, idx):
    """Vị trí so sánh (khóa, số bài, Katsudoo=0/Rikai=1, chỉ số trong
    bài). Bài lạ (không khớp L<n> KD/RK) xếp cuối, giữ thứ tự cũ."""
    m = LESSON_RE.match(lesson or "")
    if not m or course not in CIDX:
        return (99, 999, 1, idx if isinstance(idx, int) else 0)
    return (CIDX[course], int(m.group(1)), 1 if m.group(2) == "Rikai" else 0,
            idx if isinstance(idx, int) else 0)


def load_json(path, what):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        fail(f"không tìm thấy file {what}: {path}")
    except json.JSONDecodeError as e:
        fail(f"file {what} không phải JSON hợp lệ: {path}: {e}")


def dump_bytes(obj):
    """Serialize đúng định dạng file hiện có: indent=2, UTF-8, newline
    cuối file — để build không đổi dữ liệu thì file ra byte-identical."""
    return (json.dumps(obj, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def checksums(data_bytes):
    return {
        "md5": hashlib.md5(data_bytes).hexdigest(),
        "sha256": hashlib.sha256(data_bytes).hexdigest(),
    }


def fail(msg):
    print(f"BUILD FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def parse_deleted_ids(path):
    """Đọc danh sách id đã xóa ở 2e (mỗi dòng bắt đầu bằng posId, vd
    'A2-3/L5 Rikai/88 ...'). Trả set posId. File không có -> set rỗng
    (báo cáo ghi warning)."""
    ids = set()
    try:
        with open(path, encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if not line:
                    continue
                m = re.match(r"^(A\d-\d/L\d+ (?:Katsudoo|Rikai)/\d+)", line)
                if m:
                    ids.add(m.group(1))
    except FileNotFoundError:
        return set(), False
    return ids, True


def new_stable_id(course, lesson, word, reading, meaning, provisional_id=""):
    """Id ổn định mới cho từ staging — xác định theo nội dung + id tạm
    (cùng file staging luôn cho cùng UUID khi build lại). Dùng uuid5
    rồi ÉP version nibble thành 4 để khớp UUID_RE của trang (isStableId
    chỉ nhận UUID v4) — vẫn là UUID hợp lệ, duy nhất theo nội dung.
    Id tạm đưa vào tên để hai bản trùng hệt nhau trong staging vẫn có
    UUID khác nhau (không thì xóa theo id sẽ xóa cả hai)."""
    name = "\x01".join([provisional_id or "", course or "", lesson or "",
                        word or "", reading or "", meaning or ""])
    h = uuid.uuid5(BUILD_NS, name)
    b = bytearray(h.bytes)
    b[6] = (b[6] & 0x0F) | 0x40  # version 4
    b[8] = (b[8] & 0x3F) | 0x80  # variant 10xx
    return str(uuid.UUID(bytes=bytes(b)))


def clean_word(w, course, lesson):
    """Chuẩn hóa một từ về đúng thứ tự key + kiểu dữ liệu của vocab.json.
    Trả (word_dict, is_new_uuid). Từ đã có id UUID hợp lệ thì giữ nguyên;
    từ staging (id vị trí tạm) thì gán UUID mới, giữ id tạm làm posId."""
    word = w.get("word", "")
    reading = w.get("reading", "") if isinstance(w.get("reading"), str) else ""
    meaning = w.get("meaning", "") if isinstance(w.get("meaning"), str) else ""
    src = w.get("source", "tu-vung-chinh")
    if src not in VALID_SOURCES:
        src = "tu-vung-chinh"
    wid = w.get("id", "")
    pos_id = w.get("posId", "")
    is_new = False
    if isinstance(wid, str) and UUID_RE.match(wid):
        new_id, new_pos = wid, (pos_id if isinstance(pos_id, str) else "")
    else:
        # id vị trí tạm (staging) hoặc thiếu id: gán UUID mới, giữ id tạm
        # làm posId để còn đường khớp khi migration (như stage 3).
        new_id = new_stable_id(course, lesson, word, reading, meaning, wid)
        new_pos = wid if (isinstance(wid, str) and wid) else ""
        is_new = True
    legacy = w.get("legacyId")
    legacy = legacy if isinstance(legacy, int) else None
    out = {}
    for k, v in [("id", new_id), ("legacyId", legacy), ("word", word),
                 ("reading", reading), ("meaning", meaning),
                 ("custom", bool(w.get("custom", False))), ("source", src),
                 ("posId", new_pos)]:
        out[k] = v
    return out, is_new


def merge_vocab(base, staging_list):
    """Gộp staging vào vocab hiện có. Trả (courses_merged, stats).
    - Bước merge này không xóa từ trong base (chỉ thêm staging vào
      cuối bài); việc xóa bản sau do dedup_vocab làm sau đó theo luật
      2e toàn cục — từ base ở khóa sau hơn CÓ THỂ bị xóa khi trùng hệt
      từ staging ở khóa sớm hơn, tiến độ chuyển qua tombstone.
    - Từ staging thêm vào CUỐI bài tương ứng (bài mới thì tạo mới).
    - Ngữ pháp staging gộp riêng ở merge_grammar (không ở đây)."""
    # Deep-copy base theo đúng thứ tự key, giữ nguyên mọi trường.
    courses = []
    index = {}  # (course_code, lesson_name) -> lesson dict
    for c in base.get("courses", []):
        nc = {"code": c.get("code", ""), "courseId": c.get("courseId", ""),
              "name": c.get("name", ""), "lessons": []}
        for l in c.get("lessons", []):
            nl = {"name": l.get("name", ""), "words": []}
            for w in l.get("words", []):
                nw, _ = clean_word(w, nc["code"], nl["name"])
                # clean_word có thể đổi id tạm thành UUID — nhưng từ trong
                # base đã có UUID nên giữ nguyên; chỉ chuẩn hóa key.
                nw["id"] = w.get("id", nw["id"])
                nw["posId"] = w.get("posId", "") if isinstance(w.get("posId"), str) else ""
                nl["words"].append(nw)
            nc["lessons"].append(nl)
            index[(nc["code"], nl["name"])] = nl
        courses.append(nc)
    by_code = {c["code"]: c for c in courses}
    stats = {"staging_words": 0, "staging_new_uuid": 0, "staging_lessons_new": 0,
             "staging_courses_new": 0}
    for st in staging_list:
        for c in st.get("courses", []):
            code = c.get("code", "")
            if not code:
                continue
            tc = by_code.get(code)
            if tc is None:
                tc = {"code": code, "courseId": c.get("courseId", ""),
                      "name": c.get("name", code), "lessons": []}
                courses.append(tc)
                by_code[code] = tc
                stats["staging_courses_new"] += 1
            for l in c.get("lessons", []):
                name = l.get("name", "")
                if not name:
                    continue
                tl = index.get((code, name))
                if tl is None:
                    tl = {"name": name, "words": []}
                    tc["lessons"].append(tl)
                    index[(code, name)] = tl
                    stats["staging_lessons_new"] += 1
                for w in l.get("words", []):
                    if not w or not isinstance(w.get("word"), str) or not w.get("word"):
                        continue
                    nw, is_new = clean_word(w, code, name)
                    if is_new:
                        stats["staging_new_uuid"] += 1
                    tl["words"].append(nw)
                    stats["staging_words"] += 1
    # Sắp xếp khóa/bài về thứ tự chuẩn (khóa A1-1..A2-4, bài L1..L18,
    # Katsudoo trước Rikai) — thứ tự trong bài giữ nguyên (từ cũ trước,
    # từ staging thêm vào cuối bài).
    courses.sort(key=lambda c: CIDX.get(c["code"], 99))
    for c in courses:
        c["lessons"].sort(key=lambda l: pos_key(c["code"], l["name"], 0)[:3])
    return courses, stats


def merge_grammar(base, staging_list):
    """Gộp ngữ pháp staging vào grammar hiện có. Trùng điểm (cùng khóa,
    bài, trang, tiêu đề) thì bỏ bản sau. Trả (courses_merged, stats)."""
    courses = []
    index = {}
    for c in base.get("courses", []):
        nc = {"code": c.get("code", ""), "courseId": c.get("courseId", ""),
              "name": c.get("name", ""), "lessons": []}
        for l in c.get("lessons", []):
            nl = {"name": l.get("name", ""), "grammar": []}
            for p in l.get("grammar", []):
                np = {}
                for k in GRAMMAR_POINT_KEYS:
                    np[k] = p.get(k, [] if k == "examples" else "")
                nl["grammar"].append(np)
            nc["lessons"].append(nl)
            index[(nc["code"], nl["name"])] = nl
        courses.append(nc)
    by_code = {c["code"]: c for c in courses}
    stats = {"staging_points": 0, "staging_points_dropped_dup": 0}
    for st in staging_list:
        for c in st.get("courses", []):
            code = c.get("code", "")
            if not code:
                continue
            tc = by_code.get(code)
            if tc is None:
                tc = {"code": code, "courseId": c.get("courseId", ""),
                      "name": c.get("name", code), "lessons": []}
                courses.append(tc)
                by_code[code] = tc
            for l in c.get("lessons", []):
                name = l.get("name", "")
                if not name:
                    continue
                tl = index.get((code, name))
                if tl is None:
                    tl = {"name": name, "grammar": []}
                    tc["lessons"].append(tl)
                    index[(code, name)] = tl
                seen = {(p.get("page", ""), p.get("title", "")) for p in tl["grammar"]}
                for p in l.get("grammar", []):
                    key = (p.get("page", ""), p.get("title", ""))
                    if key in seen:
                        stats["staging_points_dropped_dup"] += 1
                        continue
                    seen.add(key)
                    np = {}
                    for k in GRAMMAR_POINT_KEYS:
                        np[k] = p.get(k, [] if k == "examples" else "")
                    tl["grammar"].append(np)
                    stats["staging_points"] += 1
    courses.sort(key=lambda c: CIDX.get(c["code"], 99))
    for c in courses:
        c["lessons"].sort(key=lambda l: pos_key(c["code"], l["name"], 0)[:3])
    return courses, stats


def dedup_vocab(courses):
    """Dedup toàn cục theo luật 2e (chỉ xóa khi cùng chữ + cùng đọc
    chuẩn hóa + CÙNG NGHĨA giống hệt). Giữ bản sớm nhất theo thứ tự
    khóa/bài/chỉ số trong bài (khóa A1-1..A2-4, bài L1..L18, Katsudoo
    trước Rikai). Đây là luật TOÀN CỤC như đợt 2e: từ staging ở khóa
    sớm hơn (vd A1-1) thắng từ base ở khóa sau hơn (vd A2-1) khi trùng
    hệt nhau — từ base bị xóa thì tiến độ chuyển sang bản giữ qua
    tombstone (xem khoApplyTombstones trong index.html). Trả (removed,
    needs_review).
    - removed: [{deletedId, deletedPosId, keptId, keptPosId, word,
      reading, meaning, course, lesson, reason}] — kept là bản giữ.
    - needs_review: [{word, reading, meanings: [...], positions: [...]}]
      — cùng chữ + đọc nhưng nghĩa khác nhau: GIỮ CẢ HAI, chờ người quyết.
    """
    # Lập chỉ mục vị trí cho từng từ (để so "sớm hơn").
    # groups: (word, norm_reading) -> {meaning: [entries]}; mỗi entry là
    # (pos_tuple, course, lesson, idx_in_lesson, word_dict).
    groups = defaultdict(lambda: defaultdict(list))
    for c in courses:
        code = c.get("code", "")
        for l in c.get("lessons", []):
            name = l.get("name", "")
            for idx, w in enumerate(l.get("words", [])):
                if not w or not isinstance(w.get("word"), str) or not w.get("word"):
                    continue
                key = (w["word"], norm_reading(w.get("word", ""), w.get("reading", "")))
                groups[key][w.get("meaning", "")].append(
                    (pos_key(code, name, idx), code, name, idx, w))
    removed = []
    needs_review = []
    for (word, nreading), by_meaning in groups.items():
        # Cùng chữ + đọc nhưng nghĩa khác nhau -> giữ cả hai, chờ review.
        if len(by_meaning) > 1:
            meanings = []
            positions = []
            for meaning, entries in by_meaning.items():
                meanings.append(meaning)
                for (pos, code, name, idx, w) in entries:
                    positions.append({"course": code, "lesson": name,
                                      "word": word, "reading": w.get("reading", ""),
                                      "meaning": meaning})
            needs_review.append({"word": word, "reading": nreading,
                                 "meanings": meanings, "positions": positions})
        # Trong mỗi nhóm cùng nghĩa: giữ bản sớm nhất, xóa các bản sau.
        for meaning, entries in by_meaning.items():
            if len(entries) <= 1:
                continue
            entries.sort(key=lambda e: e[0])
            keep = entries[0]
            keep_w = keep[4]
            for (pos, code, name, idx, w) in entries[1:]:
                removed.append({
                    "deletedId": w.get("id", ""),
                    "deletedPosId": w.get("posId", ""),
                    "keptId": keep_w.get("id", ""),
                    "keptPosId": keep_w.get("posId", ""),
                    "word": w.get("word", ""),
                    "reading": w.get("reading", ""),
                    "meaning": w.get("meaning", ""),
                    "course": code, "lesson": name,
                    "reason": "duplicate",
                })
    # Xóa các từ bị loại khỏi courses (theo id — id duy nhất).
    del_ids = {r["deletedId"] for r in removed if r["deletedId"]}
    for c in courses:
        for l in c.get("lessons", []):
            l["words"] = [w for w in l.get("words", []) if w.get("id") not in del_ids]
    needs_review.sort(key=lambda g: (g["word"], g["reading"]))
    removed.sort(key=lambda r: (CIDX.get(r["course"], 99), r["lesson"], r["word"]))
    return removed, needs_review


def count_per_lesson(courses):
    """Đếm số từ từng bài: {(course, lesson): count} + tổng."""
    out = {}
    total = 0
    for c in courses:
        for l in c.get("lessons", []):
            n = len(l.get("words", []))
            out[(c.get("code", ""), l.get("name", ""))] = n
            total += n
    return out, total


def all_words(courses):
    for c in courses:
        for l in c.get("lessons", []):
            for w in l.get("words", []):
                yield c.get("code", ""), l.get("name", ""), w


def integrity_checks(out_courses, out_grammar, removed, in_vocab_total,
                      staging_words, in_grammar_total, deleted_ids, deleted_ids_loaded):
    """Kiểm chứng toàn vẹn. Trả (errors, warnings, details). errors rỗng
    thì build đạt. in_vocab_total là số từ trong file vocab gốc;
    staging_words là số từ staging gộp thêm (đã vào trước khi dedup)."""
    errors, warnings, details = [], [], {}
    out_counts, out_total = count_per_lesson(out_courses)
    in_total = in_vocab_total + staging_words
    details["total_before"] = in_vocab_total
    details["total_staging"] = staging_words
    details["total_in"] = in_total
    details["total_after"] = out_total
    details["removed_count"] = len(removed)
    if in_total != out_total + len(removed):
        errors.append(
            f"MẤT TỪ: vào {in_total} từ (gốc {in_vocab_total} + staging "
            f"{staging_words}), ra {out_total} từ + {len(removed)} từ bị xóa "
            f"= {out_total + len(removed)} (lệch {in_total - out_total - len(removed)})")
    # Mọi từ bị xóa đều còn một bản giữ trong bộ mới.
    out_ids = {}
    out_triples = set()
    for code, name, w in all_words(out_courses):
        out_ids[w.get("id", "")] = (code, name, w)
        out_triples.add((w.get("word", ""), norm_reading(w.get("word", ""), w.get("reading", "")),
                         w.get("meaning", "")))
    missing_keep = []
    for r in removed:
        if r["keptId"] not in out_ids:
            missing_keep.append(r)
        elif (r["word"], norm_reading(r["word"], r["reading"]), r["meaning"]) not in out_triples:
            missing_keep.append(r)
    if missing_keep:
        errors.append(
            f"{len(missing_keep)} từ bị xóa KHÔNG còn bản giữ trong bộ mới "
            f"(vd {missing_keep[0]['word']} ở {missing_keep[0]['course']}/"
            f"{missing_keep[0]['lesson']}, keptId {missing_keep[0]['keptId']})")
    details["kept_check"] = {"passed": not missing_keep,
                             "removed": len(removed),
                             "missing_keep": len(missing_keep)}
    # Id duy nhất + đều là UUID v4; posId duy nhất.
    seen_ids, seen_pos, bad_uuid, dup_ids, dup_pos = set(), set(), [], [], []
    for code, name, w in all_words(out_courses):
        wid = w.get("id", "")
        if wid in seen_ids:
            dup_ids.append(wid)
        seen_ids.add(wid)
        if not (isinstance(wid, str) and UUID_RE.match(wid)):
            bad_uuid.append(wid)
        pos = w.get("posId", "")
        if pos:
            if pos in seen_pos:
                dup_pos.append(pos)
            seen_pos.add(pos)
    if dup_ids:
        errors.append(f"id trùng nhau trong bộ mới: {dup_ids[:5]} (tổng {len(dup_ids)})")
    if dup_pos:
        errors.append(f"posId trùng nhau trong bộ mới: {dup_pos[:5]} (tổng {len(dup_pos)})")
    if bad_uuid:
        errors.append(f"id không phải UUID v4 hợp lệ: {bad_uuid[:5]} (tổng {len(bad_uuid)})")
    details["id_check"] = {"passed": not (dup_ids or dup_pos or bad_uuid),
                           "total_ids": len(seen_ids),
                           "dup_ids": len(dup_ids), "dup_pos": len(dup_pos),
                           "bad_uuid": len(bad_uuid)}
    # Cặp KHÁC NGHĨA của đợt 2e vẫn còn đủ 2 bản.
    keep_fail = []
    for (word, reading) in KEEP:
        n = sum(1 for _, _, w in all_words(out_courses)
                if w.get("word") == word and eff_reading(w.get("word", ""), w.get("reading", "")) == reading)
        if n < 2:
            keep_fail.append((word, reading, n))
    if keep_fail:
        errors.append(
            f"cặp KHÁC NGHĨA của đợt 2e bị mất bản: {keep_fail[:5]} "
            f"(tổng {len(keep_fail)} cặp còn < 2 bản)")
    details["keep_check"] = {"passed": not keep_fail, "pairs": len(KEEP),
                             "failed": keep_fail[:10]}
    # Không id nào trong danh sách 208 id đã xóa ở 2e còn xuất hiện.
    if not deleted_ids_loaded:
        warnings.append("không tìm thấy file deleted-ids (2e) — bỏ qua kiểm tra id đã xóa")
        details["deleted_ids_check"] = {"passed": None, "checked": 0, "found": 0}
    else:
        found = sorted({w.get("posId", "") for _, _, w in all_words(out_courses)
                        if w.get("posId", "") in deleted_ids})
        if found:
            errors.append(
                f"{len(found)} id đã xóa ở 2e còn xuất hiện trong bộ mới "
                f"(vd {found[:5]})")
        details["deleted_ids_check"] = {"passed": not found,
                                        "checked": len(deleted_ids),
                                        "found": len(found)}
    # Ngữ pháp: không trùng điểm (khóa, bài, trang, tiêu đề).
    g_seen, g_dup = set(), []
    g_total = 0
    for c in out_grammar:
        for l in c.get("lessons", []):
            for p in l.get("grammar", []):
                g_total += 1
                key = (c.get("code", ""), l.get("name", ""),
                       p.get("page", ""), p.get("title", ""))
                if key in g_seen:
                    g_dup.append(key)
                g_seen.add(key)
    if g_dup:
        errors.append(f"ngữ pháp trùng điểm: {g_dup[:5]} (tổng {len(g_dup)})")
    details["grammar_check"] = {"passed": not g_dup, "total": g_total,
                                "before": in_grammar_total, "dup": len(g_dup)}
    return errors, warnings, details


def baseline_check(out_courses, removed, repo_root, skip=False):
    """So sánh số từ từng bài + tổng với build-report.json lần trước
    (baseline). Trả (errors, warnings, details). Bắt từ bị xóa lặng
    khỏi file vocab ĐẦU VÀO (lỗ C8b của tester 4b): kiểm tra "MẤT TỪ"
    trong integrity_checks chỉ so số từ vào/ra trong lúc build nên
    không thấy từ đã mất trước khi build chạy.
    - Baseline: <repo_root>/data/build-report.json (báo cáo build lần
      trước, bất kể --vocab/--out-dir trỏ đâu). Không có / đọc không
      được -> warning, bỏ qua (build đầu tiên chưa có baseline là
      bình thường; các gate khác vẫn chạy).
    - Mỗi bài trong baseline: số từ ra phải >= baseline_after - số từ
      bị xóa có ghi trong build này ở bài đó. Từ mới thêm (staging)
      chỉ làm số tăng nên không bao giờ gây FAIL.
    - Tổng: số từ ra phải >= baseline_total_after - tổng số từ bị xóa.
    """
    import os
    details = {"passed": None, "baseline": None, "skipped": False}
    if skip:
        details["skipped"] = True
        details["reason"] = "--no-baseline"
        return [], [], details
    baseline_path = os.path.join(repo_root, "data", "build-report.json")
    details["baseline"] = baseline_path
    if not os.path.exists(baseline_path):
        return [], ["không tìm thấy build-report.json lần trước — bỏ qua kiểm tra baseline"], \
            dict(details, skipped=True, reason="no previous build-report.json")
    try:
        with open(baseline_path, encoding="utf-8") as f:
            prev = json.load(f)
        prev_counts = prev["counts"]
        prev_per_lesson = prev_counts["per_lesson"]
        prev_total_after = prev_counts["total_after"]
        if not isinstance(prev_per_lesson, dict) or not isinstance(prev_total_after, int):
            raise ValueError("counts.per_lesson/total_after không đúng kiểu")
    except (OSError, ValueError, KeyError, TypeError) as e:
        return [], [f"build-report.json lần trước không đọc được ({e}) — bỏ qua kiểm tra baseline"], \
            dict(details, skipped=True, reason=f"unreadable baseline: {e}")
    out_counts, out_total = count_per_lesson(out_courses)
    removed_from = {}
    for r in removed:
        key = f"{r.get('course', '')}/{r.get('lesson', '')}"
        removed_from[key] = removed_from.get(key, 0) + 1
    errors = []
    unexplained = []
    checked = 0
    for key, vals in prev_per_lesson.items():
        if not isinstance(vals, dict) or "after" not in vals:
            continue
        base_after = vals["after"]
        if not isinstance(base_after, int) or "/" not in key:
            continue
        course, lesson = key.split("/", 1)
        actual = out_counts.get((course, lesson), 0)
        allowed_drop = removed_from.get(key, 0)
        checked += 1
        if actual < base_after - allowed_drop:
            missing = base_after - allowed_drop - actual
            unexplained.append({"lesson": key, "baseline": base_after,
                                "actual": actual, "removed": allowed_drop,
                                "missing": missing})
            errors.append(
                f"BASELINE: bài {key} mất {missing} từ không giải thích được "
                f"(baseline {base_after} từ, hiện {actual} từ, "
                f"đã xóa có ghi {allowed_drop})")
    if out_total < prev_total_after - len(removed):
        errors.append(
            f"BASELINE: tổng mất {prev_total_after - len(removed) - out_total} từ "
            f"không giải thích được (baseline {prev_total_after} từ, "
            f"hiện {out_total} từ, đã xóa có ghi {len(removed)})")
    details.update({"passed": not errors,
                    "baseline_total_after": prev_total_after,
                    "checked_lessons": checked,
                    "total_after": out_total,
                    "removed": len(removed),
                    "unexplained_loss": unexplained})
    return errors, [], details


def strip_transient(courses):
    """Gỡ các key tạm (nếu có) trước khi serialize."""
    for c in courses:
        for l in c.get("lessons", []):
            for w in l.get("words", []):
                for k in list(w.keys()):
                    if k.startswith("_"):
                        del w[k]


def load_existing_tombstones(path):
    """Đọc tombstones.json hiện có (nếu có) — trả list entries (có thể
    rỗng). File sai format thì FAIL (không đoán mò)."""
    import os
    if not os.path.exists(path):
        return [], False
    data = load_json(path, "tombstones")
    if not isinstance(data, dict) or data.get("format") != "marugoto-tombstones" \
            or not isinstance(data.get("entries"), list):
        fail(f"file tombstones sai format (cần marugoto-tombstones): {path}")
    return data["entries"], True


def merge_tombstones(existing, removed, out_courses):
    """Gộp tombstones cũ + từ bị xóa ở build này. Trả (entries, stats, errors).
    - Mục cũ giữ nguyên, TRỪ khi từ giữ của nó chính nó bị xóa ở build
      này thì lần theo chuỗi (keptId/keptPosId -> từ giữ mới).
    - Mục mới (removed) thêm vào, trừ khi deletedId/deletedPosId đã có
      thì cập nhật keptId/keptPosId theo lần xóa mới nhất.
    - Kiểm chứng: mọi keptId đều có trong bộ mới; không deletedId/
      deletedPosId nào còn trong bộ mới (từ đó thật sự đã bị xóa).
    """
    out_ids = {}
    out_pos = {}
    for code, name, w in all_words(out_courses):
        out_ids[w.get("id", "")] = (code, name, w)
        if w.get("posId", ""):
            out_pos[w.get("posId", "")] = w.get("id", "")
    removed_by_id = {}
    removed_by_pos = {}
    for r in removed:
        if r.get("deletedId"):
            removed_by_id[r["deletedId"]] = r
        if r.get("deletedPosId"):
            removed_by_pos[r["deletedPosId"]] = r
    entries = []
    by_key = {}  # (deletedId, deletedPosId) -> entry
    stats = {"carried": 0, "added": 0, "chains_resolved": 0, "updated": 0}

    def resolve_chain(kept_id, kept_pos):
        """Lần chuỗi: từ giữ bị xóa ở build này thì đổi sang từ giữ mới."""
        seen = set()
        hops = 0
        while True:
            nxt = None
            if kept_id and kept_id in removed_by_id:
                nxt = removed_by_id[kept_id]
            elif kept_pos and kept_pos in removed_by_pos:
                nxt = removed_by_pos[kept_pos]
            if nxt is None:
                return kept_id, kept_pos, hops
            key = (nxt.get("deletedId", ""), nxt.get("deletedPosId", ""))
            if key in seen:
                return kept_id, kept_pos, hops  # vòng lặp — giữ nguyên, báo lỗi ở dưới
            seen.add(key)
            kept_id, kept_pos = nxt.get("keptId", ""), nxt.get("keptPosId", "")
            hops += 1

    for e in existing:
        if not isinstance(e, dict):
            continue
        ne = dict(e)
        kid, kpos, hops = resolve_chain(ne.get("keptId", ""), ne.get("keptPosId", ""))
        if hops:
            ne["keptId"], ne["keptPosId"] = kid, kpos
            stats["chains_resolved"] += 1
        key = (ne.get("deletedId", ""), ne.get("deletedPosId", ""))
        if key in by_key:
            continue  # trùng mục cũ — giữ bản đầu
        by_key[key] = ne
        entries.append(ne)
        stats["carried"] += 1
    for r in removed:
        key = (r.get("deletedId", ""), r.get("deletedPosId", ""))
        if key in by_key:
            # đã có mục cho từ này — cập nhật từ giữ theo lần xóa mới nhất
            old = by_key[key]
            if old.get("keptId") != r.get("keptId") or old.get("keptPosId") != r.get("keptPosId"):
                old["keptId"] = r.get("keptId", "")
                old["keptPosId"] = r.get("keptPosId", "")
                stats["updated"] += 1
            continue
        ne = dict(r)
        by_key[key] = ne
        entries.append(ne)
        stats["added"] += 1
    entries.sort(key=lambda e: (CIDX.get(e.get("course", ""), 99),
                                e.get("lesson", ""), e.get("word", "")))
    # --- Kiểm chứng tombstone ---
    errors = []
    for e in entries:
        kid = e.get("keptId", "")
        if not kid or kid not in out_ids:
            errors.append(
                f"tombstone {e.get('deletedPosId') or e.get('deletedId')} "
                f"trỏ tới từ giữ không có trong bộ mới: keptId {kid}")
        did = e.get("deletedId", "")
        dpos = e.get("deletedPosId", "")
        if did and did in out_ids:
            errors.append(
                f"tombstone {dpos or did}: từ bị xóa vẫn còn trong bộ mới "
                f"(deletedId {did})")
        if dpos and dpos in out_pos:
            errors.append(
                f"tombstone {dpos}: từ bị xóa vẫn còn trong bộ mới "
                f"(deletedPosId {dpos})")
    stats["total"] = len(entries)
    return entries, stats, errors


def build(args):
    repo_root = args.repo_root
    vocab_path = args.vocab
    grammar_path = args.grammar
    out_dir = args.out_dir
    vocab = load_json(vocab_path, "vocab")
    grammar = load_json(grammar_path, "grammar")
    if not isinstance(vocab, dict) or vocab.get("format") != "marugoto-vocab-data" \
            or not isinstance(vocab.get("courses"), list):
        fail(f"file vocab sai format (cần marugoto-vocab-data): {vocab_path}")
    if not isinstance(grammar, dict) or grammar.get("format") != "marugoto-grammar-data" \
            or not isinstance(grammar.get("courses"), list):
        fail(f"file grammar sai format (cần marugoto-grammar-data): {grammar_path}")
    staging_list = []
    for sp in args.staging:
        st = load_json(sp, "staging")
        if not isinstance(st, dict) or not isinstance(st.get("courses"), list):
            fail(f"file staging sai format (cần courses[]): {sp}")
        staging_list.append(st)
    in_vocab_counts, in_vocab_total = count_per_lesson(vocab.get("courses", []))
    in_grammar_total = sum(len(l.get("grammar", []))
                           for c in grammar.get("courses", [])
                           for l in c.get("lessons", []))
    # --- Gộp ---
    courses, mstats = merge_vocab(vocab, staging_list)
    g_courses, gstats = merge_grammar(grammar, staging_list)
    # --- Dedup ---
    removed, needs_review = dedup_vocab(courses)
    strip_transient(courses)
    out_counts, out_total = count_per_lesson(courses)
    # --- Kiểm chứng ---
    deleted_ids, deleted_ids_loaded = parse_deleted_ids(args.deleted_ids)
    errors, warnings, details = integrity_checks(
        courses, g_courses, removed, in_vocab_total, mstats["staging_words"],
        in_grammar_total, deleted_ids, deleted_ids_loaded)
    # --- Kiểm tra baseline (lỗ C8b): từ mất khỏi file vào không thấy
    # bằng kiểm tra trong lúc build — so với build-report.json lần trước.
    b_errors, b_warnings, b_details = baseline_check(
        courses, removed, repo_root,
        skip=getattr(args, "no_baseline", False))
    errors.extend(b_errors)
    warnings.extend(b_warnings)
    details["baseline_check"] = b_details
    # --- Chuẩn bị file đầu ra ---
    vocab_out = {"format": vocab.get("format", "marugoto-vocab-data"),
                 "version": vocab.get("version", 1),
                 "exportedAt": vocab.get("exportedAt", ""),
                 "note": vocab.get("note", ""),
                 "courses": courses}
    grammar_out = {"format": grammar.get("format", "marugoto-grammar-data"),
                   "version": grammar.get("version", 1),
                   "exportedAt": grammar.get("exportedAt", ""),
                   "note": grammar.get("note", ""),
                   "courses": g_courses}
    changed = bool(removed) or mstats["staging_words"] > 0 \
        or gstats["staging_points"] > 0
    if changed:
        vocab_out["exportedAt"] = now_iso()
        grammar_out["exportedAt"] = now_iso()
        vocab_out["note"] = (vocab.get("note", "") +
            f" | Build {now_iso()}: gộp {mstats['staging_words']} từ staging, "
            f"xóa {len(removed)} bản trùng.")
        grammar_out["note"] = (grammar.get("note", "") +
            f" | Build {now_iso()}: gộp {gstats['staging_points']} điểm ngữ pháp staging.")
    vocab_bytes = dump_bytes(vocab_out)
    grammar_bytes = dump_bytes(grammar_out)
    # Nếu nội dung không đổi thì file ra phải byte-identical với file vào
    # (không gây diff nhiễu); kiểm tra lại để chắc chắn.
    if not changed:
        for path, data_bytes in ((vocab_path, vocab_bytes), (grammar_path, grammar_bytes)):
            with open(path, "rb") as f:
                if f.read() != data_bytes:
                    errors.append(
                        f"build không đổi dữ liệu nhưng file ra khác file vào: {path} "
                        f"(lỗi serialize — dừng lại)")
    import os
    tomb_existing, tomb_loaded = load_existing_tombstones(
        os.path.join(out_dir, "tombstones.json"))
    tomb_entries, tomb_stats, tomb_errors = merge_tombstones(
        tomb_existing, removed, courses)
    errors.extend(tomb_errors)
    if not tomb_loaded:
        warnings.append("chưa có file tombstones.json — build này tạo mới từ đầu")
    tombstones = {"format": "marugoto-tombstones", "version": 1,
                  "generatedAt": now_iso(),
                  "source": "build 4b: tombstone lịch sử 2d+2e + từ bị xóa ở build này",
                  "entries": tomb_entries}
    tomb_bytes = dump_bytes(tombstones)
    per_lesson = {}
    all_keys = sorted(set(in_vocab_counts) | set(out_counts),
                      key=lambda k: (CIDX.get(k[0], 99), k[1]))
    for k in all_keys:
        per_lesson[f"{k[0]}/{k[1]}"] = {"before": in_vocab_counts.get(k, 0),
                                        "after": out_counts.get(k, 0)}
    report = {
        "format": "marugoto-build-report", "version": 1,
        "generatedAt": now_iso(),
        "inputs": {"vocab": vocab_path, "grammar": grammar_path,
                   "staging": list(args.staging)},
        "status": "ok" if not errors else "fail",
        "errors": errors, "warnings": warnings,
        "counts": {"per_lesson": per_lesson,
                   "total_before": in_vocab_total,
                   "total_staging": mstats["staging_words"],
                   "total_in": in_vocab_total + mstats["staging_words"],
                   "total_after": out_total,
                   "removed": len(removed)},
        "removed": removed,
        "needs_review": needs_review,
        "merge": mstats, "grammar_merge": gstats,
        "tombstones": tomb_stats,
        "checks": details,
        "changed": changed,
        "checksums": {"vocab": checksums(vocab_bytes),
                      "grammar": checksums(grammar_bytes)},
    }
    report_bytes = dump_bytes(report)
    return {"errors": errors, "warnings": warnings, "report": report,
            "vocab_bytes": vocab_bytes, "grammar_bytes": grammar_bytes,
            "tomb_bytes": tomb_bytes, "report_bytes": report_bytes,
            "changed": changed, "out_dir": out_dir}


def main(argv=None):
    ap = argparse.ArgumentParser(description="Build dữ liệu Marugoto (dedup lúc build, giai đoạn 4b).")
    ap.add_argument("--vocab", default=None, help="file vocab.json hiện có")
    ap.add_argument("--grammar", default=None, help="file grammar.json hiện có")
    ap.add_argument("--staging", action="append", default=[],
                    help="file staging JSON để merge thêm (lặp lại được)")
    ap.add_argument("--out-dir", default=None, help="thư mục ghi file ra")
    ap.add_argument("--deleted-ids", default=None,
                    help="file danh sách id đã xóa ở 2e (mặc định data/deleted-ids-2e.txt)")
    ap.add_argument("--check", action="store_true", help="chỉ kiểm tra, không ghi file")
    ap.add_argument("--write", action="store_true", help="ghi file JSON + báo cáo")
    ap.add_argument("--no-baseline", action="store_true",
                    help="bỏ qua kiểm tra baseline — chỉ dùng cho test với dữ liệu giả")
    args = ap.parse_args(argv)
    import os
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    args.repo_root = repo_root
    if args.vocab is None:
        args.vocab = os.path.join(repo_root, "data", "vocab.json")
    if args.grammar is None:
        args.grammar = os.path.join(repo_root, "data", "grammar.json")
    if args.out_dir is None:
        args.out_dir = os.path.join(repo_root, "data")
    if args.deleted_ids is None:
        args.deleted_ids = os.path.join(repo_root, "data", "deleted-ids-2e.txt")
    if args.check and args.write:
        fail("chỉ dùng một trong --check hoặc --write")
    if not args.check and not args.write:
        args.check = True  # mặc định: an toàn, chỉ kiểm tra
    result = build(args)
    print(json.dumps(result["report"], ensure_ascii=False, indent=2))
    if result["errors"]:
        print(f"BUILD FAIL: {len(result['errors'])} lỗi — KHÔNG ghi file, KHÔNG deploy.",
              file=sys.stderr)
        return 1
    if args.write:
        import os
        os.makedirs(result["out_dir"], exist_ok=True)
        with open(os.path.join(result["out_dir"], "vocab.json"), "wb") as f:
            f.write(result["vocab_bytes"])
        with open(os.path.join(result["out_dir"], "grammar.json"), "wb") as f:
            f.write(result["grammar_bytes"])
        with open(os.path.join(result["out_dir"], "build-report.json"), "wb") as f:
            f.write(result["report_bytes"])
        with open(os.path.join(result["out_dir"], "tombstones.json"), "wb") as f:
            f.write(result["tomb_bytes"])
        print(f"BUILD OK: đã ghi data/vocab.json, data/grammar.json, "
              f"data/build-report.json, data/tombstones.json "
              f"(changed={result['changed']}).", file=sys.stderr)
    else:
        print("BUILD OK (chế độ --check, không ghi file).", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
