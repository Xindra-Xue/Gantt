# -*- coding: utf-8 -*-
"""
甘特图本地服务（Python 3，零第三方依赖）

作用：
  1. 静态提供本脚本所在文件夹下的 gantt.html 等文件；
  2. 用 /api/data 读写同文件夹下的 gantt.json —— 目录由服务端自己定位，
     网页不需要（也无法）申请任何本地文件夹授权；
     每次写入 gantt.json 时同步生成同目录的 gantt.svg（README 预览图）。

启动：双击「Gantt.exe」（打包版无终端黑框，弹一个 tkinter 小窗），
      或命令行运行 python gantt.py（源码版保留控制台）
停止：关闭小窗 / Ctrl+C / 关闭控制台窗口
"""
import calendar
import colorsys
import hashlib
import html
import json
import mimetypes
import os
import re
import sys
import threading
import webbrowser
from datetime import date, timedelta
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

# 打包（PyInstaller --onefile）后 __file__ 指向临时解压目录 _MEIxxxxxx，退出即清空，
# 必须把「只读资源」与「可写数据」拆成两个目录，否则数据写进临时目录、关掉就丢。
FROZEN = getattr(sys, "frozen", False)
APP_DIR = os.path.dirname(sys.executable) if FROZEN else os.path.dirname(os.path.abspath(__file__))
RES_DIR = getattr(sys, "_MEIPASS", APP_DIR)
DATA = os.path.join(APP_DIR, "gantt.json")
SVG_FILE = os.path.join(APP_DIR, "gantt.svg")
# GUI 小窗要展示的预览图与窗口图标（源码模式与打包模式路径一致）
GUI_SVG = os.path.join(RES_DIR, "assets", "gantt.svg")
ICON_PNG = os.path.join(RES_DIR, "assets", "icon.png")
HOST = "127.0.0.1"          # 只监听本机，不对外暴露
PORT = 8765                 # 被占用时自动往后找
_WRITE_LOCK = threading.Lock()   # 写 json 与生成 svg 串行，避免并发踩 .tmp

# --noconsole 下 sys.stdout / sys.stderr 为 None，print 会抛 AttributeError；
# 用哑对象兜底，让原有 print 与第三方库都能安全静默运行。
class _Sink(object):
    def write(self, *a):
        return 0
    def flush(self):
        pass
    def isatty(self):
        return False

FIXED_CTYPE = {".html": "text/html", ".svg": "image/svg+xml", ".json": "application/json",
               ".png": "image/png", ".ico": "image/x-icon", ".css": "text/css",
               ".js": "application/javascript"}

# ===== README 预览 SVG：与 gantt.html 一致的布局常量与配色 =====
COL, ROW = 34, 36
PRE_DAYS, PRE_W = 5, 5 * COL        # 与 gantt.html 一致：起始日期之前 5 个只读回看列
HEAD, MONTH_H, DAY_H, FOOT, HBAR = 56, 28, 28, 18, 18
NUM_L = 40                              # 序号列宽（在状态列前）
FIXED_L = NUM_L + 64 + 40               # 序号列 + 状态列 + 锁定列
C_GRID, C_HEAD, C_INK = "#d9d9d9", "#f2f2f2", "#333"
C_GRAY_BAR, C_GREEN, C_LOCKED, C_LATE = "#b9b9b9", "#57c785", "#7f7f7f", "#e04343"
C_BLUE, C_START, C_PLUS = "#4a90e2", "#3fae5a", "#2c7a42"
C_SUNDAY = "#ecf2f9"                # 周日列：与 gantt.html --sunday 一致的柔和浅蓝，仅任务行区

# 依赖箭头：与 gantt.html 的 DEP_COLORS / depColor 完全一致（确定性伪随机、成对同色）
ARROW_W = 10
# 高饱和的红/橙/黄/粉/紫/蓝，刻意避开绿色系（页面主体为绿色，箭头需一眼可辨）
# 24 色不够时按确定性 HSL 序列继续扩展，仍避开绿系色相
DEP_COLORS = ["#e63946", "#ff7a00", "#f7b500", "#ff3d9a", "#8b5cf6", "#2f7ff0",
              "#f03e3e", "#ff9f1c", "#6d3bf5", "#00a6ff", "#d6246e", "#ff5722",
              "#ff2d95", "#b517ff", "#4361ff", "#0091ff", "#ff6d00", "#ffd60a",
              "#f20061", "#8338ec", "#1b6bff", "#e040fb", "#ff2e2e", "#ff8fab"]
def dep_color_at(n):
    """第 n 个候选色；与 gantt.html 的 depColorAt 完全一致"""
    if n < len(DEP_COLORS):
        return DEP_COLORS[n]
    h = (n * 137.508 + 11) % 360
    # 只允许 [0,70) 暖色与 (190,360) 冷色，避开黄绿/绿/青绿；奇偶交替保持暖冷花哨
    if 70 <= h <= 190:
        h = (h - 70) / 120 * 70 if n % 2 == 0 else 190 + (h - 70) / 120 * 170
    r, g, b = colorsys.hls_to_rgb(h / 360.0, .55, .88)
    return "#%02x%02x%02x" % tuple(int(v * 255 + .5) for v in (r, g, b))
def dep_color_map(tasks):
    """与 gantt.html 的 buildDepColorMap 一致：按(任务索引, deps 排序序号)全局依次发唯一颜色。
    返回 {(owner, k): color}；同一种颜色只会分配给一对箭头。"""
    m, used, n = {}, set(), 0
    for i, t in enumerate(tasks):
        for k, j in enumerate(dep_list(t, len(tasks))):
            if j == i:
                continue
            c = dep_color_at(n); n += 1
            while c in used:
                c = dep_color_at(n); n += 1
            used.add(c)
            m[(i, k)] = c
    return m
def dep_list(t, n):
    """等价于网页 normalizeDeps：合法索引、排序后返回"""
    return sorted(j for j in (t.get("deps") or []) if isinstance(j, int) and 0 <= j < n)

def _arrow_path(x, y, left, color):
    """与 gantt.html 的 clip-path:path() 同一套 10x16 几何：Q 曲线把上下两个角削圆、尖端保持尖锐。
    相对坐标平移到 (x,y)，生成绝对坐标 path（不依赖 transform，便于 SVG 预览/小窗解析）。"""
    if left:
        d = ("M %.1f %.1f L %.2f %.2f Q %.1f %.1f %.1f %.1f L %.1f %.1f "
             "Q %.1f %.1f %.2f %.2f Z") % (
                 x, y + 8, x + 6.88, y + 2.50, x + 10, y, x + 10, y + 4, x + 10, y + 12,
                 x + 10, y + 16, x + 6.88, y + 13.50)
    else:
        d = ("M %.1f %.1f L %.2f %.2f Q %.1f %.1f %.1f %.1f L %.1f %.1f "
             "Q %.1f %.1f %.2f %.2f Z") % (
                 x + 10, y + 8, x + 3.12, y + 2.50, x, y, x, y + 4, x, y + 12,
                 x, y + 16, x + 3.12, y + 13.50)
    return '<path d="%s" fill="%s"/>' % (d, color)


# ===== 数据驱动的原生 SVG 预览（全部在本文件内，不新增依赖、不新增脚本文件） =====
def _json_obj():
    if not os.path.exists(DATA):
        return {}
    try:
        txt = open(DATA, "r", encoding="utf-8").read()
        return json.loads(txt) if txt.strip() else {}
    except Exception:
        return {}

def _fingerprint(obj):
    # 语义指纹：忽略每次保存都变化的 savedAt，只比较真正影响界面的数据
    d = {k: v for k, v in obj.items() if k != "savedAt"}
    return hashlib.sha256(json.dumps(d, sort_keys=True, ensure_ascii=False,
                                    separators=(",", ":")).encode("utf-8")).hexdigest()

def _svg_hash():
    if not os.path.exists(SVG_FILE):
        return None
    try:
        head = open(SVG_FILE, "r", encoding="utf-8").read(2048)
    except Exception:
        return None
    m = re.search(r"gantt-svg-hash:\s*([0-9a-f]{64})", head)
    return m.group(1) if m else None

def svg_status():
    """按钮是否变绿：SVG 内嵌的指纹与当前 gantt.json 不一致即为「有改动」。"""
    return {"exists": os.path.exists(SVG_FILE),
            "dirty": _svg_hash() != _fingerprint(_json_obj())}

def _add_months(d, n):
    y, m = d.year, d.month + n
    y += (m - 1) // 12
    m = (m - 1) % 12 + 1
    return date(y, m, min(d.day, calendar.monthrange(y, m)[1]))

def _expand_timeline(obj):
    """与 gantt.html 的 buildTimeline 同构：timeline[0]=起始日，其后按 segments 展开每一天。"""
    ps = obj.get("projectStart")
    if not ps:
        return None, []
    p = ps.split("-")
    start = date(int(p[0]), int(p[1]), int(p[2]))
    tl, cur = [start], start
    for seg in (obj.get("segments") or []):
        unit, cnt = seg.get("unit"), int(seg.get("count", 0))
        if unit == "month":   nxt = _add_months(cur, cnt)
        elif unit == "year":  nxt = _add_months(cur, cnt * 12)
        else:                 nxt = cur + timedelta(days=cnt)
        n = (nxt - cur).days
        for i in range(1, n + 1):
            tl.append(cur + timedelta(days=i))
        cur = nxt
    return start, tl

def _index_of_date(tl, iso):
    if not iso or not isinstance(iso, str):
        return -1
    try:
        p = iso.split("-")
        d = date(int(p[0]), int(p[1]), int(p[2]))
    except Exception:
        return -1
    for i, x in enumerate(tl):
        if x == d:
            return i
    return -1

def _clean_cols(arr, last):
    out = set()
    for c in (arr or []):
        if isinstance(c, (int, float)) and int(c) == c and 0 <= int(c) <= last:
            out.add(int(c))
    return sorted(out)

def _segments(arr):
    """列索引 → 连续段 [(start,end)]，对应 barSegments()。"""
    out = []
    if not arr:
        return out
    s = p = arr[0]
    for c in arr[1:]:
        if c == p + 1: p = c
        else: out.append((s, p)); s = p = c
    out.append((s, p))
    return out

def _wrap_name(name, avail):
    lines, cur, w = [], "", 0.0
    for ch in (name or ""):
        cw = 12.0 if ord(ch) > 127 else 6.6   # 近似 canvas 12px 雅黑字符宽
        if w + cw > avail and cur:
            lines.append(cur); cur, w = ch, cw
        else:
            cur += ch; w += cw
    if cur or not lines:
        lines.append(cur)
    return lines

def _row_height(t, name_w):
    return max(ROW, len(_wrap_name(t.get("name", ""), name_w - 22)) * 18 + 18)

def _esc(s):
    return html.escape(str(s), quote=True)

def _rect(x, y, w, h, fill="none", extra=""):
    return '<rect x="%.1f" y="%.1f" width="%.1f" height="%.1f" fill="%s"%s/>' % (
        x, y, max(0.0, w), max(0.0, h), fill, extra)

def _text(x, y, s, size=11, color=C_INK, anchor="start", weight="", extra=""):
    return '<text x="%.1f" y="%.1f" font-size="%s" fill="%s" text-anchor="%s" ' \
           'dominant-baseline="central"%s%s>%s</text>' % (
        x, y, size, color, anchor,
        (' font-weight="%s"' % weight) if weight else "", extra, _esc(s))

def _line(x1, y1, x2, y2, color, extra=""):
    return '<line x1="%.1f" y1="%.1f" x2="%.1f" y2="%.1f" stroke="%s"%s/>' % (
        x1, y1, x2, y2, color, extra)

def _lock_svg(cx, cy, locked):
    """与 gantt.html 同一把锁：绿色闭锁=已锁定(只读)，灰色开锁=可修改；✔ 完成态强制绿。"""
    col = "#3fae5a" if locked else "#9a9a9a"
    beam = ("M%.1f %.1f V%.1f a2.5 2.5 0 0 1 5 0 V%.1f" % (cx - 2.5, cy - 3.5, cy - 5.5, cy - 3.5)) \
           if locked else ("M%.1f %.1f V%.1f a2.5 2.5 0 0 1 5 0" % (cx - 2.5, cy - 3.5, cy - 5.5))
    return ('<rect x="%.1f" y="%.1f" width="10" height="7" rx="1.5" fill="none" stroke="%s" '
            'stroke-width="1.6"/><path d="%s" fill="none" stroke="%s" stroke-width="1.6" '
            'stroke-linecap="round"/>' % (cx - 5, cy - 3.5, col, beam, col))

def _build_svg(obj, view):
    tasks = obj.get("tasks") or []
    color_map = dep_color_map(tasks)        # 全局唯一配色，与网页 buildDepColorMap 一致
    name_w = int(obj.get("NAME_W") or 296)
    left_w = FIXED_L + name_w
    start, tl = _expand_timeline(obj)
    plus_col = len(tl)                       # 末尾 + 号格所在列
    total_cols = len(tl) + (1 if start else 0)
    content_w = (total_cols + PRE_DAYS) * COL
    try: view_w = int(view.get("viewWidth") or 0)
    except Exception: view_w = 0
    if view_w <= 0:
        view_w = max(200, 1280 - 48 - left_w)
    view_w = max(200, min(view_w, 4000))
    try: scroll_left = int(view.get("scrollLeft") or 0)
    except Exception: scroll_left = 0
    scroll_left = max(0, min(scroll_left, max(0, content_w - view_w)))

    row_hs = [_row_height(t, name_w) for t in tasks]
    # 依赖阻塞：任一被依赖任务不是 ✔ 即成立（与网页 depBlocking 一致）
    # 只强制状态灰圈、锁住绿条，不参与锁色
    dep_flags = [any(tasks[j].get("status") != "done" for j in dep_list(t, len(tasks)))
                 for t in tasks]
    rows_h = sum(row_hs)
    pad_x, gy, title_y = 24, 46, 30
    rx = pad_x + left_w                      # 右侧可视区左边界（画布坐标）
    ox = rx - scroll_left                    # 右侧内容原点
    rows_top = gy + HEAD
    foot_top = rows_top + rows_h
    hbar_top = foot_top + FOOT
    W, H = pad_x + left_w + view_w + 24, hbar_top + HBAR + 12
    X = lambda c: ox + (c + PRE_DAYS) * COL   # timeline 列索引 → 画布 x
    PX = lambda c: ox + c * COL               # 含前置回看列的内容列索引 → 画布 x
    out = []

    out.append('<?xml version="1.0" encoding="UTF-8"?>')
    out.append('<!-- gantt-svg-hash: %s -->' % _fingerprint(obj))
    out.append('<svg xmlns="http://www.w3.org/2000/svg" width="%d" height="%d" viewBox="0 0 %d %d">' % (W, H, W, H))
    out.append('<style>text{font-family:"Microsoft YaHei",Arial,sans-serif}</style>')
    out.append('<defs><clipPath id="viewClip">%s</clipPath></defs>' % _rect(rx, gy, view_w, hbar_top - gy, "#fff"))
    out.append(_rect(0, 0, W, H, "#ffffff"))
    out.append(_text(pad_x, title_y, "项目进度", 18, C_INK, "start", "600"))
    out.append(_rect(pad_x, gy, left_w + view_w, hbar_top - gy, "none", ' stroke="%s"' % C_GRID))

    # ---- 左列：表头 / 任务行 / 底部 + 号 ----
    x = pad_x
    for i, (w, label) in enumerate([(NUM_L, "序号"), (64, "任务状态"), (name_w, "任务名称"), (40, "锁定")]):
        out.append(_rect(x, gy, w, HEAD, C_HEAD))
        if label:
            out.append(_text(x + w / 2, gy + HEAD / 2, label, 12, C_INK, "middle", "600"))
        if i < 3:
            out.append(_line(x + w, gy, x + w, gy + HEAD, C_GRID))
        x += w
    out.append(_line(pad_x, gy + HEAD, pad_x + left_w, gy + HEAD, C_GRID))

    ry = rows_top
    for i, t in enumerate(tasks):
        rh = row_hs[i]
        out.append(_line(pad_x, ry + rh, pad_x + left_w, ry + rh, "#e6e6e6"))
        sx = pad_x + NUM_L + 32
        # 与网页一致：依赖阻塞时状态圆圈强制显示灰色（显示层，不改 json 里的 status）
        dep_block = dep_flags[i]
        st = "gray" if dep_block else t.get("status")
        if st == "green":
            out.append('<circle cx="%.1f" cy="%.1f" r="6" fill="#3fae5a"/>' % (sx, ry + rh / 2))
        elif st == "done":
            out.append(_text(sx, ry + rh / 2, "✔", 15, "#3fae5a", "middle", "700"))
        else:
            out.append('<circle cx="%.1f" cy="%.1f" r="6" fill="#bdbdbd"/>' % (sx, ry + rh / 2))
        out.append(_text(pad_x + NUM_L / 2, ry + rh / 2, str(i + 1), 11, "#666", "middle"))
        out.append(_line(pad_x + NUM_L, ry, pad_x + NUM_L, ry + rh, "#ededed"))
        out.append(_line(pad_x + 104, ry, pad_x + 104, ry + rh, "#ededed"))
        lock_x = pad_x + 104 + name_w
        out.append(_line(lock_x, ry, lock_x, ry + rh, "#ededed"))
        # 与网页一致：手动锁定 / ✔ 完成态 二者任一成立即为绿色闭锁；依赖阻塞不参与锁色
        locked = bool(t.get("locked")) or t.get("status") == "done"
        out.append(_lock_svg(lock_x + 20, ry + rh / 2, locked))
        for k, ln in enumerate(_wrap_name(t.get("name", ""), name_w - 22)):
            out.append(_text(pad_x + 104 + 10, ry + 18 + k * 18, ln, 12, C_INK))
        ry += rh

    out.append(_rect(pad_x, foot_top, left_w, FOOT, "#ffffff"))
    out.append(_line(pad_x, foot_top, pad_x + left_w, foot_top, C_GRID))
    out.append(_text(pad_x + left_w / 2, foot_top + FOOT / 2, "+", 15, C_INK, "middle"))

    # ---- 底部横向滑块（常驻） ----
    out.append(_rect(rx, foot_top, view_w, FOOT, "#f1f1f1"))
    out.append(_line(rx, foot_top, rx + view_w, foot_top, C_GRID))
    out.append(_text(rx + 8, foot_top + FOOT / 2, "‹", 12, "#555", "middle"))
    out.append(_text(rx + view_w - 8, foot_top + FOOT / 2, "›", 12, "#555", "middle"))
    track_x, track_w = rx + 16, view_w - 32
    ratio = (view_w / content_w) if content_w else 1
    if ratio < 1:
        tw = max(24, round(track_w * ratio))
        max_scroll, max_left = content_w - view_w, track_w - tw
        left = (scroll_left / max_scroll) * max_left if max_scroll > 0 else 0
        out.append(_rect(track_x + left, foot_top + 3, tw, 11, "#bdbdbd", ' rx="5.5"'))

    # ---- 右侧可视区（整体裁切） ----
    g = []
    # 表头日期序列 = 起始日前 5 天 + timeline，与网页 renderAxis 一致
    axis_dates = ([start - timedelta(days=PRE_DAYS - p) for p in range(PRE_DAYS)] if start else []) + tl
    g.append(_rect(ox, gy, content_w, HEAD, C_HEAD))
    g.append(_line(ox, gy + HEAD, ox + content_w, gy + HEAD, C_GRID))
    by_month, i = [], 0
    while i < len(axis_dates):
        key, j = (axis_dates[i].year, axis_dates[i].month), i + 1
        while j < len(axis_dates) and (axis_dates[j].year, axis_dates[j].month) == key:
            j += 1
        by_month.append((i, j, "%d-%02d" % (axis_dates[i].year, axis_dates[i].month)))
        i = j
    for s, e, label in by_month:
        g.append(_line(PX(e), gy, PX(e), gy + MONTH_H, C_GRID))
        g.append(_text((PX(s) + PX(e)) / 2, gy + MONTH_H / 2, label, 11, C_INK, "middle"))
    g.append(_rect(X(plus_col), gy, COL, MONTH_H, C_HEAD))
    g.append(_line(ox, gy + MONTH_H, ox + content_w, gy + MONTH_H, C_GRID))
    dy = gy + MONTH_H
    # 前置 5 个只读回看列：浅灰底、灰字，与网页 .day.pre-day 一致
    for p in range(PRE_DAYS):
        pd = axis_dates[p] if start else None
        if pd is None: break
        g.append(_rect(PX(p), dy, COL, DAY_H, "#f7f7f7"))
        g.append(_line(PX(p + 1), dy, PX(p + 1), dy + DAY_H, "#cfcfcf", ' stroke-dasharray="1 2"'))
        g.append(_text(PX(p) + COL / 2, dy + DAY_H / 2, str(pd.day), 11, "#aaaaaa", "middle"))
    if start:
        g.append(_rect(X(0), dy, COL, DAY_H, C_START))
        g.append(_text(X(0) + COL / 2, dy + DAY_H / 2,
                       "%d/%d" % (start.month, start.day), 11, "#ffffff", "middle", "600"))
    for k in range(1, len(tl)):
        g.append(_line(X(k + 1), dy, X(k + 1), dy + DAY_H, "#cfcfcf", ' stroke-dasharray="1 2"'))
        g.append(_text(X(k) + COL / 2, dy + DAY_H / 2, str(tl[k].day), 11, "#555", "middle"))
    g.append(_rect(X(plus_col), dy, COL, DAY_H, C_HEAD))
    g.append(_text(X(plus_col) + COL / 2, dy + DAY_H / 2, "+", 16, C_PLUS, "middle", "700"))

    ry = rows_top
    last = len(tl) - 1
    for i, t in enumerate(tasks):
        rh = row_hs[i]
        # 周日列底色：先于网格线/进度条绘制，整列纵向贯通（含前置回看列，起始格不染色）
        for k, d in enumerate(axis_dates):
            if k != PRE_DAYS and d.weekday() == 6:
                g.append(_rect(PX(k), ry, COL, rh, C_SUNDAY))
        for k in range(total_cols + PRE_DAYS):
            g.append(_line(PX(k + 1), ry, PX(k + 1), ry + rh, "#e2e2e2", ' stroke-dasharray="1 2"'))
        g.append(_line(ox, ry + rh, ox + content_w, ry + rh, "#e6e6e6"))
        planned = _clean_cols(t.get("bars"), last)
        actual = [c for c in _clean_cols(t.get("gbars"), last) if c in planned]
        max_planned = max(planned) if planned else -1
        green_count = len([c for c in actual if c <= max_planned]) if planned else 0
        pct_val = green_count / len(planned) * 100 if planned else 0
        reached = bool(planned) and green_count >= len(planned)
        done = t.get("status") == "done"
        stop_idx = _index_of_date(tl, t.get("lateStop"))
        if reached and stop_idx < 0 and not done and start:
            stop_idx = (date.today() - start).days
        red_start = max_planned + 1
        today_idx = (date.today() - start).days if start else -1
        red_end = (stop_idx if stop_idx >= 0 else -1) if (done or reached) else today_idx
        red_end = max(-1, min(red_end, last))
        red_on = bool(planned) and max_planned >= 0 and red_end >= red_start
        mid = ry + (rh - 16) / 2
        for s, e in _segments(planned):
            g.append(_rect(X(s), mid, (e - s + 1) * COL, 16, C_GRAY_BAR, ' rx="3"'))
        locked = dep_flags[i] or t.get("status") == "gray"   # 灰态(含依赖阻塞)下实际条转深灰锁定色
        for s, e in _segments(actual):
            g.append(_rect(X(s), mid, (e - s + 1) * COL, 16,
                           C_LOCKED if locked else C_GREEN, ' rx="3"'))
        if red_on:
            g.append(_rect(X(red_start), mid, (red_end - red_start + 1) * COL, 16, C_LATE, ' rx="3"'))
        end_col = red_end if red_on else (max(actual) if actual else -1)
        if end_col >= 0 and planned:
            g.append(_text(X(end_col) + COL / 2, mid + 8, "%.1f%%" % pct_val, 10, "#ffffff", "middle"))
        # 依赖箭头：本任务在灰条最前面画向右半菱形(每个依赖一个)，被依赖任务在灰条末端同色向右半菱形
        if max_planned >= 0:
            od_all = dep_list(t, len(tasks))
            od_valid = [j for j in od_all if j != i]
            # 整组紧贴灰条前端左侧，按依赖顺序依次往右(后放)，不覆盖灰条
            sx = X(min(planned))
            front_base = sx - len(od_valid) * ARROW_W
            ln = 0
            for k, j in enumerate(od_all):
                if j == i: continue
                g.append(_arrow_path(front_base + ln * ARROW_W, mid, False, color_map[(i, k)]))
                ln += 1
            ex = X(max_planned + 1)
            rn = 0
            for oi, o in enumerate(tasks):
                if oi == i: continue
                od = dep_list(o, len(tasks))
                if i not in od: continue
                x = ex + rn * ARROW_W
                g.append(_arrow_path(x, mid, False, color_map[(oi, od.index(i))]))
                rn += 1
        ry += rh

    # 行区内的蓝色虚线（钳制到可视区边线）
    def clampx(cx):
        return max(0, min(cx - scroll_left, view_w - 1))
    today_x = PRE_W + today_idx * COL + COL / 2 if start else PRE_W
    end_idx = _index_of_date(tl, obj.get("endDate"))
    end_x = PRE_W + end_idx * COL + COL / 2 if end_idx >= 0 else None
    for cx in [today_x] + ([end_x] if end_x is not None else []):
        if cx is None: continue
        px = rx + clampx(cx)
        g.append(_line(px, rows_top, px, foot_top, C_BLUE,
                       ' stroke-dasharray="3 3" opacity="0.85"'))
    out.append('<g clip-path="url(#viewClip)">' + "".join(g) + '</g>')

    # 左面板右边缘竖线（即「任务名称」单元格的右边线）：对应 gantt.html .left 的 border-right。
    # 放在裁切组之外，避免被 viewClip 裁掉半个线宽；纵向贯穿表头、任务行与底部 + 号行。
    out.append(_line(rx, gy, rx, hbar_top, C_GRID))

    # ---- 浮层圆点与气泡（不受裁切，中心与虚线严格重合） ----
    px_today = rx + clampx(today_x)
    out.append('<circle cx="%.1f" cy="%.1f" r="3.5" fill="%s"/>' % (px_today, gy + 26.5, C_BLUE))
    tlabel = "%d/%d" % (date.today().month, date.today().day)
    out.append(_rect(px_today - 16, gy + 30, 32, 12, "#ffffff"))
    out.append(_text(px_today, gy + 36, tlabel, 10, C_BLUE, "middle"))
    if end_idx >= 0 and end_idx < len(tl):
        px_end = rx + clampx(end_x)
        out.append('<circle cx="%.1f" cy="%.1f" r="3.5" fill="#ffffff" stroke="%s" stroke-width="1.5"/>' % (px_end, gy + 26.5, C_BLUE))
        elabel = "%d/%d" % (tl[end_idx].month, tl[end_idx].day)
        out.append(_rect(px_end - 20, gy + 30, 40, 13, C_LATE, ' rx="2"'))
        out.append(_text(px_end, gy + 36.5, elabel, 10, "#ffffff", "middle", "600"))
    out.append('</svg>')
    return "\n".join(out), W, H

def generate_preview_svg(view):
    obj = _json_obj()
    svg, w, h = _build_svg(obj, view or {})
    tmp = SVG_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(svg)
    os.replace(tmp, SVG_FILE)   # 原子替换
    return w, h


class Handler(BaseHTTPRequestHandler):
    server_version = "GanttLocal/1.0"

    def log_message(self, fmt, *args):
        pass  # 静默，避免每次自动保存都刷屏

    def _send(self, code, body, ctype="application/json; charset=utf-8"):
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        try:
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def do_GET(self):
        path = self.path.split("?", 1)[0]
        if path in ("/api/svg-status", "/api/svg-status/"):
            return self._send(200, json.dumps(svg_status()))
        if path in ("/api/data", "/api/data/"):
            return self._read_data()
        return self._static(path)

    def do_POST(self):
        path = self.path.split("?", 1)[0]
        if path in ("/api/generate-svg", "/api/generate-svg/"):
            try:
                n = int(self.headers.get("Content-Length", "0"))
                view = json.loads(self.rfile.read(n).decode("utf-8"))
            except Exception:
                view = {}
            try:
                with _WRITE_LOCK:
                    w, h = generate_preview_svg(view)
            except Exception as e:
                return self._send(500, json.dumps({"error": "svg failed: %s" % e}))
            return self._send(200, json.dumps({"ok": True, "file": "gantt.svg",
                                               "width": w, "height": h, "dirty": False}))
        if path not in ("/api/data", "/api/data/"):
            return self._send(404, "not found", "text/plain; charset=utf-8")
        try:
            n = int(self.headers.get("Content-Length", "0"))
            obj = json.loads(self.rfile.read(n).decode("utf-8"))
        except Exception as e:
            return self._send(400, json.dumps({"error": "invalid json: %s" % e}))
        # 当前可视区由前端放在请求头里，只用于裁切 SVG，不写进 gantt.json
        try:
            view = json.loads(self.headers.get("X-Gantt-View") or "{}")
        except Exception:
            view = {}
        svg_err = None
        try:
            with _WRITE_LOCK:
                tmp = DATA + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump(obj, f, ensure_ascii=False, indent=2)
                os.replace(tmp, DATA)  # 原子替换，避免写一半被读到
                # 写 gantt.json 的同时生成 gantt.svg，两者始终对应同一份数据
                try:
                    generate_preview_svg(view)
                except Exception as e:
                    svg_err = e      # SVG 失败不影响数据落盘
        except Exception as e:
            return self._send(500, json.dumps({"error": "write failed: %s" % e}))
        if svg_err:
            print("[gantt] 生成 SVG 失败: %s" % svg_err, flush=True)
        return self._send(200, '{"ok":true}')

    def _read_data(self):
        # 文件不存在则自动创建（空文件），并返回空对象让前端写入默认状态
        if not os.path.exists(DATA):
            try:
                with open(DATA, "w", encoding="utf-8") as f:
                    f.write("")
            except Exception as e:
                return self._send(500, json.dumps({"error": "create failed: %s" % e}))
            return self._send(200, "{}")
        try:
            with open(DATA, "r", encoding="utf-8") as f:
                txt = f.read()
            if not txt.strip():
                return self._send(200, "{}")
            json.loads(txt)  # 校验，坏数据不静默吞掉
            return self._send(200, txt)
        except Exception as e:
            return self._send(500, json.dumps({"error": "read failed: %s" % e}))

    def _static(self, path):
        rel = path.lstrip("/") or "gantt.html"
        fp = os.path.normpath(os.path.join(RES_DIR, rel))
        # 防目录穿越：只允许资源目录内的文件
        try:
            if os.path.commonpath([RES_DIR, fp]) != RES_DIR:
                return self._send(403, "forbidden", "text/plain; charset=utf-8")
        except ValueError:
            return self._send(403, "forbidden", "text/plain; charset=utf-8")
        if not os.path.isfile(fp):
            return self._send(404, "not found", "text/plain; charset=utf-8")
        # frozen 环境读不到系统 MIME 表，常见后缀直接兜底
        ctype = FIXED_CTYPE.get(os.path.splitext(fp)[1].lower()) or \
                mimetypes.guess_type(fp)[0] or "application/octet-stream"
        if ctype.startswith("text/") or ctype in ("application/javascript", "application/json"):
            ctype += "; charset=utf-8"
        with open(fp, "rb") as f:
            return self._send(200, f.read(), ctype)


# ===== tkinter 小窗（打包 --noconsole 时启用）=====
# tkinter 标准库不认 SVG（Tk 8.6 无 tksvg），也不想为一张预览图引入
# cairosvg/Pillow 这类带原生 DLL 的重依赖。gantt.svg 是数据驱动的原生
# rect/line/text/circle，直接解析后用 Canvas 重画即可，纯标准库、矢量保真。
def _tag(e):
    return e.tag.split("}", 1)[-1]


def _fnum(e, k, d=0.0):
    try:
        return float(e.get(k, d))
    except (TypeError, ValueError):
        return d


def _clip_line(x1, y1, x2, y2, box):
    """Liang-Barsky：把线段裁到 clip 矩形内"""
    xmin, ymin, xmax, ymax = box
    dx, dy = x2 - x1, y2 - y1
    t0, t1 = 0.0, 1.0
    for p, q in ((-dx, x1 - xmin), (dx, xmax - x1), (-dy, y1 - ymin), (dy, ymax - y1)):
        if p == 0:
            if q < 0:
                return None
        else:
            r = q / p
            if p < 0:
                t0 = max(t0, r)
            else:
                t1 = min(t1, r)
            if t0 > t1:
                return None
    return (x1 + t0 * dx, y1 + t0 * dy, x1 + t1 * dx, y1 + t1 * dy)


def _clip_rect(x, y, w, h, box):
    xmin, ymin, xmax, ymax = box
    a, b, c, d = max(x, xmin), max(y, ymin), min(x + w, xmax), min(y + h, ymax)
    return (a, b, c, d) if c > a and d > b else None


def _round_rect(cv, x1, y1, x2, y2, r, fill):
    r = min(r, (x2 - x1) / 2, (y2 - y1) / 2)
    if r <= 0:
        cv.create_rectangle(x1, y1, x2, y2, fill=fill, outline="")
        return
    cv.create_rectangle(x1 + r, y1, x2 - r, y2, fill=fill, outline="")
    cv.create_rectangle(x1, y1 + r, x2, y2 - r, fill=fill, outline="")
    for cx, cy in ((x1 + r, y1 + r), (x2 - r, y1 + r),
                   (x1 + r, y2 - r), (x2 - r, y2 - r)):
        cv.create_oval(cx - r, cy - r, cx + r, cy + r, fill=fill, outline="")


def _draw_svg(cv, svg_text, scale):
    """把 gantt.svg 的原生图元画到 tkinter Canvas；处理 clipPath 裁切"""
    import xml.etree.ElementTree as ET
    root = ET.fromstring(svg_text)
    W, H = _fnum(root, "width", 1119), _fnum(root, "height", 294)
    S = lambda v: v * scale
    clips = {}
    for cp in root.iter():
        if _tag(cp) == "clipPath":
            for ch in cp:
                if _tag(ch) == "rect":
                    clips["#" + cp.get("id", "")] = (
                        _fnum(ch, "x"), _fnum(ch, "y"),
                        _fnum(ch, "x") + _fnum(ch, "width", W),
                        _fnum(ch, "y") + _fnum(ch, "height", H))

    def clip_of(node, inherited):
        cp = node.get("clip-path", "")
        return clips.get(cp[4:-1], inherited) if cp.startswith("url(#") else inherited

    def walk(node, clip):
        t = _tag(node)
        if t in ("defs", "style", "clipPath", "title", "desc"):
            return
        clip = clip_of(node, clip)
        if t == "g":
            for ch in node:
                walk(ch, clip)
            return
        if t == "rect":
            x, y, w, h = _fnum(node, "x"), _fnum(node, "y"), _fnum(node, "width"), _fnum(node, "height")
            cut = False
            if clip:
                r = _clip_rect(x, y, w, h, clip)
                if r is None:
                    return
                x, y, w, h = r[0], r[1], r[2] - r[0], r[3] - r[1]
                cut = True
            fill, outline = node.get("fill", "#000"), node.get("stroke", "")
            x1, y1, x2, y2 = S(x), S(y), S(x + w), S(y + h)
            if _fnum(node, "rx") > 0 and not cut and fill != "none":
                _round_rect(cv, x1, y1, x2, y2, S(_fnum(node, "rx")), fill)
            else:
                cv.create_rectangle(x1, y1, x2, y2,
                                    fill="" if fill == "none" else fill,
                                    outline=outline,
                                    width=max(1, int(S(_fnum(node, "stroke-width", 1)))))
        elif t == "line":
            x1, y1 = _fnum(node, "x1"), _fnum(node, "y1")
            x2, y2 = _fnum(node, "x2"), _fnum(node, "y2")
            if clip:
                r = _clip_line(x1, y1, x2, y2, clip)
                if r is None:
                    return
                x1, y1, x2, y2 = r
            kw = {"fill": node.get("stroke", "#000"),
                  "width": max(1, int(S(_fnum(node, "stroke-width", 1))))}
            d = node.get("stroke-dasharray")
            if d:
                kw["dash"] = tuple(max(1, int(S(float(v)))) for v in d.replace(",", " ").split())
            cv.create_line(S(x1), S(y1), S(x2), S(y2), **kw)
        elif t == "text":
            x, y = _fnum(node, "x"), _fnum(node, "y")
            if clip and not (clip[0] <= x <= clip[2] and clip[1] <= y <= clip[3]):
                return
            fs = max(6, int(round(S(_fnum(node, "font-size", 11)))))
            weight = "bold" if node.get("font-weight") in ("600", "700", "bold") else "normal"
            anchor = "center" if node.get("text-anchor", "start") == "middle" else "w"
            cv.create_text(S(x), S(y), text=node.text or "",
                           fill=node.get("fill", "#333"),
                           font=("Microsoft YaHei", fs, weight), anchor=anchor)
        elif t in ("polygon", "path"):
            # 依赖箭头：path 是 _arrow_path 生成的 M/L/Q/.../Z 绝对坐标，Q 控制点按折线近似；
            # polygon 兼容旧版箭头的 points
            raw = node.get("points", "") if t == "polygon" else node.get("d", "")
            nums = [float(v) for v in re.findall(r"-?\d+(?:\.\d+)?", raw)]
            pts = [(nums[i], nums[i + 1]) for i in range(0, len(nums) - 1, 2)]
            if len(pts) < 3:
                return
            if clip and any(not (clip[0] <= px <= clip[2] and clip[1] <= py <= clip[3])
                            for px, py in pts):
                return
            cv.create_polygon([S(v) for p in pts for v in p],
                              fill=node.get("fill", "#000"), outline="")
        elif t == "circle":
            cx, cy, r = _fnum(node, "cx"), _fnum(node, "cy"), _fnum(node, "r")
            if clip and not (clip[0] <= cx <= clip[2] and clip[1] <= cy <= clip[3]):
                return
            fill = node.get("fill", "#000")
            cv.create_oval(S(cx - r), S(cy - r), S(cx + r), S(cy + r),
                           fill="" if fill == "none" else fill,
                           outline=node.get("stroke", ""),
                           width=max(1, int(S(_fnum(node, "stroke-width", 1)))))

    for ch in root:
        walk(ch, None)


def _png_to_ico(png_path):
    """把 PNG 塞进 ICO 容器（Vista+ 支持 PNG 压缩图标），零依赖生成临时 .ico"""
    import struct
    import tempfile
    b = open(png_path, "rb").read()
    w, h = struct.unpack(">II", b[16:24])
    # ICONDIR(6) + ICONDIRENTRY(16) + PNG 数据；offset 固定 22
    hdr = struct.pack("<HHH", 0, 1, 1)
    ent = struct.pack("<BBBBHHII", w if w < 256 else 0, h if h < 256 else 0,
                      0, 0, 1, 32, len(b), 22)
    p = os.path.join(tempfile.gettempdir(), "gantt_icon_%d.ico" % os.getpid())
    with open(p, "wb") as f:
        f.write(hdr + ent + b)
    return p


def run_gui(srv, url):
    """小窗承载服务生命周期：关窗即停服务；窗口里展示内嵌的 assets/gantt.svg"""
    import tkinter as tk
    import xml.etree.ElementTree as ET
    root = tk.Tk()
    root.title("Gantt")
    root.resizable(False, False)
    # Windows 下 iconphoto(PNG) 不设 WM_SETICON，标题栏仍是默认图标；
    # 用 PNG-in-ICO 走 iconbitmap 才会真正换掉标题栏/任务栏图标。
    try:
        root.iconbitmap(_png_to_ico(ICON_PNG))
    except Exception:
        try:
            root._icon = tk.PhotoImage(file=ICON_PNG)   # 留住引用，否则被 GC 回收
            root.iconphoto(True, root._icon)
        except Exception:
            pass
    txt, w, h = None, 1119, 294
    try:
        txt = open(GUI_SVG, "r", encoding="utf-8").read()
        r = ET.fromstring(txt)
        w, h = _fnum(r, "width", 1119), _fnum(r, "height", 294)
    except Exception:
        pass
    scale = min(1.0, 700.0 / w)
    cv = tk.Canvas(root, width=int(round(w * scale)), height=int(round(h * scale)),
                   bg="#ffffff", highlightthickness=0)
    cv.pack(padx=10, pady=(10, 4))
    if txt:
        try:
            _draw_svg(cv, txt, scale)
        except Exception:
            pass
    # 底部服务信息：左对齐多行文本，pid/path 取本次运行的真实值
    info = "\n".join([
        "Gantt server running...",
        "pid: %d" % os.getpid(),
        "path: %s" % APP_DIR,
        "product: gantt.json, gantt.svg",
    ])
    tk.Label(root, text=info, fg="#888888", font=("Microsoft YaHei", 9),
             justify="left", anchor="w").pack(fill="x", padx=14)
    # url 放最后一行，做成可单击的超链接（点击用默认浏览器打开）
    link = tk.Label(root, text="url: " + url, fg="#2a6fdb", cursor="hand2",
                    font=("Microsoft YaHei", 9, "underline"),
                    justify="left", anchor="w")
    link.pack(fill="x", padx=14, pady=(0, 8))
    link.bind("<Button-1>", lambda e: webbrowser.open(url))
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    if "--no-browser" not in sys.argv:
        t = threading.Timer(0.8, lambda: webbrowser.open(url))
        t.daemon = True
        t.start()

    def on_close():
        try:
            srv.shutdown()
        except Exception:
            pass
        root.destroy()

    root.protocol("WM_DELETE_WINDOW", on_close)
    root.mainloop()
    try:
        srv.server_close()
    except Exception:
        pass
    os._exit(0)     # 确保后台线程、Timer 不会把进程吊住


class Server(ThreadingHTTPServer):
    # Windows 下 allow_reuse_address=1 会让多个实例同时绑定同一端口而不报错，
    # 端口顺延逻辑随之失效；显式关掉。
    allow_reuse_address = False
    daemon_threads = True


def main():
    # 打包版一律弹小窗（PyInstaller 6.x 的 --noconsole 下 sys.stdout 未必是 None，
    # 不能靠它判断）；源码模式保留控制台，--gui 可手动预览窗口，--no-gui 可关闭。
    gui_mode = ("--gui" in sys.argv) or (FROZEN and "--no-gui" not in sys.argv)
    if gui_mode:
        sys.stdout = sys.stderr = _Sink()
    else:
        try:
            sys.stdout.reconfigure(encoding="utf-8")
        except Exception:
            pass
    port = PORT
    for a in sys.argv[1:]:
        if a.startswith("--port="):
            try:
                port = int(a.split("=", 1)[1])
            except ValueError:
                pass
    srv = None
    for _ in range(20):
        try:
            srv = Server((HOST, port), Handler)
            break
        except OSError:
            port += 1
    if srv is None:
        print("端口 %d~%d 均被占用，无法启动" % (PORT, PORT + 19))
        sys.exit(1)

    # 启动时对齐一次：若上一次运行遗留的 gantt.svg 与 gantt.json 不同步，立即补齐，
    # 避免「旧进程期间改了数据、重启后却没有任何写盘动作」造成预览图停留在旧内容
    try:
        if svg_status()["dirty"]:
            generate_preview_svg({})
    except Exception as e:
        print("[gantt] 启动时生成 SVG 失败: %s" % e)

    url = "http://%s:%d/gantt.html" % (HOST, port)
    print("=" * 52)
    print("甘特图本地服务已启动")
    print("  目录: %s" % APP_DIR)
    print("  数据: %s" % DATA)
    print("  地址: %s" % url)
    print("  关闭小窗或按 Ctrl+C 停止服务")
    print("=" * 52)
    if gui_mode:
        run_gui(srv, url)
        return
    if "--no-browser" not in sys.argv:
        threading.Timer(0.6, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        print("\n服务已停止")
    finally:
        srv.server_close()


if __name__ == "__main__":
    main()
