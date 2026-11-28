"""Shared vector typography and board drawing. Coordinates are in points."""
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import os
import shutil
import subprocess

import reportlab
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas


INK, TEAL, OCHRE = "#183650", "#00766D", "#A34F18"
MUTED, RULE, LINE = "#4D5E69", "#B8C5C9", "#84959E"
SEA, SAND, PAPER = "#D9EEEA", "#F6E8DC", "#FFFFFF"
WIDTH = 448


def page(script, height, title):
    fonts = Path(reportlab.__file__).parent / "fonts"
    for name, face in (("Print", "Vera.ttf"), ("PrintBold", "VeraBd.ttf")):
        pdfmetrics.registerFont(TTFont(name, str(fonts / face)))
    roots = []
    if "WINDIR" in os.environ:
        roots.append(Path(os.environ["WINDIR"]) / "Fonts" / "arial.ttf")
    if shutil.which("fc-match"):
        match = subprocess.check_output(["fc-match", "-f", "%{file}", "DejaVu Sans"], text=True)
        roots.append(Path(match.strip()))
    from reportlab.rl_config import TTFSearchPath
    roots.extend(Path(root)/name for root in TTFSearchPath for name in ("Arial.ttf", "DejaVuSans.ttf"))
    source = next((font for font in roots if font.is_file()), None)
    if source is None:
        raise RuntimeError("Install Arial or DejaVu Sans for the mathematical glyphs.")
    pdfmetrics.registerFont(TTFont("MathPrint", str(source)))
    c = Canvas(str(Path(script).with_suffix(".pdf")), pagesize=(WIDTH, height), invariant=1)
    c.setTitle(title)
    c.setAuthor("")
    return c


def text(c, x, y, value, size=8.5, color=INK, bold=False, align="left"):
    parts = []
    for char in str(value):
        font, height, offset = "PrintBold" if bold else "Print", size, 0
        if char in "ψστΣ⁴′":
            font = "MathPrint"
        elif char in "₀₁₂₃₄":
            char, height, offset = str("₀₁₂₃₄".index(char)), size*.72, -size*.18
        parts.append((char, font, height, offset, pdfmetrics.stringWidth(char, font, height)))
    width = sum(run[-1] for run in parts)
    x -= width * {"left": 0, "center": .5, "right": 1}[align]
    c.setFillColor(HexColor(color))
    for char, font, height, offset, step in parts:
        c.setFont(font, height)
        c.drawString(x, y+offset, char)
        x += step


def path(c, points, color=INK, weight=1, dash=()):
    c.saveState()
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(weight)
    c.setDash(dash)
    line = c.beginPath()
    line.moveTo(*points[0])
    for pt in points[1:]:
        line.lineTo(*pt)
    c.drawPath(line)
    c.restoreState()


def rect(c, x, y, w, h, fill=PAPER, outline=RULE, weight=.55):
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(outline))
    c.setLineWidth(weight)
    c.rect(x, y, w, h, fill=1, stroke=1)


def dot(c, x, y, radius, fill=TEAL, outline=None):
    c.setFillColor(HexColor(fill))
    c.setStrokeColor(HexColor(outline or fill))
    c.setLineWidth(.8)
    c.circle(x, y, radius, stroke=1, fill=1)


def board(c, x, top, pitch, rows, matrix=False, marked=(), row_tints=None, edge_marks=None):
    """For masks, the row index is a Latin column and the column index is a symbol."""
    n = len(rows[0])
    for j in range(n):
        text(c, x+(j+.5)*pitch, top+4, j+1, 7, MUTED, align="center")
    for i, row in enumerate(rows):
        cy = top-(i+.5)*pitch
        text(c, x-5, cy-2.6, i+1, 7, MUTED, align="right")
        for j, val in enumerate(row):
            cx = x+(j+.5)*pitch
            hit = (i, j) in marked
            tint = (row_tints or {}).get(i, PAPER)
            rect(c, cx-pitch/2, cy-pitch/2, pitch, pitch, SAND if hit else tint)
    if edge_marks:
        points = [(x+(j+.5)*pitch, top-(i+.5)*pitch) for i, j in edge_marks]
        path(c, points + [points[0]], OCHRE, 1.3, (2, 1.6))
    for i, row in enumerate(rows):
        for j, val in enumerate(row):
            cx, cy = x+(j+.5)*pitch, top-(i+.5)*pitch
            if matrix:
                if val:
                    dot(c, cx, cy, pitch*.19, OCHRE if (i, j) in marked else TEAL)
            else:
                text(c, cx, cy-3.3, val, 9.5, bold=True, align="center")


def support(rows):
    n = len(rows[0])
    return tuple(tuple(int(j+1 in col) for j in range(n)) for col in zip(*rows))


def extensions(mask):
    return [p for p in permutations(range(len(mask))) if all(not mask[i][j] for i, j in enumerate(p))]


def axes(c, left, right, bottom, top, x_range, y_range, xticks, yticks):
    x0, x1 = x_range
    y0, y1 = y_range
    def xy(x, y):
        return (left+(right-left)*(x-x0)/(x1-x0), bottom+(top-bottom)*(y-y0)/(y1-y0))
    for y, label in yticks:
        coord = xy(x0, y)[1]
        path(c, [(left, coord), (right, coord)], RULE, .4)
        text(c, left-4, coord-2.2, label, 7.2, MUTED, align="right")
    for x, label in xticks:
        coord = xy(x, y0)[0]
        path(c, [(coord, bottom), (coord, bottom-2)], LINE, .55)
        text(c, coord, bottom-11, label, 7.2, MUTED, align="center")
    path(c, [(left, top), (left, bottom), (right, bottom)], LINE, .7)
    return xy
