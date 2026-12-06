"""Write the logo of the Atlas of Spheres in three sizes (SVG), from one geometry.

A staircase rising to the right, from old to new: leather tomes at the bottom, cloth books in the middle, a stack of
tablets on top; a wireframe sphere on the slope, and in the full version Sisyphus pushing it up. `logo.svg` is the
full one, `logo-mark.svg` drops the figure and has fewer, plainer rows (for 48-128 px), `favicon.svg` keeps three
steps and the sphere (for 16-32 px).

    uv run python scripts/logo.py            # writes web/assets/
    uv run python scripts/logo.py --check    # fails if the files differ from what this script writes
"""

from __future__ import annotations

import argparse
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "web" / "assets"

INK = "#16191d"
BRAND = "#007d7e"
GROUND = "#d8f5f5"
# cloth books: the atlas families' colours of the site (style.css --lc-*), and the brand
BOOKS = ["#a4652c", "#7a5c9c", "#4f6aa6", "#8d7350", "#b0443a", "#007d7e"]
PAGES = "#f3ead7"
# tomes: leather, gilt, old paper
LEATHER = ["#5b3a24", "#6e2f2a", "#3e4a32", "#4a3326", "#64432b"]
GILT = "#c9a24a"
OLD_PAPER = "#e6d6ab"
PAPER_LINE = "#c4ae7c"
# tablets: a light shell, a dark screen, a few coloured panels on it
SHELL = "#d6d0c2"
SCREEN = "#22303a"
PANELS = ["#2cc5c5", "#e08a3c", "#9c7fd0", "#e4c35a"]
# on a dark page the figure turns light (the site's dark --ink)
DARK = "<style>@media (prefers-color-scheme: dark) { g.fig { stroke: #e8ecef } circle.fig { fill: #e8ecef } }</style>"

Row = tuple[str, float]  # (kind, height): "tome", "book" or "tablet"


def f(x: float) -> str:
    return f"{x:.1f}".rstrip("0").rstrip(".")


def rect(x: float, y: float, w: float, h: float, **attrs: str | float) -> str:
    extra = "".join(
        f' {k.replace("_", "-")}="{f(v) if isinstance(v, float) else v}"'
        for k, v in attrs.items()
    )
    return (
        f'<rect x="{f(x)}" y="{f(y)}" width="{f(w)}" height="{f(h)}"{extra}/>'
    )


def tome(
    x: float, y: float, w: float, h: float, j: int, detail: bool
) -> list[str]:
    """An old leather volume lying flat: the spine with raised bands and gilt, or (every other one) the fore-edge."""
    sw = 1.8 if detail else 2.2
    colour = LEATHER[j % len(LEATHER)]
    x, y, w, h = x + sw / 2, y + sw / 2, w - sw, h - sw
    if not detail:
        return [
            rect(
                x,
                y,
                w,
                h,
                rx=h * 0.16,
                fill=colour,
                stroke=INK,
                stroke_width=sw,
            ),
            rect(x + w * 0.35, y + h * 0.3, w * 0.3, h * 0.4, fill=GILT),
        ]
    out: list[str] = []
    if j % 2:
        # the fore-edge: the boards above and below, the old pages between them
        out.append(
            rect(
                x,
                y,
                w,
                h,
                rx=h * 0.16,
                fill=colour,
                stroke=INK,
                stroke_width=sw,
            )
        )
        out.append(rect(x + 2.5, y + h * 0.2, w - 5, h * 0.6, fill=OLD_PAPER))
        for k in range(1, 4):
            yy = y + h * 0.2 + h * 0.6 * k / 4
            out.append(
                f'<line x1="{f(x + 3)}" y1="{f(yy)}" x2="{f(x + w - 3)}" y2="{f(yy)}" stroke="{PAPER_LINE}" stroke-width=".8"/>'
            )
        return out
    out.append(
        rect(x, y, w, h, rx=h * 0.2, fill=colour, stroke=INK, stroke_width=sw)
    )
    # raised bands across the spine, gilt rules along it, a gilt title piece in the middle
    bands = [x + w * q for q in (0.1, 0.24, 0.76, 0.9)]
    for bx in bands:
        out.append(
            rect(bx - 1.6, y + 0.8, 3.2, h - 1.6, fill="#000", opacity=".28")
        )
        out.append(
            f'<line x1="{f(bx - 0.6)}" y1="{f(y + 1.5)}" x2="{f(bx - 0.6)}" y2="{f(y + h - 1.5)}" stroke="{GILT}" stroke-width="1"/>'
        )
    for yy in (y + 3, y + h - 3):
        out.append(
            f'<line x1="{f(bands[1] + 3)}" y1="{f(yy)}" x2="{f(bands[2] - 3)}" y2="{f(yy)}" stroke="{GILT}" stroke-width="1"/>'
        )
    out.append(
        rect(x + w * 0.38, y + h * 0.32, w * 0.24, h * 0.36, rx=1.0, fill=GILT)
    )
    return out


def book(
    x: float, y: float, w: float, h: float, j: int, detail: bool
) -> list[str]:
    """A cloth-bound book lying flat, spine out: two bands near the ends, a paper label on some."""
    sw = 1.6 if detail else 2.2
    colour = BOOKS[j % len(BOOKS)]
    x, y, w, h = x + sw / 2, y + sw / 2, w - sw, h - sw
    out = [
        rect(x, y, w, h, rx=h * 0.12, fill=colour, stroke=INK, stroke_width=sw)
    ]
    if detail and w > 22:
        for bx in (x + 5, x + w - 5):
            out.append(
                f'<line x1="{f(bx)}" y1="{f(y + 2.5)}" x2="{f(bx)}" y2="{f(y + h - 2.5)}" stroke="{PAGES}" stroke-width="1.6" opacity=".75"/>'
            )
        if j % 3 == 0:
            out.append(
                rect(
                    x + 10,
                    y + h * 0.36,
                    w - 20,
                    h * 0.28,
                    fill=PAGES,
                    opacity=".85",
                )
            )
    return out


def tablet(
    x: float, y: float, w: float, h: float, j: int, detail: bool
) -> list[str]:
    """A thin tablet: a light shell, a dark screen along it, coloured panels and a button."""
    sw = 1.5 if detail else 2.0
    x, y, w, h = x + sw / 2, y + sw / 2, w - sw, h - sw
    out = [
        rect(
            x,
            y,
            w,
            h,
            rx=min(3.0, h * 0.35),
            fill=SHELL,
            stroke=INK,
            stroke_width=sw,
        )
    ]
    sx, sy, sh = x + 3, y + h * 0.22, h * 0.56
    swd = w - (11 if detail else 6)
    out.append(rect(sx, sy, swd, sh, rx=0.8, fill=SCREEN))
    if detail and swd > 10:
        cur = sx + 1.5
        widths = [0.22, 0.12, 0.3, 0.16]
        for k, q in enumerate(widths):
            pw = max(2.0, (swd - 3) * q)
            if cur + pw > sx + swd - 1.5:
                break
            out.append(
                rect(
                    cur,
                    sy + sh * 0.25,
                    pw - 1.2,
                    sh * 0.5,
                    rx=0.6,
                    fill=PANELS[(j + k) % len(PANELS)],
                )
            )
            cur += pw
        out.append(
            f'<circle cx="{f(x + w - 4)}" cy="{f(y + h / 2)}" r="{f(min(1.6, h * 0.18))}" fill="{PANELS[1]}"/>'
        )
    return out


DRAW = {"tome": tome, "book": book, "tablet": tablet}
# the length of the pieces a row is split into, by kind (full detail)
PIECE = {"tome": 66.0, "book": 52.0, "tablet": 1e9}


def staircase(
    x0: float,
    y0: float,
    xr: float,
    rows: list[Row],
    top_width: float,
    *,
    detail: bool,
) -> tuple[list[str], list[tuple[float, float]]]:
    """Rows lying flat from the ground line y0 up, bottom row first; each row starts where the slope from (x0, y0)
    crosses its top, so the row corners sit on the slope, and the top row is `top_width` wide. The right edge is xr.
    Returns the drawing and the corners (left, top) of the rows."""
    total = sum(h for _, h in rows)
    run = (xr - top_width - x0) / total
    out: list[str] = []
    corners: list[tuple[float, float]] = []
    top = y0
    count = {"tome": 0, "book": 0, "tablet": 0}
    for i, (kind, h) in enumerate(rows):
        top -= h
        left = x0 + run * (y0 - top)
        corners.append((left, top))
        width = xr - left
        n = max(1, round(width / (PIECE[kind] if detail else 1e9)))
        cuts = (
            [left]
            + [
                left + width * (j + 0.16 * math.sin(3.1 * i + 1.7 * j)) / n
                for j in range(1, n)
            ]
            + [xr]
        )
        for a, b in zip(cuts, cuts[1:], strict=False):
            out += DRAW[kind](a, top, b - a, h, count[kind], detail)
            count[kind] += 5 if kind == "book" and detail else 1
    return out, corners


def globe(
    cx: float, cy: float, r: float, *, tilt: float, lines: int, sw: float
) -> list[str]:
    """A wireframe sphere: outline, meridians and parallels, axis tilted by `tilt` degrees."""
    g = [
        f'<g transform="rotate({f(tilt)} {f(cx)} {f(cy)})" fill="none" stroke="{BRAND}" stroke-width="{f(sw * 0.62)}">'
    ]
    if lines >= 2:
        for phi in (30, 60):
            g.append(
                f'<ellipse cx="{f(cx)}" cy="{f(cy)}" rx="{f(r * math.sin(math.radians(phi)))}" ry="{f(r)}"/>'
            )
        g.append(
            f'<line x1="{f(cx)}" y1="{f(cy - r)}" x2="{f(cx)}" y2="{f(cy + r)}"/>'
        )
        for lat in (-40, 40):
            y = cy + r * math.sin(math.radians(lat))
            w = r * math.cos(math.radians(lat))
            g.append(
                f'<ellipse cx="{f(cx)}" cy="{f(y)}" rx="{f(w)}" ry="{f(w * 0.3)}"/>'
            )
    else:
        g.append(
            f'<ellipse cx="{f(cx)}" cy="{f(cy)}" rx="{f(r * 0.45)}" ry="{f(r)}"/>'
        )
    g.append(
        f'<ellipse cx="{f(cx)}" cy="{f(cy)}" rx="{f(r)}" ry="{f(r * 0.3)}"/>'
    )
    g.append("</g>")
    return [
        f'<circle cx="{f(cx)}" cy="{f(cy)}" r="{f(r)}" fill="{GROUND}"/>',
        *g,
        f'<circle cx="{f(cx)}" cy="{f(cy)}" r="{f(r)}" fill="none" stroke="{BRAND}" stroke-width="{f(sw)}"/>',
    ]


def on_slope(
    x0: float, y0: float, x1: float, y1: float, t: float, lift: float
) -> tuple[float, float]:
    """The point at distance t up the slope, lifted by `lift` along its upward normal."""
    L = math.hypot(x1 - x0, y1 - y0)
    ux, uy = (x1 - x0) / L, (y1 - y0) / L
    nx, ny = uy, -ux  # left of the direction of travel: up and back
    return x0 + t * ux + lift * nx, y0 + t * uy + lift * ny


def sisyphus(pts: dict[str, tuple[float, float]]) -> list[str]:
    def seg(a: str, b: str, w: float) -> str:
        (ax, ay), (bx, by) = pts[a], pts[b]
        return f'<line x1="{f(ax)}" y1="{f(ay)}" x2="{f(bx)}" y2="{f(by)}" stroke-width="{f(w)}"/>'

    hx, hy = pts["head"]
    return [
        f'<g class="fig" stroke="{INK}" stroke-linecap="round" stroke-linejoin="round" fill="none">',
        seg("hip", "knee_b", 8),
        seg("knee_b", "foot_b", 7),
        seg("hip", "knee_f", 8),
        seg("knee_f", "foot_f", 7),
        seg("hip", "shoulder", 11),
        seg("shoulder", "elbow", 6.5),
        seg("elbow", "hand", 6),
        "</g>",
        f'<circle class="fig" cx="{f(hx)}" cy="{f(hy)}" r="8" fill="{INK}"/>',
    ]


def svg(size: int | str, body: list[str], title: str) -> str:
    box = size if isinstance(size, str) else f"0 0 {size} {size}"
    inner = "".join(body)
    style = DARK if 'class="fig"' in inner else ""
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="{box}" role="img" aria-label="{title}">'
        f"<title>{title}</title>{style}{inner}</svg>\n"
    )


def full() -> str:
    x0, y0, xr = 10.0, 240.0, 246.0
    rows: list[Row] = [
        ("tome", 27),
        ("tome", 24),
        ("book", 19),
        ("book", 19),
        ("book", 18),
        ("book", 17),
        ("tablet", 10),
        ("tablet", 9),
        ("tablet", 9),
    ]
    drawing, corners = staircase(x0, y0, xr, rows, 16, detail=True)
    # the sphere rests on the corner of the fifth row, tangent to the slope there
    (cx4, cy4), r = corners[4], 24.0
    L = math.hypot(cx4 - x0, cy4 - y0)
    ux, uy = (cx4 - x0) / L, (cy4 - y0) / L
    cx, cy = cx4 + r * uy, cy4 - r * ux
    # Sisyphus: back foot on the second row's tread, front foot on the third's, hands on the sphere
    (l1, t1), (l2, t2) = corners[1], corners[2]
    p = {
        "foot_b": (l1 + 8, t1),
        "knee_b": (l1 + 15, t1 - 14),
        "foot_f": (l2 + 13, t2),
        "knee_f": (l2 + 10, t2 - 15),
        "hip": (l2 - 5, t2 - 10),
        "shoulder": (l2 + 9, t2 - 37),
        "elbow": (l2 + 15, t2 - 39),
        "hand": (cx - r * 0.86, cy + r * 0.5),
        "head": (l2 + 6, t2 - 49),
    }
    body = [*drawing, *globe(cx, cy, r, tilt=-24, lines=2, sw=4), *sisyphus(p)]
    return svg(
        "44 82 206 162", body, "Atlas of Spheres"
    )  # cropped to the drawing


def mark() -> str:
    rows: list[Row] = [("tome", 26), ("book", 22), ("book", 20), ("tablet", 12)]
    drawing, corners = staircase(8.0, 120.0, 122.0, rows, 22, detail=False)
    (cx3, cy3), r = corners[2], 20.0
    L = math.hypot(cx3 - 8.0, cy3 - 120.0)
    ux, uy = (cx3 - 8.0) / L, (cy3 - 120.0) / L
    body = [
        *drawing,
        *globe(cx3 + r * uy, cy3 - r * ux, r, tilt=-24, lines=2, sw=3.4),
    ]
    return svg(128, body, "Atlas of Spheres")


def favicon() -> str:
    # three steps: a tome, a book, a tablet; the sphere above them
    x0, y0, xr = 0.0, 32.0, 32.0
    steps = []
    top = y0
    for kind, h, fill in (
        ("tome", 7.0, LEATHER[0]),
        ("book", 6.0, BOOKS[2]),
        ("tablet", 4.0, SHELL),
    ):
        top -= h
        left = x0 + (xr - 7 - x0) / 17 * (y0 - top)
        steps.append(rect(left, top, xr - left, h, fill=fill))
        if kind == "tablet":
            steps.append(
                rect(left + 1, top + 1.2, xr - left - 2, 1.6, fill=SCREEN)
            )
    body = [*steps, *globe(13.0, 12.0, 10.5, tilt=-24, lines=1, sw=2.4)]
    return svg(32, body, "Atlas of Spheres")


FILES = {"logo.svg": full, "logo-mark.svg": mark, "favicon.svg": favicon}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    stale = []
    for name, make in FILES.items():
        text = make()
        path = OUT / name
        if args.check:
            if not path.exists() or path.read_text() != text:
                stale.append(name)
        else:
            path.write_text(text)
    if stale:
        print(
            f"logo.py: stale {', '.join(stale)}; run uv run python scripts/logo.py",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
