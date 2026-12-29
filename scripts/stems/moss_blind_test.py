"""Blind test of `moss.py` against Isaksen, Wang and Xu (arXiv 2001.04511v3; charts Zenodo 6987157).

    uv run python scripts/stems/moss_blind_test.py (the arguments of moss.py) --reference DIR [--chart-stem 90]

1. The brackets that they derive with Moss's theorem: the rows of their Table 10 whose proof is a Massey product (page 2) or a differential d_r (page
   r + 1), and the lemmas that use the theorem. Where they use it, its hypotheses should hold; "fails" would be a disagreement, "open" is a miss.
   Of the lemmas some argue the other way round: a is not a permanent cycle.
2. The crossing condition by itself, in every degree of Ext and on every page, against the charts. This has both answers.

Neither is an input of the engine. (A run with the table of classical d_2 has that table in common with the charts.)
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from moss import FAILS, HOLDS, NAMES, OPEN, Classes, Moss, loaded
from spectra_blind_test import ByPage
from spectra_tables import Data, arguments

# stem, weight of the bracket; a, b, c; page. Classes as in `Classes.read`.
TABLE_10: list[tuple[int, int, str, int]] = [
    (2, 1, "h0, h1, h0", 2),
    (3, 2, "h1, h0, h1", 2),
    (6, 4, "h1, h2, h1", 2),
    (8, 5, "h2, h1, h2", 2),
    (8, 5, "h1, h2, h0 * h2", 2),
    (9, 5, "h1, h0, h0^3 * h3", 2),
    (11, 6, "h0, h1, t * h1 * c0", 2),
    (15, 8, "h0^3, h0 * h3, h3", 3),
    (16, 9, "h1, h3 * h3, h0", 3),
    (16, 9, "h1, h0, h3 * h3", 3),
    (17, 10, "h0, h1, h1 * d0", 3),
    (18, 10, "h2, h3, h0 * h3", 3),
    (20, 12, "h2, h1, h1 * d0", 3),
    (21, 12, "h2, h0 * h2, d0", 3),
    (23, 12, "h3, h0^4, h0^4 * h4", 2),
    (32, 17, "h1, h0, h4 * h4", 3),
    (33, 18, "h1 * h4 * h4, h1, h0", 2),
    (39, 21, "h1 * h5, h2, h0 * h2", 2),
    (39, 21, "c0, h0, h4 * h4", 3),
    (45, 24, "h0, h4 * h4, d0", 3),
    (57, 30, "t, D h0^2 e0 * d0, h1", 6),
    (64, 33, "h1, h0, h5 * h5", 3),
    (64, 34, "h2, h1, t * M d0", 6),
    (68, 36, "h3, d0, M h1 * t", 6),
    (69, 36, "h2 * h2, h0, h5 * h5", 3),
    (70, 36, "h0^3 * h3, h0, h5 * h5", 3),
    (71, 37, "c0, h0, h5 * h5", 3),
    (72, 37, "P h1, h0, h5 * h5", 3),
    (77, 40, "h3 * h3, h0, h5 * h5", 3),
    (79, 41, "h1 * h4, h0, h5 * h5", 3),
    (79, 42, "h1 * x76,6, h0, h1", 2),
    (80, 41, "P^2 h1, h0, h5 * h5", 3),
    (82, 43, "c1, h0, h5 * h5", 3),
    (83, 44, "h1 h6 * d0, h1, h2", 3),
    (85, 44, "P d0, h0, h5 * h5", 3),
    (88, 45, "P^3 h1, h0, h5 * h5", 3),
    (91, 49, "h1 * h3 g, h0, h5 * h5", 3),
    (93, 50, "d1, d0, t * M h1", 6),
    (94, 49, "n, h0, h5 * h5", 3),
    (95, 49, "D h1 h3, h0, h5 * h5", 3),
    (95, 50, "d1, h0, h5 * h5", 3),
    (70, 37, "h1, t * d0 * d0, t * t g * t g", 4),
    (71, 39, "h2, c0, M d0", 7),
    (72, 38, "t * t M g, h0 * h2, h2", 3),
    (75, 42, "D h0^2 e0 * d0, h1, h1^3 * h4", 2),
    (82, 45, "C0 + D e1, h1^3, h1 * h4", 2),
    (83, 44, "t h1 Q3, h0, h3 * h3", 3),
    (84, 44, "h2 * h2 * h4, h0, h5 * h5", 3),
    (87, 46, "h4 * h4, t * t g, T", 4),
    (87, 47, "h1 * 71.6.1, h0, h3 * h3", 3),
    (95, 50, "h1, t * d0 * d0, t * t M g", 4),
]

# other uses of the theorem, and the examples in print where it must not be used; the last entry is what print says
OTHERS: list[tuple[str, int, int, str, int, str]] = [
    ("Moss, Example (i)", 32, 17, "h1, h0, h4 * h4", 3, HOLDS),
    ("Moss, Example (ii)", 32, 17, "h1, h0^4, h4 * h4", 2, FAILS),
    ("Example 2.23, Lemma 6.4", 16, 9, "d0, h0, h1", 4, HOLDS),
    ("Example 2.24", 18, 10, "h2, h3 * h3, h0^2", 2, FAILS),
    ("6.24", 77, 40, "d0, h0, h5 * h5", 3, FAILS),
    ("6.24", 77, 40, "d0, h0, h5 * h5", 4, HOLDS),
    ("5.42", 68, 38, "h2 g, h0^3, g2", 2, HOLDS),
    ("7.92", 87, 45, "h1, h0, D^2 h0^2 x", 3, HOLDS),
    ("7.83", 83, 45, "e0 A', h1, h2", 2, HOLDS),
    # a is no permanent cycle: that is what the lemma concludes
    ("5.38", 70, 36, "t * h1 * D x, h0^3 * h3, h0", 2, FAILS),
    ("5.78", 94, 49, "t * D h1 H1, h0, h2 * h2", 2, FAILS),
    ("5.64", 93, 49, "t^2 * t g G0, h0 * h2, h2", 2, FAILS),
]


def crossing_in_print(
    printed: ByPage, moss: Moss, deg: tuple[int, int, int], r: int
) -> str:
    """Condition (3) from the charts: does a differential of length >= f - f' + 1 leave (s + 1, f', w)? `open` where the charts do not say."""
    n, f, w = deg
    out = HOLDS
    for low in range(f - r + 1):
        src = n + 1, low, w
        if not moss.s.dim(src):
            continue
        if printed.dim[src] != moss.s.dim(src):
            out = OPEN
            continue
        if any(int(x[0][1:]) > f - low for x in printed.sets[0].get(src, ())):
            return FAILS
        if any(int(x[0][1:]) > f - low for x in printed.sets[1].get(src, ())):
            out = OPEN
    return out


def against_charts(
    moss: Moss, folder: Path, first: int, last: int
) -> dict[str, object]:
    printed = ByPage(folder, last)
    table: dict[str, Counter[str]] = defaultdict(Counter)
    wrong = []
    for n in range(first, last):
        for w in sorted({*moss.studied[n], *moss.studied[n + 1]}):
            for f in range(n + 3):
                deg = n, f, w
                if not moss.s.dim(deg):
                    continue
                for r in range(2, f + 1):
                    mine = moss.crossing(deg, r)
                    got = (
                        FAILS
                        if any(v == FAILS for v, _ in mine)
                        else OPEN
                        if mine
                        else HOLDS
                    )
                    theirs = crossing_in_print(printed, moss, deg, r)
                    table[f"in print {theirs}"][f"here {got}"] += 1
                    if {got, theirs} == {HOLDS, FAILS}:
                        wrong.append((deg, r, got, theirs))
    return {
        "crossing condition, degree by degree and page by page": {
            k: dict(v) for k, v in table.items()
        },
        "disagreements": wrong,
    }


def brackets(moss: Moss, classes: Classes, last: int) -> dict[str, object]:
    """Both lists, with the engine's facts alone and with theta_5, which the engine does not have and print has."""
    theta = classes.read("h5 * h5") if last >= 63 else None
    rows = [("Table 10", *r, HOLDS) for r in TABLE_10] + OTHERS
    count: dict[str, Counter[str]] = defaultdict(Counter)
    lines, wrong = [], []
    for where, n, w, text, r, said in rows:
        if n >= last:
            continue
        part = f"{'Table 10' if where == 'Table 10' else 'others'}, {said} in print"
        a, b, c = (classes.read(x) for x in text.split(", "))
        if not (a[1] and b[1] and c[1]):
            wrong.append(f"<{text}> has an entry that is zero in Ext")
            continue
        at = tuple(sum(x[0][k] for x in (a, b, c)) for k in (0, 2))
        if at != (n - 1, w):
            wrong.append(f"<{text}> lies in {at}, not in {(n - 1, w)}")
            continue
        ab, bc = classes.times(a, b), classes.times(b, c)
        moss.given = set()
        first = moss.check((a, b, c), ab, bc, r)
        moss.given = {theta} if theta else set()
        got = moss.check((a, b, c), ab, bc, r)
        moss.given = set()
        verdict = got.verdict + (
            "" if got.verdict == first.verdict else ", with theta_5"
        )
        count[part][verdict] += 1
        why = "; ".join(f"{v}: {t}" for v, t in got.reasons[:3])
        lines.append(f"{where} ({n}, {w}) <{text}> on E_{r}: {verdict} {why}")
    if wrong:
        raise ValueError("\n".join(wrong))
    return {"brackets": {k: dict(v) for k, v in count.items()}, "rows": lines}


def main() -> None:
    ap: argparse.ArgumentParser = arguments()
    ap.add_argument("--facts", type=Path, required=True)
    ap.add_argument("--reference", type=Path, required=True)
    ap.add_argument("--chart-stem", type=int, default=90)
    ap.add_argument(
        "--from-stem",
        type=int,
        default=0,
        help="for the charts, to split the work",
    )
    ap.add_argument("--no-charts", action="store_true")
    args = ap.parse_args()
    args.complexes = args.groups = args.classical = args.classical_d2 = None
    args.duality, args.product = None, 0
    data = Data(args)
    moss, words = loaded(data, args.facts)
    report = brackets(moss, Classes(data, words, NAMES), args.max_stem)
    if not args.no_charts:
        report |= against_charts(
            moss, args.reference, args.from_stem, args.chart_stem
        )
    print(json.dumps(report, indent=1))


if __name__ == "__main__":
    main()
