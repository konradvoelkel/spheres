"""Ranges for the orders of the 2-primary stable stems 91 to 173 from the data set of Lin, Wang and Xu (Zenodo 14272279).

    uv run python scripts/tables/ext_published_ranges.py FOLDER [--write]

FOLDER holds S0_AdamsE2_ss.csv of that data set. There a class of level 9000 is a permanent cycle that no known
differential hits; a level 10000 - r with an empty `diff` is a class whose d_r and later differentials are undetermined. The paper (arXiv
2412.10876v2, sections 2.1, 3.1 and 4) names no last stem: each row has a machine proof, the table goes to stem + filtration
261. That is all of the E_2-page up to stem 174 (the stems 175 and 176 have classes in filtration 88 and 87), and the range of a stem needs the stem after it: so 173 is the last.

The argument, with the locators, is in research/stem-bounds.md, section 6. In short:

Upper end: the classes of level 9000 and the undetermined ones of the stem, less the undetermined ones that must die: a
class recorded as hit without a source is hit by an undetermined class of the next stem.
Lower end, the larger of two. Counted (`Table.ends`): all these classes, less the largest number that can be lost, by a
differential from the next stem or by one into the stem below, at filtration s + r or above, where each source and each target
counts once. A class that the image of J or tmf sees is never hit (`Seen`). Direct: the image of J, Adams's elements mu, and the image of the kernel of the e-invariant in tmf (`direct`).
Lemma 5.65 of Isaksen, Wang and Xu (arXiv 2001.04511v3) settles the one that is open from stem 92: d_5(g_3) = h_6 d_0^2.
Their table for the cofibre of tau (Zenodo 6987227) settles d_5(D_11) from stem 109: it is not zero. `SETTLED` has these and
four more differentials, `PERMANENT` and `BY_WEIGHT` the classes that are permanent cycles for other reasons, `NOT_HIT` what we know
about targets.

Test, in every run: the known 2-primary order lies in the range in each stem from 1 to 90 for which the atlas has the
group, and neither lower end alone exceeds it; and the same with the differentials from d_3 to d_8 on hidden and permanent classes
called undetermined (`hidden`)."""

import argparse
import csv
import io
import json
import sys
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from itertools import product
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data/ext/stem-ranges-lwx-2.json"
FIRST, LAST = 91, 173
Place = tuple[int, int]  # stem, filtration
Node = str | tuple[str, Place, int]
# Classes of which the one differential d_r that is not zero is known, with its r: Lemma 5.65 for d_5(g_3); for d_5(D_11) the entry
# `classical_stable_pi_109_two_primary_lwx`; for d_8(M_1 h_2) and d_4(h_0 x_{108,6}) research/stems-push.md, sections 11 and 12, ours; for
# d_6(x_{113,10}), which contains x_{112,16}, and d_4(d_0 x_{107,12}), which contains x_{120,20}, section 18 there, ours.
SETTLED = {
    (92, 4): 5,
    (109, 5): 5,
    # M_1 h_2: a d_7 onto e_0 g A (98,14) or a d_8 onto h_0^3 h_3 x_{91,11} (98,15), which one is open; one class of stem 98 dies in
    # either case, and with 7 in place of 8 every range is the same
    (99, 7): 8,
    (108, 7): 4,
    (113, 10): 6,
    (121, 16): 4,
    # research/stems-push.md, section 22
    (114, 6): 5,
    (114, 12): 5,
    (115, 6): 4,
    (126, 6): 3,
    (126, 21): 4,
}
# Undetermined in the data set, but permanent cycles; (stem, filtration, number in the basis of the data set).
# research/stem-bounds.md, section 6.
PERMANENT = {
    # by comparison with C-motivic homotopy, an argument of ours: h_2 g_3, h_1 x_{94,8}, x_{103,7}
    (95, 5, "1"),
    (95, 9, "0"),
    (103, 7, "0"),
    # by lifts to the cofibres of 2 and of sigma, arguments of ours: p h_6, C_1
    (96, 5, "0"),
    (106, 6, "0"),
    # research/stems-push.md, section 14, ours: x_{101,7}
    (101, 7, "0"),
    # research/stems-push.md, section 13, ours: Delta_1 g_2, and so its product with h_3
    (96, 8, "0"),
    (103, 9, "0"),
    # theta_6 exists (Lin, Wang and Xu, arXiv 2412.10876v2, Theorem 1.1): h_6^2, and times h_1, h_3, h_1 h_3, c_0
    (126, 2, "0"),
    (127, 3, "0"),
    (133, 3, "0"),
    (134, 4, "0"),
    (134, 5, "0"),
    # eta_7 exists (Mahowald, after Behrens, Hill, Hopkins and Mahowald, arXiv 1708.06854v4, p. 46): h_1 h_7
    (128, 2, "0"),
}
# Permanent cycles by the weights over C, research/stems-push.md, section 18, ours: h_4 x_{105,15} + h_3^2 x_{106,14}, [H_1] x_{66,7},
# x_{128,12}, h_0 x_{128,10,2}, h_5 x_{97,10}; section 22: h_2 x_{124,7}. Apart from PERMANENT, because
# scripts/stems/weight_rule.py starts from that set and finds these six itself.
BY_WEIGHT = {
    (120, 16, "0,1"),
    (127, 8, "1"),
    (128, 11, "0"),
    (128, 11, "1"),
    (128, 12, "1"),
    (128, 12, "2"),
}
# Permanent cycles because they are products of a class of PERMANENT or BY_WEIGHT with permanent cycles of the data set, but which the data
# set leaves undetermined: h_1 h_7 times P h_1, d_0, P c_0, P^2 h_1, g, P d_0, P^2 c_0, Delta h_1 h_3, P^3 c_0, d_0 g, t, x, Delta h_1 d_0, f_1,
# P h_1 h_5, P^4 c_0, g_2, d_0 h_5; h_6^2 times P h_1, g, h_0^2 i, n, g_2; h_3 x_{128,12}. `closure` finds them and compares.
PRODUCTS = {
    (135, 7, "0"),
    (135, 13, "4"),
    (137, 7, "2"),
    (142, 6, "1"),
    (144, 9, "0"),
    (145, 11, "3"),
    (146, 6, "0"),
    (148, 6, "2"),
    (149, 11, "5"),
    (150, 10, "2"),
    (152, 13, "1"),
    (157, 7, "1"),
    (160, 8, "3"),
    (160, 17, "1"),
    (162, 10, "3"),
    (164, 8, "1"),
    (165, 7, "2"),
    (167, 11, "1"),
    (168, 6, "0"),
    (168, 8, "1"),
    (168, 21, "1"),
    (170, 6, "1"),
    (172, 6, "1"),
    (173, 7, "1"),
}
# Classes that no undetermined differential of the next stem hits: (stem, filtration), one dimension in each.
# research/stems-push.md, section 18, ours; (120, 24) is g^6, by kappabar^6 != 0 (Behrens, Hill, Hopkins and Mahowald, Proposition 12.1).
# The ranges use them for the count in their own stem and in the stem above, whose classes lose a target.
NOT_HIT = {
    (116, 20),
    (116, 21),
    (120, 21),
    (120, 24),
    (126, 17),
    (126, 18),
    (127, 16),
    (127, 19),
    (127, 21),
    (128, 17),
    (128, 18),
    (128, 20),
}
# Undetermined in the data set, but permanent cycles because a differential of SETTLED hits them: x_{112,16}, h_5 x_{94,8}.
HIT = {(112, 16, "0"), (125, 9, "3")}
# Orders that a source gives, as exponents of 2: in stem 120 kappabar^6 is not zero in the cokernel of J (Behrens, Hill, Hopkins, Mahowald,
# arXiv 1708.06854v4, Table 1 and Proposition 12.1) and the image of J is Z/2; in stem 126 there are theta_6 and a nonzero
# element of Kervaire invariant 0 (`classical_stable_pi_126_two_primary_coker_j_kervaire_zero`).
STATED = {120: 2, 126: 2}
# The B-power torsion of pi_n(tmf), 0 <= n < 192, as exponents of 2, without the degrees 3 mod 24, which are not in the image of
# the sphere: Bruner and Rognes, Table 9.4; all of it is in the image by Behrens, Mahowald and Quigley, Theorem 1.2.
TMF_TORSION = {
    **dict.fromkeys(
        (
            6, 8, 9, 14, 15, 17, 21, 22, 28, 32, 33, 34, 35, 39, 41, 42, 45, 46, 52, 53, 57, 59, 66, 68, 70, 80, 85, 90, 100, 102,
            104, 111, 113, 117, 118, 124, 125, 128, 129, 131, 135, 136, 137, 138, 142, 148, 149, 153, 155, 156, 161, 162, 164,
        ),
        1,
    ),
    **dict.fromkeys((40, 54, 60, 65, 105, 110, 116, 130), 2),
    **dict.fromkeys((20, 150), 3),
}  # fmt: skip


def two(n: int) -> int:
    """The exponent of 2 in n."""
    return (n & -n).bit_length() - 1


def adams_summand(stem: int) -> int:
    """The exponent of the 2-primary order of the image of J and of mu, eta mu, a direct summand of the stem (stem >= 7)."""
    return {0: 1, 1: 2, 2: 1, 3: 3, 7: two(stem + 1) + 1}.get(stem % 8, 0)


def direct(stem: int) -> int:
    """At least 2^direct elements, 7 <= stem < 192: the summand of Adams, which the unit map to tmf takes to the B-periodic part
    or to 0, and beside it the kernel of the e-invariant, which maps onto the B-power torsion."""
    if not 7 <= stem < 192:
        raise ValueError(stem)
    return adams_summand(stem) + TMF_TORSION.get(stem, 0)


def image_of_j(stem: int) -> list[int]:
    """The Adams filtrations in which the image of J has a class on E_infinity, from stem 8 on (Bruner and Rognes, arXiv 2105.02601v3,
    Remarks 1.3 and 1.4, the second after Davis and Mahowald)."""
    k, m = divmod(stem, 8)
    if m == 7:
        k += 1
        return list(range(4 * k - 3 - two(k), 4 * k + 1))
    return {
        0: [4 * k - 1],
        1: [4 * k],
        3: [4 * k + 1, 4 * k + 2, 4 * k + 3],
    }.get(m, [])


@dataclass
class Seen:
    """What cannot be hit: by bidegree, the number of independent classes of level 9000 that are not zero on E_infinity of tmf."""

    tmf: dict[tuple[int, int], int] = field(default_factory=dict)
    j: bool = True

    def free(self, stem: int, s: int, classes: int) -> int:
        """How many of the classes at (stem, s) differentials can hit at most."""
        out = classes - self.tmf.get((stem, s), 0)
        if self.j and stem >= 8 and s in image_of_j(stem):
            if not classes:
                raise ValueError(f"no class for the image of J at {(stem, s)}")
            out = min(out, classes - 1)
        return out


def seen_by_tmf(
    folder: Path, rows: list[dict[str, str]]
) -> dict[tuple[int, int], int]:
    """The rank of the unit map on the classes of level 9000, modulo what is hit in tmf. A class that is hit goes to one that is
    hit, so the combinations that a differential can hit lie in the kernel."""
    from tmf_map import ZERO, Echelon, Polynomial, Tmf, polynomial
    from tmf_map import read as read_table

    tmf = Tmf(folder, LAST)
    images = {}
    for r in read_table(folder / "map_S0_to_tmf.csv"):
        value = ZERO
        for m in polynomial(r["map"]):
            value ^= tmf.ring.reduce(m)
        images[int(r["id"])] = value
    vectors: dict[tuple[int, int, int], int] = {}
    for r in read_table(folder / "S0_AdamsE2_basis.csv"):
        k = int(r["stem"]), int(r["s"])
        if not tmf.basis.get(k) or not 0 < k[0] <= LAST:
            continue
        word = [int(x) for x in r["mon"].split(",")]
        image: Polynomial = frozenset({()})
        for g, e in zip(word[::2], word[1::2], strict=True):
            for _ in range(e):
                image = tmf.ring.times(image, images[g])
        vectors[*k, int(r["index"])] = tmf.vector(image)
    hit: dict[tuple[int, int], Echelon] = {}
    out: dict[tuple[int, int], int] = defaultdict(int)
    for r in rows:
        k = int(r["stem"]), int(r["s"])
        if r["level"] != "9000" or not tmf.basis.get(k):
            continue
        if k not in hit:
            hit[k] = Echelon()
            for v, page, _, _ in tmf.rows[k]:
                if page is not None:
                    hit[k].add(v)
        v = 0
        for i in r["base"].split(","):
            v ^= vectors.get((*k, int(i)), 0)
        out[k] += hit[k].add(v)
    return dict(out)


def reduced(rows: dict[int, int], v: int) -> int:
    """v modulo the span of `rows`, which are keyed by their highest bit."""
    while v and v.bit_length() in rows:
        v ^= rows[v.bit_length()]
    return v


def extend(rows: dict[int, int], v: int) -> bool:
    if left := reduced(rows, v):
        rows[left.bit_length()] = left
    return bool(left)


def opened_first(rows: list[tuple[int, int | None, int]], x: int) -> str:
    """The undetermined row with the first open page among those that x needs: x takes its place."""

    def page(row: tuple[int, int | None, int]) -> int:
        _, diff, level = row
        return 10000 - level if diff is None and 9000 != level > 5000 else 10**4

    span: dict[int, int] = {}
    for row in sorted(rows, key=page, reverse=True):
        extend(span, row[0])
        if not reduced(span, x):
            if page(row) == 10**4:
                raise ValueError("a permanent cycle already")
            return ",".join(
                str(i) for i in range(row[0].bit_length()) if row[0] >> i & 1
            )
    raise ValueError("not in the span of the rows")


def closure(folder: Path) -> set[tuple[int, int, str]]:
    """The undetermined classes that are permanent because products of permanent cycles are: from the classes of PERMANENT and BY_WEIGHT,
    multiplied by all permanent cycles of the data set until nothing new comes. A new cycle is a sum of rows of the data set, and it
    replaces the undetermined row that has the first open page."""
    sys.path.insert(0, str(ROOT / "scripts/stems"))
    import weight_rule

    weight_rule.STEMS = LAST + 1
    sphere = weight_rule.Sphere(folder)

    def times(k: Place, v: int, m: Place, u: int) -> int:
        out = 0
        for (i, a), (j, b) in product(
            sphere.basis[k].items(), sphere.basis[m].items()
        ):
            if v >> i & 1 and u >> j & 1:
                word = Counter(dict(a)) + Counter(dict(b))
                out ^= sphere.reduce(tuple(sorted(word.items())))
        return out

    cycles: dict[Place, list[int]] = defaultdict(list)
    span: dict[Place, dict[int, int]] = defaultdict(dict)

    def add(k: Place, v: int) -> bool:
        new = extend(span[k], v)
        if new:
            cycles[k].append(v)
        return new

    for k, rows in list(sphere.rows.items()):
        for base, _, level in rows:
            if k[0] <= LAST and (level == 9000 or level < 5000):
                add(k, base)
    queue = [
        ((stem, s), weight_rule.vector(base))
        for stem, s, base in sorted(PERMANENT | BY_WEIGHT)
    ]
    for k, v in queue:
        add(k, v)
    out = set()
    for k, v in queue:
        # by h_0 and by everything of positive stem
        factors = [
            (m, u)
            for m, some in cycles.items()
            for u in some
            if m == (0, 1) or 0 < m[0] <= LAST - k[0]
        ]
        for m, u in factors:
            target = k[0] + m[0], k[1] + m[1]
            x = times(k, v, m, u)
            if x and add(target, x):
                queue.append((target, x))
                out.add((*target, opened_first(sphere.rows[target], x)))
    return out


def read(path: Path) -> list[dict[str, str]]:
    raw = path.read_bytes()
    text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8")
    return list(csv.DictReader(io.StringIO(text)))


def in_reach(source: Place, first: int, target: Place) -> bool:
    """A class that lives to page `first` can hit something `first` filtrations higher or above."""
    return target[1] >= source[1] + first


class Flow:
    """The largest flow from `S` to `T` in a small graph whose arcs may be added in steps: what leaves `S` and what enters `T`
    never falls again when more is sent."""

    def __init__(self) -> None:
        self.room: dict[Node, dict[Node, int]] = defaultdict(dict)

    def arc(self, a: Node, b: Node, capacity: int = 1) -> None:
        self.room[a][b] = self.room[a].get(b, 0) + capacity
        self.room[b].setdefault(a, 0)

    def arcs(self, arcs: Iterable[tuple[Node, Node, int]]) -> None:
        for a, b, capacity in arcs:
            self.arc(a, b, capacity)

    def send(self) -> int:
        """Sends what still fits and says how much that was."""
        sent = 0
        while True:
            before: dict[Node, Node] = {}
            queue: list[Node] = ["S"]
            for x in queue:
                for z, room in self.room[x].items():
                    if room and z != "S" and z not in before:
                        before[z] = x
                        queue.append(z)
            if "T" not in before:
                return sent
            y: Node = "T"
            while y != "S":
                x = before[y]
                self.room[x][y] -= 1
                self.room[y][x] += 1
                y = x
            sent += 1


@dataclass
class Table:
    """What a table of differentials leaves, by place: the number of permanent cycles that are not known to be hit; the pages from
    which on the undetermined classes are open; the number of classes recorded as hit without a source."""

    permanent: Counter[Place] = field(default_factory=Counter)
    undecided: dict[Place, list[int]] = field(default_factory=dict)
    lost: Counter[Place] = field(default_factory=Counter)

    def settle(self, source: Place, page: int) -> None:
        """Takes out the one undetermined class of `source`, whose d_page is known not to be zero, and one class of the target."""
        (first,) = self.undecided.pop(source)
        target = source[0] - 1, source[1] + page
        if page < first or not self.permanent[target]:
            raise ValueError(f"no d_{page} from {source}")
        self.permanent[target] -= 1

    def ends(
        self,
        stem: int,
        room: Callable[[Place, int], int],
        reach: Callable[[Place, int, Place], bool] = in_reach,
    ) -> tuple[int, int]:
        """The least and the largest number of classes of the stem that survive.

        A class is lost if it supports a differential or is hit, never both. A source hits one dimension, and of the n classes
        of a place at most room(place, n) are hit. So the largest loss is a flow, from the classes of the stem to the targets in the
        stem below and to the sources in the stem above. It counts dimensions: of two classes with the same value the sum
        goes on, and to die it needs a target of its own. A class recorded as hit without a source uses up a source: these
        come first, and what they use stays used."""
        flow = Flow()
        size = {
            k: n
            for k in {*self.permanent, *self.undecided}
            if (n := self.permanent[k] + len(self.undecided.get(k, ())))
        }
        here = {k: n for k, n in size.items() if k[0] == stem}
        below = {k: n for k, n in size.items() if k[0] == stem - 1}
        lost = {k: n for k, n in self.lost.items() if k[0] == stem}
        lost_below = {k: n for k, n in self.lost.items() if k[0] == stem - 1}

        for k, i, first in self._open(stem + 1):
            above: Node = ("source", k, i)
            flow.arc(above, "T")
            for t in (t for t in here if reach(k, first, t)):
                flow.arc(("hit", t, 0), above)
            for t in (t for t in lost if in_reach(k, first, t)):
                flow.arc(("lost", t, 0), above)
        for k, i, first in self._open(stem):
            source: Node = ("source", k, i)
            flow.arc(("class", k, 0), source)
            for t in (t for t in below if reach(k, first, t)):
                flow.arc(source, ("target", t, 0))
            for t in (t for t in lost_below if in_reach(k, first, t)):
                flow.arc(source, ("lost", t, 0))

        flow.arcs(("S", ("lost", t, 0), n) for t, n in lost.items())
        above_used = flow.send()
        flow.arcs(("S", ("class", k, 0), n) for k, n in here.items())
        flow.arcs((("lost", t, 0), "T", n) for t, n in lost_below.items())
        gone = flow.send()
        if above_used < sum(lost.values()) or gone < sum(lost_below.values()):
            raise ValueError(f"stem {stem}: no open class for one that is hit")
        flow.arcs(
            (("class", k, 0), ("hit", k, 0), room(k, n))
            for k, n in here.items()
        )
        flow.arcs((("target", t, 0), "T", room(t, n)) for t, n in below.items())
        total = sum(here.values())
        return total - gone - flow.send(), total - gone

    def _open(self, stem: int) -> list[tuple[Place, int, int]]:
        """The undetermined classes of a stem: place, number there, first open page."""
        return [
            (k, i, first)
            for k, pages in self.undecided.items()
            if k[0] == stem
            for i, first in enumerate(pages)
        ]


def hidden(
    rows: list[dict[str, str]], page: int, share: float, seed: int
) -> list[dict[str, str]]:
    """The table without its differentials from d_page on, and with a random share of the permanent classes called undetermined.
    The second part tests the lower end: if only true sources are open, all of them must die, and no count of losses is too low."""
    random = Random(seed)
    out = []
    for r in rows:
        level = int(r["level"])
        if page <= level < 5000:
            r = r | {"level": "9000", "diff": "[NULL]"}
            # it is hit, so it is no source
        elif 9000 < level <= 10000 - page or (
            level == 9000 and int(r["stem"]) and random.random() < share
        ):
            r = r | {"level": str(10000 - page), "diff": "[NULL]"}
        out.append(r)
    return out


def ranges(
    rows: list[dict[str, str]],
    lemma: bool = True,
    seen: Seen | None = None,
    last: int = LAST,
) -> dict[int, tuple[int, int]]:
    """The two ends by counting classes; `lemma` turns on SETTLED, PERMANENT, BY_WEIGHT, PRODUCTS and NOT_HIT, `seen` what the image of J and tmf see."""
    table = Table()
    for r in rows:
        stem, s, level = int(r["stem"]), int(r["s"]), int(r["level"])
        k = stem, s
        known = (
            lemma
            and (stem, s, r["base"]) in PERMANENT | BY_WEIGHT | PRODUCTS | HIT
        )
        if level == 9000 or (
            known and r["diff"] == "[NULL]" and 5000 < level < 9999
        ):
            table.permanent[k] += 1
        elif 5000 < level < 9999 and r["diff"] == "[NULL]":
            table.undecided.setdefault(k, []).append(10000 - level)
        elif level < 5000 and r["diff"] == "[NULL]":
            table.lost[k] += 1
    if lemma:
        for source, page in SETTLED.items():
            if source in table.undecided:
                table.settle(source, page)

    def room(k: Place, classes: int) -> int:
        free = seen.free(*k, classes) if seen else classes
        return min(free, classes - 1) if lemma and k in NOT_HIT else free

    return {n: table.ends(n, room) for n in range(1, last + 1)}


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("folder", type=Path)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    table = read(args.folder / "S0_AdamsE2_ss.csv")
    if (found := closure(args.folder)) != PRODUCTS:
        raise SystemExit(f"PRODUCTS: {sorted(found ^ PRODUCTS)}")
    counted = ranges(table, seen=Seen(seen_by_tmf(args.folder, table)))
    known = json.loads(
        (ROOT / "tests/fixtures/two_primary_orders_1_90.json").read_text()
    )
    for stem, order in known.items():
        low, high = counted[int(stem)]
        assert low <= order <= high, (stem, low, order, high)
        assert int(stem) < 7 or direct(int(stem)) <= order, stem
    print(
        f"the known order lies in the range in all {len(known)} stems to compare"
    )
    low_rows = [r for r in table if int(r["stem"]) <= 91]
    narrow = cases = 0
    for page, share, seed in product((3, 4, 5, 6, 8), (0.3, 0.6, 1), (0, 1)):
        blind = ranges(hidden(low_rows, page, share, seed), last=90)
        for stem, order in known.items():
            low, high = blind[int(stem)]
            assert low <= order <= high, (page, share, seed, stem)
            cases += 1
            narrow += low == order
    print(f"blind: {cases} cases, all right, the lower end sharp in {narrow}")
    rows = [
        [k, max(counted[k][0], direct(k), STATED.get(k, 0)), counted[k][1]]
        for k in range(FIRST, LAST + 1)
    ]
    print(*rows)
    if args.write:
        doc = {
            "columns": ["stem", "at_least", "at_most"],
            "sources": [
                "zenodo:14272279",
                "arxiv:2001.04511v3, Lemma 5.65",
                "zenodo:6987227, d_5(DD11)",
                "research/stem-bounds.md, section 6, and research/stems-push.md, sections 11 to 14, 18 and 22 (38 permanent cycles, nine differentials and twelve classes that are not hit; unrefereed)",
                "Bruner-Rognes, Table 9.4 and Theorem 11.89",
                "arxiv:2011.08956v4, Theorem 1.2",
                "arxiv:2105.02601v3, Remarks 1.3 and 1.4",
                "arxiv:1708.06854v4, Table 1, Proposition 12.1 and p. 46",
                "arxiv:2412.10876v2, Theorem 1.1",
            ],
            "j_and_tmf": [[k, direct(k)] for k in range(FIRST, 177)],
            "rows": rows,
        }
        OUT.write_text(json.dumps(doc, separators=(",", ":")) + "\n")


if __name__ == "__main__":
    main()
