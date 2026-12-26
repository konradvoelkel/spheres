"""Ranges for the orders of the 2-primary stable stems 91 to 173 from the data set of Lin, Wang and Xu (Zenodo 14272279).

    uv run python scripts/tables/ext_published_ranges.py FOLDER [--write]

FOLDER holds S0_AdamsE2_ss.csv of that data set. There a class of level 9000 is a permanent cycle that no known
differential hits; a level 10000 - r with an empty `diff` is a class whose d_r and later differentials are undetermined. The paper (arXiv
2412.10876v2, sections 2.1, 3.1 and 4) names no last stem: each row has a machine proof, the table goes to stem + filtration
261. That is all of the E_2-page up to stem 174 (the stems 175 and 176 have classes in filtration 88 and 87), and the range of a stem needs the stem after it: so 173 is the last.

The argument, with the locators, is in research/stem-bounds.md, section 6. In short:

Upper end: the classes of level 9000 and the undetermined ones of the stem, less the undetermined ones that must die: a
class recorded as hit without a source is hit by an undetermined class of the next stem.
Lower end, the larger of two. Counted: the classes of level 9000, less those that the undetermined differentials from the
next stem can hit: each at most one, at filtration s + r or above. A class that the image of J or tmf sees is never hit
(`Seen`), and an undetermined class for which no target is left is permanent (`without_target`). Direct: the image of J, Adams's elements mu, and the image of the kernel of the e-invariant in tmf (`direct`).
Lemma 5.65 of Isaksen, Wang and Xu (arXiv 2001.04511v3) settles the one that is open from stem 92: d_5(g_3) = h_6 d_0^2.
Their table for the cofibre of tau (Zenodo 6987227) settles d_5(D_11) from stem 109: it is not zero. `SETTLED` has these and
two more differentials, `PERMANENT` and `BY_WEIGHT` the classes that are permanent cycles for other reasons, `NOT_HIT` and `HIT` what we know
about targets.

Test, in every run: the known 2-primary order lies in the range in each stem from 1 to 90 for which the atlas has the
group, and neither lower end alone exceeds it."""

import argparse
import csv
import io
import json
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "data/ext/stem-ranges-lwx-2.json"
FIRST, LAST = 91, 173
# Classes of which the one differential d_r that is not zero is known, with its r: Lemma 5.65 for d_5(g_3); for d_5(D_11) the entry
# `classical_stable_pi_109_two_primary_lwx`; for d_8(M_1 h_2) and d_4(h_0 x_{108,6}) research/stems-push.md, sections 11 and 12, ours.
SETTLED = {(92, 4): 5, (109, 5): 5, (99, 7): 8, (108, 7): 4}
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
# x_{128,12}. Apart from PERMANENT, because scripts/stems/weight_rule.py starts from that set and finds these three itself.
BY_WEIGHT = {(120, 16, "0,1"), (128, 12, "1"), (128, 12, "2")}
# Permanent cycles that no undetermined differential of the next stem hits: (stem, filtration), one class in each.
# research/stems-push.md, section 18, ours; (120, 24) is g^6, by kappabar^6 != 0 (Behrens, Hill, Hopkins and Mahowald, Proposition 12.1).
# The ranges use them for the count in their own stem only, not to conclude that a source without a target is permanent.
NOT_HIT = {(116, 20), (116, 21), (120, 21), (120, 24), (127, 19), (127, 21)}
# Classes that a differential of the next stem does hit although the data set leaves it open: d_4(d_0 x_{107,12}) is x_{120,20}, perhaps
# plus h_0^2 d_0 x_{106,14}; the source is (121, 16). research/stems-push.md, section 18, ours. The count for stem 121 does not use it.
HIT = {(120, 20): (121, 16)}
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


def read(path: Path) -> list[dict[str, str]]:
    raw = path.read_bytes()
    text = raw.decode("utf-16" if raw[:2] == b"\xff\xfe" else "utf-8")
    return list(csv.DictReader(io.StringIO(text)))


def without_target(
    survive: dict[int, list[int]],
    undecided: dict[int, list[tuple[int, int]]],
    lost: dict[int, list[int]],
    seen: Seen,
) -> None:
    """Move the undetermined classes to `survive` for which no target is left. A target is a permanent cycle that no shorter
    differential hits, so a class of `survive` that can still be hit, an undetermined class, or one recorded as hit without a source."""
    for stem in range(2, LAST + 2):
        below = survive[stem - 1]
        places = {
            t for t in set(below) if seen.free(stem - 1, t, below.count(t)) > 0
        }
        places |= {t for t, _ in undecided[stem - 1]} | set(lost[stem - 1])
        reach = max(places, default=-1)
        found = [(s, d) for s, d in undecided[stem] if s + d > reach]
        survive[stem] += [s for s, _ in found]
        undecided[stem] = [x for x in undecided[stem] if x not in found]


def ranges(
    rows: list[dict[str, str]], lemma: bool = True, seen: Seen | None = None
) -> dict[int, tuple[int, int]]:
    """The two ends by counting classes; `lemma` turns on SETTLED, PERMANENT, BY_WEIGHT, NOT_HIT and HIT, `seen` what the image of J and tmf see."""
    survive: dict[int, list[int]] = defaultdict(list)
    undecided: dict[int, list[tuple[int, int]]] = defaultdict(list)
    # classes recorded as hit without a source; as many undetermined classes of the next stem die on them
    lost: dict[int, list[int]] = defaultdict(list)
    for r in rows:
        stem, s, level = int(r["stem"]), int(r["s"]), int(r["level"])
        if level == 9000 or (
            lemma
            and (stem, s, r["base"]) in PERMANENT | BY_WEIGHT
            and r["diff"] == "[NULL]"
            and 5000 < level < 9999
        ):
            survive[stem].append(s)
        elif 5000 < level < 9999 and r["diff"] == "[NULL]":
            undecided[stem].append((s, 10000 - level))
        elif level < 5000 and r["diff"] == "[NULL]":
            lost[stem].append(s)
    if seen:
        without_target(survive, undecided, lost, seen)
    out = {}
    for stem in range(1, LAST + 1):
        classes = survive[stem]
        settled = 0
        left = []
        for s in sorted(set(classes), reverse=True):
            count = classes.count(s)
            free_classes = seen.free(stem, s, count) if seen else count
            if lemma and (stem, s) in NOT_HIT:
                free_classes = min(free_classes, count - 1)
            left += [s] * free_classes
        sources = sorted(undecided[stem + 1], key=lambda x: -sum(x))
        for s, d in sources:
            if lemma and (stem + 1, s) in SETTLED:
                target = s + SETTLED[stem + 1, s]
                assert target >= s + d and target in left
                left.remove(target)
                settled += 1
        free = [
            x for x in sources if not (lemma and (stem + 1, x[0]) in SETTLED)
        ]
        for (n, target), (_, s) in HIT.items():
            if lemma and n == stem and any(x[0] == s for x in free):
                left.remove(target)
                free = [x for x in free if x[0] != s]
                settled += 1
        hit = 0
        for s, d in free:
            reach = [t for t in left if t >= s + d]
            if reach:
                left.remove(min(reach))
                hit += 1
        hit = min(hit, len(free) - len(lost[stem]))
        own = sum(
            not (lemma and (stem, s) in SETTLED) for s, _ in undecided[stem]
        )
        known = len(classes) - settled
        out[stem] = (known - hit, known + own - len(lost[stem - 1]))
    return out


def main() -> None:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("folder", type=Path)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    table = read(args.folder / "S0_AdamsE2_ss.csv")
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
                "research/stem-bounds.md, section 6, and research/stems-push.md, sections 11 to 14 and 18 (eleven permanent cycles, three differentials and six classes that are not hit; unrefereed)",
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
