"""The groups of homotopy spheres (`atlas.homotopy_spheres`) against the published tables, typed in from print."""

from __future__ import annotations

import functools
import json
from math import prod
from pathlib import Path
from typing import Any

import pytest
from atlas import homotopy_spheres as H
from conftest import real_atlas, real_table

ROOT = Path(__file__).parents[1]

# Isaksen-Wang-Xu 2023 (arXiv 2001.04511v3), Table 1, last column (pp. 5-7), read on the page images. "b" is the underlined
# contribution of bP_{n+1}; alternatives are separated by "|". Dimension 4 has "?" there: the column is about smooth structures.
IWX = """
1 0; 2 0; 3 0; 5 0; 6 0; 7 b; 8 2; 9 b.2^2; 10 2.3; 11 b; 12 0; 13 3; 14 2; 15 b.2; 16 2; 17 b.2^3; 18 2.8; 19 b.2; 20 8.3;
21 b.2^2; 22 2^2; 23 b.2.8.3; 24 2; 25 b.2; 26 2^2.3; 27 b; 28 2; 29 3; 30 3; 31 b.2^2; 32 2^3; 33 b.2^4; 34 2^3.4; 35 b.2^2;
36 2.3; 37 b.2^2.3; 38 2.4.3.5; 39 b.2^5.3; 40 2^4.4.3; 41 b.2^4; 42 2^2.8.3; 43 b; 44 8; 45 b.2^3.16.9.5; 46 2^4.3;
47 b.2^3.4.3; 48 2^3.4; 49 b.2.3; 50 2^3.3; 51 b.2.8; 52 2^3.3; 53 b.2^4; 54 2.4; 55 b.3; 56 0; 57 b.2^2; 58 2^2; 59 b.2^2;
60 4; 61 0; 62 2^3.3; 63 b.2^2.4; 64 2^5.4; 65 b.2^8.4.3; 66 2^6.8; 67 b.2^3.4; 68 2^3.3; 69 b.2^4; 70 2^5.4^2; 71 b.2^6.4.8;
72 2^7.3; 73 b.2^6; 74 2.4^3.3; 75 b.2.9; 76 2^2.4.5; 77 b.2^5.4; 78 2^3.4^2.3; 79 b.2^6.4; 80 2^8; 81 b.2^4.4.8.3^2;
82 2^6.8.3.7|2^4.4.8.3.7; 83 b.2^3.8.5; 84 2^6.3^2|2^5.3^2; 85 b.2^6.4^2.3^2|b.2^5.4^2.3^2|b.2^4.4^3.3^2|b.2^7.4.3^2;
86 2^4.8^2.3.5|2^2.4.8^2.3.5; 87 b.2^5.4; 88 2^4.4; 89 b.2^4; 90 2^4.8.3|2^3.8.3
"""
# Kervaire-Milnor 1963: the orders of Theta_n, n = 1 to 18 (p. 504; "?" for 3), and of bP_{n+1}, n = 5 to 19 odd (p. 512)
KM_THETA = [1, 1, 1, 1, 1, 1, 28, 2, 8, 6, 992, 1, 3, 2, 16256, 2, 16, 16]
KM_BP = {5: 1, 7: 28, 9: 2, 11: 992, 13: 1, 15: 8128, 17: 2, 19: 130816}
# OEIS A001676, b-file, n = 1 to 83, on 2026-12-29
OEIS = """1 1 1 1 1 1 28 2 8 6 992 1 3 2 16256 2 16 16 523264 24 8 4 69524373504 2 4 12 67100672 2 3 3 7767211311104 8 32 32
3014494287036416 6 24 120 2303837503821447168 192 32 96 341653284209033216 8 11520 48 798366828940770681028608 32 12 24
11852230872517975212032 24 32 8 91678339751618435453288448 1 8 4 1986677733776616536315084668928 4 1 24
284423744326342962334231917756416 128 6144 512 358023139536331149317629074735104 24 32 512
31813211229730824414832873180457711081357312 384 128 384 52433071782202441664551825343225266176 80 256 384
10100148462238756233512227279688167964035514368 256 9216 10752 2352237171285868533606335518239551583013820170240"""


@functools.cache
def spheres() -> dict[int, H.Sphere]:
    def ext(name: str) -> dict[str, Any]:
        doc: dict[str, Any] = json.loads(
            (ROOT / f"data/ext/{name}.json").read_text()
        )
        return doc

    ranges, odd = H.inputs(
        ext("stem-ranges-lwx-2"),
        {p: ext(f"adams-novikov-{p}") for p in H.TABLES},
    )
    return {s.n: s for s in H.spheres(real_atlas(), real_table(), ranges, odd)}


def printed(s: str) -> tuple[bool, tuple[int, ...]]:
    """Whether bP is there, and the other cyclic summands."""
    parts = [x for x in s.strip().split(".") if x != "0"]
    out: list[int] = []
    for x in parts:
        if x != "b":
            q, _, e = x.partition("^")
            out += [int(q)] * int(e or 1)
    return "b" in parts, tuple(sorted(out))


def iwx_rows() -> dict[int, list[tuple[bool, tuple[int, ...]]]]:
    rows = (r.split() for r in IWX.replace("\n", " ").split(";"))
    return {int(n): [printed(a) for a in v.split("|")] for n, v in rows}


def ours(n: int) -> tuple[bool, tuple[int, ...]]:
    s = spheres()[n]
    assert s.group is not None, n
    return s.bp > 1, tuple(sorted(s.group))


def test_isaksen_wang_xu() -> None:
    rows = iwx_rows()
    assert sorted(rows) == [n for n in range(1, 91) if n != 4]
    # 70, 71: the erratum iwx_2023_stems_70_71 (Burklund-Isaksen-Xu); each has half the printed order
    assert {n for n, alts in rows.items() if ours(n) not in alts} == {70, 71}
    for n in (70, 71):
        assert prod(rows[n][0][1]) == 2 * prod(ours(n)[1])
    assert {n for n, alts in rows.items() if len(alts) > 1} == {
        82,
        84,
        85,
        86,
        90,
    }
    # 82: our group is the one that the column of the v_1-torsion in the same row gives: 2^5.8, and one more Z/2 from eta mu
    assert ours(82) == rows[82][0]


def test_kervaire_milnor() -> None:
    for n, order in enumerate(KM_THETA, 1):
        assert spheres()[n].order == (order, order), n
    # their 130816 for n = 19 is half of our 261632
    assert {n for n, b in KM_BP.items() if H.bp_order(n) != b} == {19}
    assert H.bp_order(19) == 2 * KM_BP[19]


def test_oeis() -> None:
    terms = [int(x) for x in OEIS.split()]
    assert len(terms) == 83
    differ = {n for n, t in enumerate(terms, 1) if spheres()[n].order != (t, t)}
    assert differ == {70, 71}
    assert all(terms[n - 1] == 2 * spheres()[n].order[0] for n in differ)


def test_unique_smooth_structures() -> None:
    """The dimensions with Theta_n = 0, as in the problem smooth_structures_on_spheres."""
    assert [n for n, s in spheres().items() if s.order[1] == 1] == [
        *range(1, 7),
        12,
        56,
        61,
    ]
    assert all(s.order[0] > 1 for n, s in spheres().items() if s.order[1] != 1)


def test_open_dimensions() -> None:
    """A group is given exactly where the atlas has the stem; the order alone is known in two more dimensions."""
    known = [n for n, s in spheres().items() if s.group is not None]
    assert known[:94] == list(range(1, 95))
    for n in (95, 98):
        s = spheres()[n]
        assert s.order[0] == s.order[1], n
    s126 = spheres()[126]
    assert s126.bp == 1 and spheres()[125].bp == 1
    assert s126.parts[2].order == (4, 7) and s126.parts[3].order == (1, 2)


def test_order_two_of_theta_j() -> None:
    """The kernel of the Kervaire invariant is taken only from groups (Z/2)^r, where it does not depend on the invariant."""
    part = H.Part((3, 3), (2, 4))
    assert H.kernel_of_kervaire(62, part).group is None
    assert H.kernel_of_kervaire(61, part) == part
    assert H.kernel_of_kervaire(14, H.Part((2, 2), (2, 2))).group == (2,)


def test_the_image_of_j_must_be_there() -> None:
    assert H.without_j(15, 2, (2, 32)) == (2,)
    with pytest.raises(ValueError, match="no summand"):
        H.without_j(15, 2, (2, 16))
