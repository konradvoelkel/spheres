"""The Adams spectral sequence over C2 (scripts/tables/ext_c2_adams.py, ext_c2_groups.py): the stored file against the printed tables, the atlas and the classical
stems; and, with EXT_FULL=1, the programs again."""

from __future__ import annotations

import json
import os
import sys
from pathlib import Path
from typing import Any

import pytest
from atlas import terms as T
from test_ext_c2 import groups_of_the_atlas

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts" / "tables"))

import ext_c2_adams as S  # noqa: E402
import ext_c2_groups as G  # noqa: E402
import ext_c2_maps as X  # noqa: E402
import ext_motivic_r_adams as A  # noqa: E402
from ext_c2_printed import PRINTED  # noqa: E402

DOC = json.loads(G.FILE.read_text(encoding="utf-8"))
ROWS: dict[tuple[int, int], dict[str, Any]] = {
    (r[1], r[0]): dict(zip(DOC["columns"], r, strict=True)) for r in DOC["rows"]
}
# log2 of the orders of the classical 2-primary stems 1 to 25 (item classical_stable_low and Isaksen-Wang-Xu, arXiv 2001.04511v3, Table 1)
CLASSICAL = [1, 1, 3, 0, 0, 1, 4, 2, 3, 1, 3, 0, 0, 2, 6]
CLASSICAL += [2, 4, 4, 4, 3, 2, 2, 8, 2, 2]


def exponents(nf: T.NF) -> list[int]:
    """The 2-primary part of the torsion."""
    return sorted(
        (q.bit_length() - 1 for q in nf.torsion if q & (q - 1) == 0),
        reverse=True,
    )


def test_each_printed_differential_has_its_place() -> None:
    """Tables 11.3 and 11.4, for sources in the range: a differential from this degree. `test_the_programs_again` compares the classes."""
    found = {tuple(r[:4]) for r in DOC["differentials"]}
    n = 0
    for table, page in (("11.3", 2), ("11.4", 3)):
        for s, f, c, *_ in PRINTED[table]["rows"]:
            if s in S.SOURCES[1]:
                n += 1
                assert (page, c, s, f) in found, (table, s, f, c)
    assert n >= 40


def test_no_differential_is_later_than_the_third() -> None:
    """Theorem 11.14 of Guillou and Isaksen."""
    assert {r[0] for r in DOC["differentials"]} == {2, 3}


def test_the_groups_of_the_atlas() -> None:
    """Every finite group of the atlas in the range has the order of the last page, and is among those that the rules leave; in coweight 0 the same for the torsion."""
    forced = compared = 0
    for (s, c), some in groups_of_the_atlas().items():
        row = ROWS.get((s, c))
        if row is None:
            continue
        for nf in some:
            free = nf.rank + nf.padic.count(2)
            if not nf.concrete or free != row["rank"]:
                assert not nf.concrete, (s, c)
                continue
            group = exponents(nf)
            assert sum(group) == row["log2_order"], (s, c)
            if row["possible"] is not None:
                compared += 1
                assert group in row["possible"], (s, c)
                forced += len(row["possible"]) == 1
    assert compared >= 140 and forced >= 130


def test_the_cells() -> None:
    """research/ext-c2-groups.md, section 8: the orders of the named generators give the order of the last page, and the program leaves the same group.
    (17,14) was open before; there the atlas has its group from the charts of Guillou and Isaksen."""
    generators = {
        (18, 15): [1, 1, 1, 3],
        (19, 16): [1, 1, 1, 1, 3, 3],
        (21, 16): [1] * 6,
        (22, 15): [1, 3, 1, 4],
        (23, 16): [4, 4, 3, 3, 1, 1, 1],
        (17, 14): [3, 2, 1],
        (20, 15): [1] * 4,
        (21, 15): [1] * 4,
        (22, 16): [1] * 6,
    }
    for (s, w), orders in generators.items():
        row = ROWS[s, s - w]
        assert sum(orders) == row["log2_order"], (s, w)
        assert row["possible"] == [sorted(orders, reverse=True)], (s, w)


def test_the_classical_stems() -> None:
    """The exact sequence (12.1) of Guillou and Isaksen, from the cofibre of rho: 0 -> coker(rho) in (s, c) -> pi_s -> ker(rho) in (s, c - 1) -> 0.
    It does not test the differentials in `decided`, where the changes cancel (research/ext-c2-groups.md, section 5)."""
    for c in range(2, 8):
        for s in range(1, 25):
            here, above, below = (
                ROWS[s, c],
                ROWS[s + 1, c],
                ROWS[s, c - 1],
            )
            assert (
                here["log2_order"]
                - above["rank_of_rho"]
                + below["log2_order"]
                - below["rank_of_rho"]
                == CLASSICAL[s - 1]
            ), (s, c)


def test_the_classical_stems_in_coweight_0() -> None:
    """The same sequence with the torsion T of coweight 0: the fixed point map adds the index of its images to the cokernel of rho. The orders of
    ker(rho) and of rho T come from the sequence in coweight 1."""

    def kernel(s: int) -> int:
        return int(
            CLASSICAL[s - 1]
            - (ROWS[s, 1]["log2_order"] - ROWS[s + 1, 1]["rank_of_rho"])
        )

    for s in range(6, 17):
        above = ROWS[s + 1, 0]["log2_order"] - kernel(s + 1)
        below = ROWS[s, -1]["log2_order"] - ROWS[s, -1]["rank_of_rho"]
        assert above >= 0 and kernel(s) >= 0
        assert (
            ROWS[s, 0]["log2_order"]
            - above
            + G.landweber(s + 1)
            - G.landweber(s)
            + below
            == CLASSICAL[s - 1]
        ), s


def test_the_image_of_the_fixed_point_map() -> None:
    """The exponents of Landweber's b_n (Theorem 2.2) for n = 1 to 9."""
    assert [G.landweber(n) for n in range(1, 10)] == [1, 2, 3, 4, 4, 4, 4, 5, 5]


@pytest.mark.skipif(
    not os.environ.get("EXT_FULL"), reason="five minutes: EXT_FULL=1"
)
def test_the_programs_again() -> None:
    q = S.run(X.tables())
    assert G.FILE.read_text(encoding="utf-8") == G.dump(G.document(q))
    reader = G.Reader(q.t)
    # the printed differentials, class by class
    for table, r in (("11.3", 2), ("11.4", 3)):
        step = q.steps[r - 2]
        for s, f, c, source, target in PRINTED[table]["rows"]:
            if s > 28:
                continue
            v, d = reader.read(source)
            w, e = reader.read(target)
            assert d == (c, s, f) and e == S.up(r)(d)
            zero = step.page.at(e)[0]
            assert not A.rest(step.d(v, d) ^ w, zero), (table, s, f, c)
    # a hidden extension leads from a class that survives to one that survives, and the visible product is 0
    b = G.Bounds(q)
    for by, some in b.hidden.items():
        for (c, s, f), rows in some.items():
            for v, _, w in rows:
                assert v and w and not b.by(by, v, (c, s), f)
    known = groups_of_the_atlas()
    for off in (
        "multiples",
        "subtract",
        "ideals",
        "products",
        "count",
        "cells",
    ):
        less = G.Bounds(q, frozenset({off}))
        for c, s in less.size:
            for nf in known.get((s, c), ()):
                if nf.concrete:
                    assert tuple(exponents(nf)) in less.groups((c, s)), off
