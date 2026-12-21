"""The atlas's Ext tables against three published computations (scripts/ext_reference.py cuts them to t <= 60).

- Lin (Zenodo 7865526) and Beauvais-Feisthauer-Chatham-Chua (Zenodo 8021736): the dimension of classical Ext in every
  bidegree.
- Isaksen-Wang-Xu (Zenodo 6987157): every classical class with its h0, h1 and h2 multiplications, and every C-motivic
  class with its weight and tau-torsion.

All three are computed independently of scripts/ext_motivic.py, so agreement is a check of the program, not of a copy.
"""

from __future__ import annotations

import collections
import json
from pathlib import Path
from typing import Any

import pytest

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data" / "ext"
TOP = 60
# (stem, filtration change) of multiplication by h0, h1, h2
SHIFT = {0: (0, 1), 1: (1, 1), 2: (3, 1)}
# Isaksen-Wang-Xu's classical E2 file lists a class twice ("... again", drawn twice in their chart) in these
# bidegrees; Lin, Beauvais-Feisthauer-Chatham-Chua and their own C-motivic file have one class there
AGAIN = {(28, 8), (28, 9), (32, 7), (32, 8)}


def load(name: str) -> dict[str, Any]:
    d: dict[str, Any] = json.loads((DATA / name).read_text(encoding="utf-8"))
    return d


OURS = load("classical-2.json")
OURS_C = load("motivic-c-2.json")


def our_ranks() -> collections.Counter[tuple[int, int]]:
    return collections.Counter((r[0], r[1]) for r in OURS["rows"])


def f2_rank(vectors: list[set[Any]]) -> int:
    basis: list[set[Any]] = []
    for v in vectors:
        v = set(v)
        for b in basis:
            if max(b) in v:
                v ^= b
        if v:
            basis.append(v)
            basis.sort(key=max, reverse=True)
    return len(basis)


def test_the_reference_files_say_where_they_come_from() -> None:
    for name in (
        "iwx-classical-e2-2.json",
        "iwx-motivic-c-e2-2.json",
        "lin-classical-e2-rank-2.json",
        "bcc-classical-e2-rank-2.json",
    ):
        d = load(name)
        assert d["license"] == "CC-BY-4.0"
        assert (
            d["authors"]
            and d["doi"]
            and d["record"].startswith("https://zenodo.org/records/")
        )
        assert d["changes"].startswith(f"cut to t = stem + f <= {TOP}")
        assert all(r[0] + r[1] <= TOP for r in d["rows"])


@pytest.mark.parametrize(
    "name", ["lin-classical-e2-rank-2.json", "bcc-classical-e2-rank-2.json"]
)
def test_classical_ext_has_the_published_dimension_in_every_bidegree(
    name: str,
) -> None:
    theirs = {(m, f): n for m, f, n in load(name)["rows"]}
    ours = our_ranks()
    assert OURS["tmax"] == TOP
    assert {k: v for k, v in ours.items() if v} == theirs
    assert sum(theirs.values()) == 360


def iwx_classical() -> list[list[Any]]:
    return [
        r
        for r in load("iwx-classical-e2-2.json")["rows"]
        if not r[2].endswith(" again")
    ]


def test_classical_classes_agree_with_isaksen_wang_xu() -> None:
    rows = load("iwx-classical-e2-2.json")["rows"]
    assert {(r[0], r[1]) for r in rows if r[2].endswith(" again")} == AGAIN
    theirs = collections.Counter((r[0], r[1]) for r in iwx_classical())
    ours = our_ranks()
    # their h0-tower on 1 stops at h0^3, marked h0-periodic; ours goes to t = 60
    assert [r[2] for r in rows if r[3]] == ["h0^3"]
    tower = {(0, f) for f in range(4, TOP + 1)}
    assert all(ours[k] == 1 for k in tower)
    assert {k: v for k, v in ours.items() if k not in tower} == dict(theirs)


def test_h0_h1_h2_have_the_published_rank_in_every_bidegree() -> None:
    rows = iwx_classical()
    names = collections.defaultdict(set)
    for r in rows:
        names[(r[0], r[1])].add(r[2])

    def resolve(target: str, into: set[str]) -> set[str]:
        terms = (
            {target}
            if target in into
            else {t.strip() for t in target.split(" + ")}
        )
        assert terms <= into, (target, into)
        return terms

    theirs: dict[tuple[int, int, int], int] = {}
    for m, f in names:
        for h, (dm, df) in SHIFT.items():
            if m + dm + f + df > TOP:
                continue
            into = names.get((m + dm, f + df), set())
            vs = [
                {"(tower)"} if r[4 + h] == "loc" else resolve(r[4 + h], into)
                for r in rows
                if (r[0], r[1]) == (m, f) and r[4 + h]
            ]
            theirs[(m, f, h)] = f2_rank(vs)
    groups = collections.defaultdict(list)
    for i, r in enumerate(OURS["rows"]):
        groups[(r[0], r[1])].append(i)
    ours: dict[tuple[int, int, int], int] = {}
    for (m, f), idx in groups.items():
        for h, (dm, df) in SHIFT.items():
            if m + dm + f + df <= TOP:
                ours[(m, f, h)] = f2_rank(
                    [{j for j, _ in OURS["rows"][i][3 + h]} for i in idx]
                )
    # the h0-tower on 1 is listed by them only to h0^3
    skip = {(0, f, 0) for f in range(3, TOP)}
    keys = (set(ours) | set(theirs)) - skip
    assert len(keys) == 888
    assert {k: ours.get(k, 0) for k in keys} == {
        k: theirs.get(k, 0) for k in keys
    }


def test_c_motivic_classes_agree_with_isaksen_wang_xu() -> None:
    rows = load("iwx-motivic-c-e2-2.json")["rows"]
    theirs = collections.Counter((r[0], r[1], r[2], r[3]) for r in rows)
    ours = collections.Counter(
        (r[0], r[1], r[2], r[3] or 0) for r in OURS_C["rows"]
    )
    assert OURS_C["tmax"] == TOP
    # their h1-towers stop at a class marked h1-periodic; ours go on, each class killed by tau
    for m, f, w, *_ in (r for r in rows if r[5]):
        j = 1
        while m + j + f + j <= TOP:
            key = (m + j, f + j, w + j, 1)
            if ours[key] > theirs[key]:
                ours[key] -= 1
            j += 1
    tower = {(0, f, 0, 0) for f in range(4, TOP + 1)}
    assert all(ours[k] == 1 for k in tower)
    assert {k: v for k, v in ours.items() if v and k not in tower} == dict(
        theirs
    )
    assert sum(theirs.values()) == 352
