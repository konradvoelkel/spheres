"""Toda's generators of the unstable groups in stems 1 to 7 at the prime 2 (`unstable_elements_stems_1_to_7`), against the
exact sequence of suspension, Hopf invariant and Delta, the atlas's values, and the stable stems we compute (SPEC §13.53)."""

from __future__ import annotations

import json
import re
from collections import defaultdict
from pathlib import Path
from typing import Any

import pytest
from atlas.checks_elements import multiple
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parent.parent
LAST = 7
Group = list[
    tuple[str, int]
]  # name and order of each generator, 0 for infinite


@pytest.fixture(scope="module")
def data() -> dict[str, Any]:
    d: dict[str, Any] = load_plain(ROOT / "data" / "atlas.yaml")
    return d


@pytest.fixture(scope="module")
def rows(data: dict[str, Any]) -> dict[str, dict[str, Any]]:
    (t,) = (
        t
        for t in data["element_tables"]
        if t["id"] == "unstable_elements_stems_1_to_7"
    )
    return {e["name"]: e for e in t["elements"]}


def order(e: dict[str, Any]) -> int:
    return 0 if e["order"] == "infinite" else int(e["order"])


def group(rows: dict[str, dict[str, Any]], n: int, k: int) -> Group:
    """pi_(n+k)(S^n) at 2; beyond n = k + 2 the group of that sphere."""
    if k < 0 or (n == 1 and k > 0):
        return []
    if k == 0:
        return [("iota", 0)]
    n = min(n, k + 2)
    return [
        (name, order(e))
        for name, e in rows.items()
        if e["target"]["n"] == n and e["source"]["i"] == n + k
    ]


def size(diagonal: list[int], generators: int) -> tuple[int, int]:
    """Rank and order of the torsion of Z^generators modulo a relation matrix with this Smith form."""
    full = diagonal + [0] * (generators - len(diagonal))
    torsion = 1
    for x in full:
        torsion *= abs(x) or 1
    return full.count(0), torsion


def smith(rels: list[list[int]], n: int) -> list[int]:
    """The diagonal after integer row and column operations; its zeros and the product of the rest are what `size` reads."""
    m, out = [r[:] for r in rels], []
    while cells := [
        (abs(x), i, j) for i, r in enumerate(m) for j, x in enumerate(r) if x
    ]:
        _, i, j = min(cells)
        p, row = m[i][j], m[i]
        for a, r in enumerate(m):
            if a != i:
                q = r[j] // p
                m[a] = [x - q * y for x, y in zip(r, row, strict=True)]
        for b in range(n):
            if b != j:
                q = row[b] // p
                for r in m:
                    r[b] -= q * r[j]
        if all(not r[j] for r in m if r is not m[i]) and not any(
            x for b, x in enumerate(m[i]) if b != j
        ):
            out.append(p)
            m[i] = [0] * n
    return out


def kernel_and_cokernel(
    rows: dict[str, dict[str, Any]], n: int, k: int
) -> tuple[tuple[int, int], tuple[int, int]]:
    """Rank and torsion order of the kernel and of the cokernel of E: pi_(n+k)(S^n) -> pi_(n+k+1)(S^(n+1))."""
    a, b = group(rows, n, k), group(rows, n + 1, k)
    if k == 0 or n >= k + 2:
        return (0, 1), (0, 1)
    images = []
    for name, _ in a:
        line = [0] * len(b)
        if (to := rows[name]["suspends_to"]) != "0":
            c, target = multiple(to, rows)
            line[[x for x, _ in b].index(target)] = c
        images.append(line)
    relations = [
        [o if i == j else 0 for j in range(len(b))]
        for i, (_, o) in enumerate(b)
        if o
    ]
    for line, (name, o) in zip(images, a, strict=True):
        # a homomorphism: the order of an element kills its image
        assert all(
            (o * c) % m == 0 if m else o * c == 0
            for c, (_, m) in zip(line, b, strict=True)
        ), name
    cokernel = size(smith(images + relations, len(b)), len(b))
    ra, ta = size([o for _, o in a], len(a))
    rb, tb = size([o for _, o in b], len(b))
    image_rank = rb - cokernel[0]
    kernel_rank = ra - image_rank
    if ra and image_rank:
        # an infinite source with infinite image does not occur in this range
        raise AssertionError((n, k))
    # the torsion of the kernel: what the generators of finite order send to zero
    finite = [x for x, (_, o) in zip(images, a, strict=True) if o]
    missed = size(smith(finite + relations, len(b)), len(b))[1]
    torsion = ta * missed // tb
    return (kernel_rank, torsion), cokernel


def test_suspensions_fit_the_exact_sequence(
    rows: dict[str, dict[str, Any]],
) -> None:
    """pi_(n+k)(S^n) -E-> pi_(n+k+1)(S^(n+1)) -H-> pi_(n+k+1)(S^(2n+1)) -Delta-> pi_(n+k-1)(S^n) -E->, exact at 2: the third group is an
    extension of the kernel of the last E by the cokernel of the first."""
    seen = 0
    for n in range(1, LAST + 2):
        for k in range(1, LAST + 1):
            _, coker = kernel_and_cokernel(rows, n, k)
            ker, _ = kernel_and_cokernel(rows, n, k - 1)
            middle = group(rows, 2 * n + 1, k - n)
            rank, torsion = size([o for _, o in middle], len(middle))
            assert rank == coker[0] + ker[0], (n, k)
            if rank == 0:
                assert torsion == coker[1] * ker[1], (n, k)
            elif ker[0]:
                # Z -Delta-> Z: injective on the free part, so H is zero
                assert coker == (0, 1), (n, k)
                assert ker[1] == 1, (n, k)
            else:
                # H embeds the cokernel in Z, and the kernel is a quotient of Z
                assert coker[1] == 1, (n, k)
            seen += bool(middle)
        # the last stem, where the next one is not in the table: the kernel is a quotient of the middle group, which is cyclic here
        ker, _ = kernel_and_cokernel(rows, n, LAST)
        middle = group(rows, 2 * n + 1, LAST + 1 - n)
        rank, torsion = size([o for _, o in middle], len(middle))
        assert ker[0] <= rank, n
        assert ker[1] == 1 if ker[0] else rank or torsion % ker[1] == 0, n
    assert seen > 20


def test_orders_are_the_two_primary_values(
    data: dict[str, Any], rows: dict[str, dict[str, Any]]
) -> None:
    (t,) = (t for t in data["tables"] if t["id"] == "toda_unstable_table")
    seen = 0
    for c in t["cells"]:
        n, k = c["target"]["n"], c["source"]["i"] - c["target"]["n"]
        if n < 2 or not 1 <= k <= LAST:
            continue
        want = []
        for part in c["value"]["plain"].replace("⊕", "+").split("+"):
            m = re.fullmatch(r"\(?Z(?:/(\d+))?\)?(?:\^(\d+))?", part.strip())
            if part.strip() == "0":
                continue
            assert m, c["value"]
            o = int(m[1] or 0)
            two = o & -o
            want += [two] * int(m[2] or 1) if two != 1 else []
        assert sorted(o for _, o in group(rows, n, k)) == sorted(want), (n, k)
        seen += 1
    assert seen > 30


def test_stable_images_are_classes_we_compute(
    rows: dict[str, dict[str, Any]],
) -> None:
    """On the first stable sphere the groups are those of `low-stems-2.json`, and each has one generator."""
    d = json.loads((ROOT / "data" / "ext" / "low-stems-2.json").read_text())
    towers = defaultdict(list)
    for r in (dict(zip(d["columns"], r, strict=True)) for r in d["rows"]):
        if r["generator"]:
            towers[r["stem"]].append(r["order"])
    for k in range(1, LAST + 1):
        assert [o for _, o in group(rows, k + 2, k)] == towers[k]
