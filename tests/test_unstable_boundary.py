"""The boundary map Delta of the EHP sequence and the composites of `unstable_elements_stems_1_to_7` (Toda 1962, Ch. V), against the
suspensions of the same tables: the sequence is exact at every group of stems 1 to 7 (SPEC §13.53)."""

from __future__ import annotations

from typing import Any

import pytest
from atlas.checks_elements import combination, shifted
from test_unstable_elements import data as data
from test_unstable_elements import (
    group,
    kernel_and_cokernel,
    order,
    size,
    smith,
)
from test_unstable_elements import rows as rows

Rows = dict[str, dict[str, Any]]


@pytest.fixture(scope="module")
def table(data: dict[str, Any]) -> dict[str, Any]:
    t: dict[str, Any] = next(
        t
        for t in data["element_tables"]
        if t["id"] == "unstable_elements_stems_1_to_7"
    )
    return t


def suspension(rows: Rows, text: str) -> dict[str, int]:
    """E of a combination of generators, reduced by the orders of the next sphere; a stable name is shifted."""
    out: dict[str, int] = {}
    for c, name in combination(text, rows):
        up = rows[name].get("suspends_to") or shifted(name, 1)
        for d, target in combination(up, rows):
            out[target] = out.get(target, 0) + c * d
    return {
        x: c % order(rows[x]) if x in rows and order(rows[x]) else c
        for x, c in out.items()
        if not (x in rows and order(rows[x]) and c % order(rows[x]) == 0)
    }


def test_the_boundary_map_is_exact(table: dict[str, Any], rows: Rows) -> None:
    listed: dict[tuple[int, int], list[str]] = {}
    for b in table["boundary"]:
        n = b["target"]["n"]
        listed.setdefault((n, b["source"]["i"] - n), []).append(b["equals"])
    seen = 0
    for n in range(2, 9):
        for k in range(1, 8):
            here = group(rows, n, k)
            middle = group(rows, 2 * n + 1, k + 1 - n)
            kernel, coker = kernel_and_cokernel(rows, n, k)
            if not here or not middle or n in (3, 7):
                assert (n, k) not in listed
                assert kernel == (0, 1), (n, k)
                continue
            images = listed.pop((n, k))
            assert len(images) == len(middle), (n, k)
            for x in images:
                assert not suspension(rows, x), (n, k, x)
            names = [x for x, _ in here]
            relations = [
                [o if i == j else 0 for j in range(len(here))]
                for i, (_, o) in enumerate(here)
            ]
            lines = [[0] * len(here) for _ in images]
            for line, x in zip(lines, images, strict=True):
                for c, name in combination(x, rows):
                    line[names.index(name)] += c
            # pi_i(S^n) modulo the image of Delta is the image of E in the next group
            quotient = size(smith(lines + relations, len(here)), len(here))
            above = (
                size([o for _, o in group(rows, n + 1, k)], 1)
                if group(rows, n + 1, k)
                else (0, 1)
            )
            assert quotient == (
                above[0] - coker[0],
                above[1] // coker[1],
            ), (n, k)
            # the kernel of Delta is the image of H, that is the cokernel of E one stem up
            total = size([o for _, o in middle], len(middle))
            source = size([o for _, o in here], len(here))
            if total[0] == source[0] == 0:
                kernel_order = total[1] * quotient[1] // source[1]
                up = kernel_and_cokernel(rows, n, k + 1)[1]
                assert (0, kernel_order) == up, (n, k)
            seen += 1
    assert not listed
    assert seen == len(
        {(b["target"]["n"], b["source"]["i"]) for b in table["boundary"]}
    )


def test_composites_suspend_to_each_other(
    table: dict[str, Any], rows: Rows
) -> None:
    by = {tuple(c["of"]): c["equals"] for c in table["composites"]}
    seen = 0
    for of, equals in by.items():
        up = by.get(tuple(shifted(x, 1) for x in of))
        if up is not None:
            want = {x: c for c, x in combination(up, rows)}
            assert suspension(rows, equals) == want, of
            seen += 1
    assert seen == 4
