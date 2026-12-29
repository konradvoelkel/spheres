"""The further stems over R (`scripts/tables/ext_motivic_r_long.py`) and the reader of `programs/rmot`."""

import json
import shutil
import subprocess
from pathlib import Path
from typing import Any

import ext_motivic_r_adams as A
import ext_motivic_r_long as L
import ext_motivic_r_products as P
import ext_motivic_r_read as Read
import pytest
import test_ext_motivic_r_adams as T

ROOT = Path(__file__).resolve().parent.parent
DOC = json.loads(L.FILE.read_text(encoding="utf-8"))
ROWS: dict[tuple[int, int], list[Any]] = {
    (r[0], r[1]): r[2:] for r in DOC["rows"]
}
EVERY = T.ROWS | ROWS


@pytest.mark.skipif(shutil.which("cargo") is None, reason="needs cargo")
def test_the_stored_table_from_rmot(monkeypatch: pytest.MonkeyPatch) -> None:
    """The reader, with the products of two classes that it gets by associativity, gives the table that the Python products give."""
    run = ["cargo", "run", "--release", "--locked", "--quiet", "--", "products"]
    bounds = [45, A.TOTAL, A.LAST, A.COWEIGHT]
    done = subprocess.run(
        [*run, *map(str, bounds)],
        cwd=ROOT / "programs" / "rmot",
        capture_output=True,
        text=True,
    )
    assert done.returncode == 0, done.stderr
    algebra: P.Algebra = Read.Algebra(
        done.stdout.splitlines(), A.COWEIGHT, A.LAST, A.TOTAL
    )
    assert A.dump(A.table(A.Adams(algebra))) == A.FILE.read_text(
        encoding="utf-8"
    )


def test_every_further_cell_has_one_group() -> None:
    assert not set(ROWS) & set(T.ROWS)
    assert {(c, s) for c, s in EVERY if 4 <= c <= 11} == {
        (c, s) for c, last in L.STEMS.items() for s in range(1, last + 1)
    }
    for cell, (order, _, possible, _) in ROWS.items():
        assert [sum(p) for p in possible] == [order], cell


def test_the_eta_periodic_values() -> None:
    """Guillou and Isaksen, arXiv 1510.01283, Theorem 1.1: with eta inverted the Milnor-Witt stem 4k - 1 has the group Z/2^(u+1), u the 2-adic
    valuation of 4k, and the others from 1 on are 0 at 2. The last stems of the table have these values; nothing in the program uses the theorem."""
    last = {c: EVERY[c, L.STEMS[c]][2] for c in L.STEMS}
    assert last == {
        4: [[]],
        5: [[]],
        6: [[]],
        7: [[4]],
        8: [[]],
        9: [[]],
        10: [[]],
        11: [[3]],
    }


def test_the_orders_and_the_groups_fit_over_c(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """Corollary 3.8, as in `test_ext_motivic_r_adams.py`, in the further cells."""
    monkeypatch.setattr(T, "ROWS", EVERY)
    seen = 0
    for c, s in ROWS:
        if {(c, s + 1), (c - 1, s)} <= set(EVERY):
            coker = EVERY[c, s][0] - T.rank_of_rho(c, s + 1)
            ker = EVERY[c - 1, s][0] - T.rank_of_rho(c - 1, s)
            assert coker + ker == sum(T.over_c().get((c, s), ())), (c, s)
            seen += 1
    assert seen == 59
    groups = {x: [tuple(g) for g in r[2]] for x, r in EVERY.items()}
    assert T.fits_over_c(groups)


def test_what_is_beyond_the_bounds() -> None:
    """A differential into the stems that are looked at with a target above `TOTAL` or `LAST` is found, one in the stem 0 does not count."""
    near, far = [20, 3, 9, 5, 1], [20, 3, 9, 50, 1]
    assert L.beyond([near, far, [0, 30, -5, 1, 1]], 12, 31) == [far]


def test_the_groups_that_the_atlas_enters() -> None:
    """`r_stems_adams_further` has the further cells that the atlas did not have, up to the weight 18 of the window, each with its one group."""
    cells = T.atlas_groups(("r_stems_adams_further",))
    assert set(cells) == {(c, s) for c, s in ROWS if s - c <= 18} - {
        (6, 15),
        (6, 16),
    }
    for cell, group in cells.items():
        assert ROWS[cell][2] == [list(group)], cell
