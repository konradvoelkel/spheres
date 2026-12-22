"""The pieces of `scripts/cofibre_transport.py` that can be checked without the large tables.

The blind test against Isaksen, Wang and Xu is not run here: it needs `data/ext/motivic-c-large.csv.gz` and the
tables of `algnov`, which are local. `private/cofibre-transport-2026-12-22/REPORT.md` records its result.
"""

import importlib.util
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent


def load(name):
    spec = importlib.util.spec_from_file_location(
        name, ROOT / "scripts" / f"{name}.py"
    )
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


ct = load("cofibre_transport")


def test_space_is_an_echelon_form():
    s = ct.Space()
    assert s.add(0b110)
    assert s.add(0b011)
    assert not s.add(0b101)  # the sum of the two already there
    assert 0b101 in s
    assert 0b001 not in s


def space_of(*rows):
    s = ct.Space()
    for r in rows:
        s.add(r)
    return s


def cofibre(diff, permanent=()):
    co = ct.Cofibre()
    deg = (10, 3, 5)
    co.permanent[deg] = space_of(*permanent)
    for page, pairs in diff.items():
        co.diff[page][deg] = [(s, t, (9, 3 + page, 5)) for s, t in pairs]
        co.top_page = max(co.top_page, page)
    return co, deg


def test_the_differential_is_read_off_linearly():
    """A class that is a sum of listed sources is decided, and one outside their span is not."""
    co, deg = cofibre({2: [(0b001, 0b100), (0b010, 0b010)]})
    assert ct.differential_on(co, deg, 0b011, 2) == 0b110
    assert ct.differential_on(co, deg, 0b100, 2) is None


def test_a_permanent_cycle_extends_the_differential():
    """d_r(x) = d_r(x + p) for a permanent cycle p: this decides x where the table lists only x + p."""
    co, deg = cofibre({2: [(0b001, 0b100)]}, permanent=[0b011])
    assert ct.differential_on(co, deg, 0b010, 2) == 0b100
    assert ct.source_page(co, deg, 0b010) == (2, 0b100)


def test_a_generator_and_its_tau_multiples():
    """`elements` is computed from the generators, not from the basis `read_ext` happened to list."""
    ext = ct.Ext()
    free, torsion = (5, 2, 0), (5, 2, 1)
    for g, w, t in ((free, 4, None), (torsion, 3, 2)):
        ext.weight[g], ext.torsion[g] = w, t
        ext.by_bidegree[g[0], g[1]].append(g)
    assert sorted(ext.elements((5, 2, 4))) == [(free, 0)]
    assert sorted(ext.elements((5, 2, 3))) == [(free, 1), (torsion, 0)]
    assert sorted(ext.elements((5, 2, 2))) == [(free, 2), (torsion, 1)]
    assert sorted(ext.elements((5, 2, 1))) == [
        (free, 3)
    ]  # tau^2 kills the torsion class
    assert not ext.nonzero((5, 2, 5))


def test_a_free_tower_is_a_tau_multiple_at_every_lower_weight():
    """The bug the blind test found: a free tower reaches every lower weight, so ker i is nonzero there."""
    ext = ct.Ext()
    g = (29, 9, 0)
    ext.weight[g], ext.torsion[g] = 17, None
    ext.by_bidegree[29, 9].append(g)
    assert not ext.has_tau_multiple((29, 9, 17))
    assert ext.has_tau_multiple((29, 9, 16))
    assert ext.has_tau_multiple((29, 9, 4))


@pytest.mark.parametrize(
    "field",
    ["stem", "filtration", "index", "tau_power", "status", "rule", "detail"],
)
def test_the_ledger_has_its_columns(field):
    assert field in ct.LEDGER_COLUMNS
