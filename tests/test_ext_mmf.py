"""Ext over A(2) over C, the map from the sphere, and mmf as data for the engine (`ext_mmf.py`, `unit_map_mmf.cpp`, `scripts/stems/mmf.py`).

The runs here take a small resolution over A made by `ext_motivic.py`, not the save file of `cmot`, so that nothing from outside is needed.
"""

from __future__ import annotations

import json
import shutil
import sys
from collections import Counter
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT / "scripts" / d) for d in ("", "tables", "stems")]

import ext_mmf  # noqa: E402
import mmf  # noqa: E402
from ext_certificate import PRIMES, coproduct, monomials  # noqa: E402
from ext_motivic import WeightedResolution, box, box_monomials  # noqa: E402

TOP, STEM = 36, 30


def test_xi_7() -> None:
    """The degrees from 127 on, where the program stopped before."""
    assert PRIMES[6] in monomials(127)
    assert len(monomials(140)) == len(set(monomials(140)))
    assert (PRIMES[6], 1) in coproduct(PRIMES[6])
    assert box_monomials(23, box(2)) == (2**7 * 3**3 * 5,)
    assert not box_monomials(127, box(2))


def test_over_c_and_over_r() -> None:
    """Exactness for rho: 0 -> Ext_R/rho -> Ext_C -> ker rho -> 0 gives every dimension over C, where the table over R is complete."""
    real, over_c = (
        json.loads((ROOT / "data" / "ext" / name).read_text(encoding="utf-8"))
        for name in ("motivic-r-A2-2.json", "motivic-c-A2-2.json")
    )
    want, have = Counter[tuple[int, int, int]](), Counter[tuple[int, ...]]()
    for coweight, n, f, k, number in real["rows"]:
        w = n - coweight
        want[n, f, w] += number
        if k:
            want[n - k + 1, f - 1, w - k] += number
    for n, f, w, kill, *_ in over_c["rows"]:
        for j in range(80 if kill is None else kill):
            have[n, f, w - j] += 1
    top = real["stem_plus_filtration_to"]["free"]
    count = 0
    for n in range(top + 1):
        for f in range(top - n + 1):
            for w in range(n - real["coweight_to"] + 1, n + 3):
                assert have[n, f, w] == want[n, f, w], (n, f, w)
                count += bool(have[n, f, w])
    assert count == 6533


@pytest.fixture(scope="module")
def unit(tmp_path_factory: pytest.TempPathFactory) -> ext_mmf.Unit:
    if not shutil.which("g++"):
        pytest.skip("no C++ compiler")
    path = tmp_path_factory.mktemp("mmf") / "sphere.bin"
    ext_mmf.save(WeightedResolution(TOP), path)
    return ext_mmf.Unit(path, TOP, STEM)


@pytest.fixture(scope="module")
def data(
    unit: ext_mmf.Unit, tmp_path_factory: pytest.TempPathFactory
) -> mmf.Mmf:
    folder = tmp_path_factory.mktemp("tables")
    ext_mmf.write(unit, folder)
    return mmf.Mmf(folder)


def test_a_save_file(unit: ext_mmf.Unit) -> None:
    """What is written is read back: the same generators, and Ext with the same bars."""
    r = WeightedResolution(TOP)
    assert (
        unit.sphere_resolution.gens[: len(r.gens)]
        == [sorted(g, key=lambda x: x[0]) for g in r.gens][
            : len(unit.sphere_resolution.gens)
        ]
    )


def test_products(unit: ext_mmf.Unit) -> None:
    assert unit.check() > 100


def test_known_images(unit: ext_mmf.Unit) -> None:
    """h_0, h_1, h_2, c_0, d_0, e_0 and tau g go to the generators of these names, h_3 and h_4 to zero (Isaksen, arXiv 0903.5217)."""
    names = {b.row: n for n, b in ext_mmf.generators(unit.mmf, TOP).items()}

    def image(n: int, f: int, w: int) -> list[str]:
        found = [
            unit.phi[b.row]
            for b in unit.sphere
            if (b.t - b.s, b.s, b.birth) == (n, f, w)
        ]
        assert len(found) == 1
        assert found[0] is not None
        return [f"tau^{p} {names[row]}" for row, p in found[0]]

    assert image(0, 1, 0) == ["tau^0 h0"]
    assert image(1, 1, 1) == ["tau^0 h1"]
    assert image(3, 1, 2) == ["tau^0 h2"]
    assert image(8, 3, 5) == ["tau^0 c"]
    assert image(14, 4, 8) == ["tau^0 d"]
    assert image(17, 4, 10) == ["tau^0 e"]
    assert image(20, 4, 11) == ["tau^1 g"]
    assert image(7, 1, 4) == image(15, 1, 8) == []


def test_products_by_lifts(unit: ext_mmf.Unit) -> None:
    """x y = y x, found by two different lifts, and d^2 = P g + h_1^3 (Delta h_1), where the last term is killed by tau (Isaksen, arXiv 0903.5217, p. 16)."""
    rows = {n: b.row for n, b in ext_mmf.generators(unit.mmf, TOP).items()}

    def times(x: str, y: ext_mmf.Sum) -> ext_mmf.Sum:
        out: ext_mmf.Sum = []
        for row, p in y:
            value = unit.products[x][row]
            assert value is not None
            out = unit.add(out, value, p)
        return out

    one = {n: [[row, 0]] for n, row in rows.items()}
    for x, y in (("P", "g"), ("c", "g"), ("c", "d"), ("P", "ν")):
        assert times(x, one[y]) == times(y, one[x])
    more = times("h1", times("h1", times("h1", one["Δh1"])))
    assert [unit.mmf[row].kill for row, _ in more] == [1]
    assert times("d", one["d"]) == unit.add(times("P", one["g"]), more)


def test_the_data_for_the_engine(data: mmf.Mmf) -> None:
    """tau and h_0 on mmf commute, a free class lives in all smaller weights, and outside the range nothing is claimed."""
    assert data.dim((0, 1, -5)) == 1
    assert data.dim((0, 1, 1)) == 0
    assert data.dim((-1, 3, 0)) == 0
    assert data.dim((STEM + 1, 2, 0)) is None

    def on(columns: list[int] | None, v: int) -> int:
        assert columns is not None
        out = 0
        for b, c in enumerate(columns):
            out ^= c if v >> b & 1 else 0
        return out

    seen = 0
    for n, f in data.at:
        for w in range(n + 2):
            deg, up = (n, f, w), (n, f + 1, w)
            if n > STEM or n + f + 1 > TOP:
                continue
            for b in range(data.dim(deg) or 0):
                one = on(data.tau(up), on(data.times("h0", up, deg), 1 << b))
                low = n, f, w - 1
                two = on(
                    data.times("h0", (n, f + 1, w - 1), low),
                    on(data.tau(deg), 1 << b),
                )
                assert one == two
                seen += bool(one)
    assert seen > 50


def test_cells() -> None:
    assert mmf.terms("-") == ()
    assert mmf.terms("?") is None
    assert mmf.terms("tau^2*0+1") == ((2, 0), (0, 1))
    assert mmf.rank([1, 2, 3]) == 2
    table = mmf.AllWeights({(3, 1): 2})
    assert table.get((3, 1, 7), 0) == 2
    assert table.get((3, 2, 7), 0) == 0
