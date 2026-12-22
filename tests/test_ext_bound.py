"""E103: the number of classes on the E_2 page bounds the 2-primary part of a stable stem (SPEC §13.38)."""

from __future__ import annotations

from collections import Counter

import pytest
from atlas import checks_ext
from atlas import terms as T
from conftest import real_atlas, real_plain

STEMS = {1: 1, 2: 1, 3: 3, 4: 0, 5: 0, 6: 1, 7: 4, 8: 2, 14: 5, 15: 9, 40: 13}


@pytest.mark.parametrize(("stem", "n"), STEMS.items())
def test_classes_in_a_classical_stem(stem: int, n: int) -> None:
    assert checks_ext.classes_in("classical-2", stem) == n


def test_classes_over_c_by_weight() -> None:
    # stem 3: h2, h0 h2 in the weights <= 2, h0^2 h2 = tau h1^3 in <= 2, h1^3 in weight 3
    assert [
        checks_ext.classes_in("motivic-c-2", 3, w) for w in (4, 3, 2, -3)
    ] == [0, 1, 3, 3]
    # stem 4: h1^4 is killed by tau, so it lives in weight 4 only
    assert [checks_ext.classes_in("motivic-c-2", 4, w) for w in (5, 4, 3)] == [
        0,
        1,
        0,
    ]


def test_nothing_is_claimed_where_the_table_is_incomplete() -> None:
    assert checks_ext.classes_in("classical-2", 0) is None
    assert checks_ext.classes_in("classical-2", 41) is None
    assert checks_ext.classes_in("motivic-c-2", 31, 3) is None


def test_the_large_table_sharpens_the_bound() -> None:
    # classically d_2 counts: stem 14 has 5 classes, 4 after d_2(h_4) = h_0 h_3^2
    assert checks_ext.large_bound(14) == 4
    assert checks_ext.large_bound(0) is None
    assert checks_ext.large_bound(10**6) is None
    for stem in range(1, 31):
        for w in range(-2, stem + 2):
            assert checks_ext.large_bound(stem, w) == checks_ext.classes_in(
                "motivic-c-2", stem, w
            )


def test_two_length() -> None:
    assert checks_ext.two_length(T.NF(torsion=(2, 3, 8))) == 4
    assert checks_ext.two_length(T.NF()) == 0
    assert checks_ext.two_length(T.NF(rank=1)) is None
    assert checks_ext.two_length(T.NF(unknown=True)) is None


def test_the_atlas_against_the_bound(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """The check really compares: the values it reaches are counted, and with one class less it finds the stems that
    fill their bound."""
    A, plain = real_atlas(), real_plain()
    assert list(checks_ext.check_ext_bound(A, plain)) == []
    real = checks_ext.large_bound
    seen: Counter[str] = Counter()

    def one_less(stem: int, weight: int | None = None) -> int | None:
        n = real(stem, weight)
        if n is not None:
            seen["classical" if weight is None else "C"] += 1
        return None if n is None else n - 1

    monkeypatch.setattr(checks_ext, "large_bound", one_less)
    found = list(checks_ext.check_ext_bound(A, plain))
    assert {f.code for f in found} == {"E103"}
    assert seen["classical"] >= 80
    assert seen["C"] >= 80
