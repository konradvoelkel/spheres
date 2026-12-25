"""Rule P on a made-up sphere; the tables of products are not in the repository.

e is in (20, 3) and t in (19, 5) is the only target, of d_2. The factor a = c0 is in (8, 3); a e is in (28, 6), a t in (27, 8).
What is only possible must never count as proved: there is a test for each such place.
"""

from __future__ import annotations

import csv
import gzip
from collections import Counter
from functools import cache
from pathlib import Path

import cofibre_transport as ct
import complex_transport as cx
import product_transport as pt
import pytest

A, E, T = (8, 3, 0), (20, 3, 0), (19, 5, 0)
AE, AT = (28, 6, 0), (27, 8, 0)
WEIGHTS = {A: 5, E: 11, T: 11, AE: 16, AT: 16}
CYCLE = ct.Verdict("survives", "B2")
OPEN = ct.Verdict("open", "-", "", "2")
type Cells = dict[ct.Gen, str]


def setting(
    tmp_path: Path,
    cells: Cells,
    out: dict[ct.Elt, ct.Verdict],
    limit: int = pt.COMPLETE,
    last_stem: int = 60,
    extra: dict[ct.Gen, int] | None = None,
) -> tuple[cx.RuleM, dict[ct.Elt, ct.Verdict]]:
    """The rule for the products by a in `cells`; what is not there is zero."""
    ext = ct.Ext()
    weights = WEIGHTS | (extra or {})
    for g, w in weights.items():
        ext.weight[g], ext.torsion[g] = w, 1
        ext.by_bidegree[g[0], g[1]].append(g)
        ext.index[g, 0] = (g[0], g[1], w), len(ext.basis[g[0], g[1], w])
        ext.basis[g[0], g[1], w].append((g, 0))
    with (tmp_path / "factors.csv").open("w", newline="") as fh:
        csv.writer(fh).writerows(
            [
                ["ring", "factor", "stem", "filtration", "weight", "class"],
                ["S", "c0", *A[:2], 5, 0],
            ]
        )
    head = ["stem", "filtration", "weight", "index"]
    with gzip.open(tmp_path / "sphere.csv.gz", "wt", newline="") as fh:
        csv.writer(fh).writerows(
            [[*head, "tau_torsion"]]
            + [[g[0], g[1], w, g[2], 1] for g, w in weights.items()]
        )
    with gzip.open(tmp_path / "products-sphere.csv.gz", "wt", newline="") as fh:
        csv.writer(fh).writerows(
            [[*head, "c0"]]
            + [
                [g[0], g[1], w, g[2], cells.get(g, "-")]
                for g, w in weights.items()
            ]
        )
    s = cx.Sphere(ext, ct.Cofibre(), ct.Maps())
    rule = object.__new__(cx.RuleM)
    rule.sphere, rule.tally, rule.checked = s, Counter(), False
    rule.spoke, rule.mortal, rule.homotopy = set(), {}, None
    rule.complexes = [pt.Products(tmp_path, s, last_stem, limit)]
    return rule, {(A, 0): CYCLE, (E, 0): OPEN} | out


def decided(rule: cx.RuleM, out: dict[ct.Elt, ct.Verdict]) -> ct.Verdict:
    rule.apply(out, 50)
    return out[E, 0]


INJECTIVE = {T: "0"}  # a t is not zero, a e is zero


def test_a_target_with_a_nonzero_product_is_excluded(tmp_path: Path) -> None:
    rule, out = setting(tmp_path, INJECTIVE, {})
    v = decided(rule, out)
    assert (v.status, v.rule) == ("survives", "P")


def test_a_zero_product_excludes_nothing(tmp_path: Path) -> None:
    rule, out = setting(tmp_path, {}, {})
    assert decided(rule, out) == OPEN


def test_an_unknown_product_is_not_zero(tmp_path: Path) -> None:
    for name, cells in {"te": {T: "0", E: "?"}, "t": {T: "?"}}.items():
        (tmp_path / name).mkdir()
        rule, out = setting(tmp_path / name, cells, {})
        assert decided(rule, out) == OPEN


@pytest.mark.parametrize("factor", [OPEN, ct.Verdict("dies", "B1!", "it dies")])
def test_a_factor_must_be_a_permanent_cycle(
    tmp_path: Path, factor: ct.Verdict
) -> None:
    rule, out = setting(tmp_path, INJECTIVE, {(A, 0): factor})
    assert decided(rule, out) == OPEN


def test_an_open_product_says_nothing(tmp_path: Path) -> None:
    """a e is not zero and whether it survives is open: a t may be its differential."""
    rule, out = setting(tmp_path, {T: "0", E: "0"}, {(AE, 0): OPEN})
    assert decided(rule, out) == OPEN


def test_a_known_differential_of_the_product_is_divided_by_a(
    tmp_path: Path,
) -> None:
    dies = ct.Verdict("dies", "B1!", "d_2(x) = 27.8.0")
    rule, out = setting(tmp_path, {T: "0", E: "0"}, {(AE, 0): dies})
    v = decided(rule, out)
    assert (v.status, v.detail) == ("dies", "d_2(x) = 19.5.0")


def test_nothing_is_concluded_beyond_the_tables(tmp_path: Path) -> None:
    """a t has stem + filtration 35."""
    for name, limit, last, status in [
        ("in", 35, 60, "survives"),
        ("degree", 34, 60, "open"),
        ("stem", 35, 27, "open"),
    ]:
        (tmp_path / name).mkdir()
        rule, out = setting(tmp_path / name, INJECTIVE, {}, limit, last)
        assert decided(rule, out).status == status


def page_three(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, may: bool, proved: bool
) -> ct.Verdict:
    """t in filtration 6 instead, for d_3; a d_2 may hit a t, or does."""
    t3, at3 = (19, 6, 0), (27, 9, 0)
    rule, out = setting(tmp_path, {t3: "0"}, {}, extra={t3: 11, at3: 16})
    out[E, 0] = ct.Verdict("open", "-", "", "3")
    monkeypatch.setattr(
        rule.sphere,
        "targets",
        cache(
            lambda deg, page: cx.span([1] if deg[:2] == at3[:2] and may else [])
        ),
    )
    monkeypatch.setattr(
        rule.sphere,
        "proved",
        cache(
            lambda deg, page: cx.span(
                [1] if deg[:2] == at3[:2] and proved else []
            )
        ),
    )
    return decided(rule, out)


def test_a_product_that_may_be_hit_excludes_nothing(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    for name, may, proved, status in [
        ("no", False, False, "survives"),
        ("may", True, False, "open"),
        ("is", True, True, "open"),
    ]:
        (tmp_path / name).mkdir()
        v = page_three(tmp_path / name, monkeypatch, may, proved)
        assert v.status == status


Y, B, AY = (12, 0, 0), (11, 2, 0), (20, 3, 0)


def test_a_multiple_of_a_cycle_and_of_a_class_that_dies(
    tmp_path: Path,
) -> None:
    """e = a y: it is a cycle with y, and d_2(e) = a d_2(y) if that is known."""
    extra = {Y: 6, B: 6}
    for name, y, status in [
        ("cycle", CYCLE, "survives"),
        ("dies", ct.Verdict("dies", "B1!", "d_2(x) = 11.2.0"), "dies"),
        ("not named", ct.Verdict("dies", "B1!", "d_2(x) is not zero"), "open"),
        ("open", OPEN, "open"),
    ]:
        (tmp_path / name).mkdir()
        rule, out = setting(
            tmp_path / name, {Y: "0", B: "0"}, {(Y, 0): y}, extra=extra
        )
        assert decided(rule, out).status == status


def test_a_differential_that_may_be_hit_is_not_a_death(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """d_2(a y) = a d_2(y) = t; if t may be zero on its page, e stays open."""
    rule, out = setting(
        tmp_path,
        {Y: "0", B: "0"},
        {(Y, 0): ct.Verdict("dies", "B1!", "d_2(x) = 11.2.0")},
        extra={Y: 6, B: 6},
    )
    monkeypatch.setattr(
        rule.sphere, "targets", cache(lambda deg, page: cx.span([1]))
    )
    monkeypatch.setattr(
        rule.sphere, "proved", cache(lambda deg, page: cx.span([]))
    )
    assert decided(rule, out).status == "open"


def test_tables_with_other_classes_are_refused(tmp_path: Path) -> None:
    rule, _ = setting(tmp_path, {}, {})
    rule.sphere.ext.weight[T] = 12
    with pytest.raises(ArithmeticError):
        pt.Products(tmp_path, rule.sphere, 60)


U = (18, 7, 0)
T_DIES = ct.Verdict("dies", "B1!", "d_2(x) = 18.7.0")


def test_a_target_is_a_permanent_cycle(tmp_path: Path) -> None:
    """Rule K: t supports a d_2, so it is no target and e is a permanent cycle."""
    rule, out = setting(
        tmp_path, {}, {(E, 0): OPEN, (T, 0): T_DIES}, extra={U: 11}
    )
    verdict = decided(rule, out)
    assert (verdict.status, verdict.rule) == ("survives", "K")


def test_a_target_that_may_be_a_cycle_stays(tmp_path: Path) -> None:
    """Rule K says nothing if t is open, or if the value of its differential may be zero on E_3."""
    rule, out = setting(
        tmp_path, {}, {(E, 0): OPEN, (T, 0): OPEN}, extra={U: 11}
    )
    assert decided(rule, out).status == "open"
    source = (
        19,
        6,
        0,
    )  # its d_2 is not known, so it may hit the target of the d_3 of t
    dies = ct.Verdict("dies", "B1!", "d_3(x) = 18.8.0")
    known = {(E, 0): OPEN, (T, 0): dies, (source, 0): OPEN}
    rule, out = setting(tmp_path, {}, known, extra={(18, 8, 0): 11, source: 11})
    rule.know(out, 40)
    assert rule.sphere.may_be_permanent((19, 5, 11), 1)
    out[source, 0] = CYCLE
    rule.know(out, 40)
    assert not rule.sphere.may_be_permanent((19, 5, 11), 1)


T2, T3 = (19, 5, 1), (19, 5, 2)


def test_a_sum_of_classes_that_die_may_be_a_target(tmp_path: Path) -> None:
    """Rule K: two classes with the same d_2 have a sum that may be a cycle, and so may a third one added to it."""
    known = {(E, 0): OPEN, (T, 0): T_DIES, (T2, 0): T_DIES}
    rule, out = setting(tmp_path, {}, known, extra={U: 11, T2: 11})
    assert decided(rule, out).status == "open"
    known[T3, 0] = ct.Verdict("dies", "B1!", "d_3(x) = 18.8.0")
    extra = {U: 11, (18, 8, 0): 11, T2: 11, T3: 11}
    rule, out = setting(tmp_path, {}, known, extra=extra)
    rule.know(out, 40)
    may = rule.sphere.may_be_permanent
    assert [may((19, 5, 11), v) for v in (0b001, 0b010, 0b100, 0b101)] == [
        False
    ] * 4
    assert may((19, 5, 11), 0b011) and may((19, 5, 11), 0b111)


def test_the_target_of_a_cycle_of_the_cofibre(tmp_path: Path) -> None:
    """Rule K, second part: i(e) is a permanent cycle and i(t) is not zero, so t is not the target."""
    source, to = (20, 3, 11), (19, 5, 11)
    for name, proved, hit, status in [
        ("proved", True, False, "survives"),
        ("only to page 14", False, False, "open"),
        ("i(t) may be hit", True, True, "open"),
    ]:
        (tmp_path / name).mkdir()
        rule, out = setting(tmp_path / name, {}, {})
        co, maps = rule.sphere.co, rule.sphere.maps
        co.basis[source], co.basis[to] = ["0"], ["0"]
        co.permanent[source].add(1)
        if proved:
            co.proved_span[source].add(1)
        if hit:
            co.unnamed[to] = 1
        maps.bottom[E], maps.bottom[T] = (source, 1), (to, 1)
        assert decided(rule, out).status == status


def test_too_many_classes_to_list_exclude_nothing(tmp_path: Path) -> None:
    extra = {(19, 5, k): 11 for k in range(1, cx.LIST + 1)}
    rule, out = setting(tmp_path, {}, {}, extra=extra)
    assert decided(rule, out).status == "open"


def test_not_a_permanent_cycle(tmp_path: Path) -> None:
    """Rule E: with one page and one value left the differential is known; with no page left something is wrong."""
    rule, out = setting(tmp_path, {}, {(E, 0): OPEN, (T, 0): CYCLE})
    rule.mortal[E, 0] = "a reason"
    verdict = decided(rule, out)
    assert (verdict.status, verdict.detail) == ("dies", "d_2(x) = 19.5.0")
    rule, out = setting(
        tmp_path, {}, {(E, 0): OPEN, (T, 0): T_DIES}, extra={U: 11}
    )
    rule.mortal[E, 0] = "a reason"
    with pytest.raises(ArithmeticError):
        decided(rule, out)


def test_a_class_that_dies_keeps_its_pages(tmp_path: Path) -> None:
    rule, out = setting(
        tmp_path, {}, {(E, 0): ct.Verdict("open", "-", "", "2,4")}
    )
    rule.mortal[E, 0] = "a reason"
    rule.finish(out)
    assert (out[E, 0].status, out[E, 0].pages) == ("dies", "2,4")
    out[E, 0] = CYCLE
    with pytest.raises(ArithmeticError):
        rule.finish(out)


@pytest.mark.parametrize(
    ("detail", "want"),
    [
        ("i(x) supports d_2 of the cofibre, so some d_r with r <= 2", True),
        ("i(x) supports d_2 of the cofibre, d_2 and no shorter", True),
        ("d_2(x) is not zero", True),
        ("d_2(x) = 19.5.0", False),  # nothing to add
        ("nu times it would not be zero in the cofibre", False),
    ],
)
def test_a_known_death_gets_its_target(
    tmp_path: Path, detail: str, want: bool
) -> None:
    dies = ct.Verdict("dies", "C", detail)
    rule, out = setting(tmp_path, {}, {(E, 0): dies, (T, 0): CYCLE})
    assert rule.apply(out, 50) == want
    if want:
        assert (out[E, 0].detail, out[E, 0].rule) == ("d_2(x) = 19.5.0", "C+K")
        # what rule C says about the classical class stays
        rule.sphere.ext.torsion[E] = None
        assert ct.classical_verdict(rule.sphere.ext, E, 0, out[E, 0]) == "dies"
        assert not rule.apply(out, 50)
    else:
        assert out[E, 0] == dies


def test_a_known_death_with_two_pages_or_two_targets_stays(
    tmp_path: Path,
) -> None:
    long = (19, 7, 0)
    old = ct.Verdict("dies", "B1", "so some d_r with r <= 4")
    known: dict[ct.Elt, ct.Verdict] = {(E, 0): old, (T, 0): CYCLE}
    rule, out = setting(
        tmp_path, {}, known | {(long, 0): CYCLE}, extra={long: 11}
    )
    assert not rule.apply(out, 50) and out[E, 0] == old
    # a product excludes the target of d_2, so it is the d_4
    rule, out = setting(
        tmp_path, INJECTIVE, known | {(long, 0): CYCLE}, extra={long: 11}
    )
    rule.apply(out, 50)
    assert out[E, 0].detail == "d_4(x) = 19.7.0"
    # two classes at the place of the target
    other = (19, 5, 1)
    rule, out = setting(
        tmp_path, {}, known | {(other, 0): CYCLE}, extra={other: 11}
    )
    assert not rule.apply(out, 50) and out[E, 0] == old


def test_a_known_death_without_a_target_is_an_error(tmp_path: Path) -> None:
    old = ct.Verdict("dies", "B1", "so some d_r with r <= 2")
    rule, out = setting(tmp_path, INJECTIVE, {(E, 0): old, (T, 0): CYCLE})
    with pytest.raises(ArithmeticError):
        rule.apply(out, 50)


def test_a_differential_is_linear_over_tau(tmp_path: Path) -> None:
    """d_2(e) = t is known, so d_2(tau e) = tau t, without a table of products by tau; a multiple outside the range is not made."""
    rule, out = setting(tmp_path, {}, {})
    s = rule.sphere
    for g in (E, T):
        s.ext.torsion[g] = 2
        deg = g[0], g[1], WEIGHTS[g] - 1
        s.ext.index[g, 1] = deg, 0
        s.ext.basis[deg].append((g, 1))
    products = rule.complexes[0]
    assert isinstance(products, pt.Products)
    out[E, 0] = ct.Verdict("dies", "B1!", "d_2(x) = 19.5.0")
    out[E, 1] = OPEN
    out[T, 0], out[T, 1] = CYCLE, OPEN
    rule.know(out, 50)
    assert products.study((E, 1), [2]) == {2: {1}}
    assert products.permanent((19, 5, 10), 1)
    del out[T, 1]
    rule.know(out, 50)
    assert (19, 5, 10) not in products.cycles
    products.listed = {(19, 5, 10)}
    rule.know(out, 50)
    assert products.permanent((19, 5, 10), 1)
