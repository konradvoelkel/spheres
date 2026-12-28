"""The rules of `spectra_engine.py` on made-up spectra small enough to see the answer.

Weights are 0. A degree is given as (stem, filtration); a differential d_r goes from (n, f) to (n - 1, f + r).
"""

from __future__ import annotations

from collections import Counter, defaultdict
from collections.abc import Callable, Sequence
from dataclasses import replace
from functools import partial

import pytest
import spectra_blind_test as bt
from cofibre_transport import Space
from spectra_engine import (
    INF,
    Deg,
    Engine,
    Map,
    Pairing,
    Spectrum,
    Table,
    Triangle,
    added,
    moved,
)
from spectra_replay import Replay


def at(n: int, f: int, w: int = 0) -> Deg:
    return n, f, w


def spectrum(en: Engine, name: str, dims: dict[Deg, int]) -> Spectrum:
    return en.spectrum(name, lambda deg: dims.get(deg, 0))


def table(
    name: str,
    dims: dict[Deg, int],
    rows: dict[Deg, list[tuple[int, int, int, int]]],
    last: int = 99,
) -> Table:
    t = Table(name)
    t.dims, t.last = dims, last
    t.rows.update(rows)
    return t


def matrix(
    columns: dict[Deg, Sequence[int]],
) -> Callable[[Deg], Sequence[int] | None]:
    return columns.get


def lines(en: Engine, *of: tuple[Spectrum, dict[Deg, int]]) -> set[str]:
    out: dict[tuple[str, int, int], list[Deg]] = {}
    for sp, dims in of:
        for deg in sorted(dims):
            out.setdefault((sp.name, deg[0], deg[2]), []).append(deg)
    en.run(out)
    replay = Replay(en, list(en.facts))
    saved = {n: (dict(s.states), dict(s.hits)) for n, s in en.spectra.items()}
    disputes = list(en.disputes)
    for f in replay.facts:
        assert replay.check(f) == "", f
    for n, (states, hits) in saved.items():
        en.spectra[n].states = states
        en.spectra[n].spans = defaultdict(dict)
        en.spectra[n].hits.clear()
        en.spectra[n].hits.update(hits)
        en.spectra[n].highs.clear()
    en.disputes[:] = disputes
    return {f.rule for f in replay.facts}


def look_up(
    what: dict[tuple[str, Deg, int], tuple[int, int]],
    name: str,
    deg: Deg,
    x: int,
) -> tuple[int, int]:
    return what.get((name, deg, x), (2, INF))


def up_to(k: int, space: Space, deg: Deg) -> tuple[int, Space]:
    """The map is known up to the space of dimension k at X, and exactly elsewhere."""
    return k if deg == X else 0, space


X, Y, Z = at(10, 2), at(9, 4), at(9, 5)  # d_2 and d_3 of X


def test_sets_of_vectors() -> None:
    assert moved(0b0011, 2) == 0b1100
    assert added(0b0011, 0b0101) == 0b1111
    assert added(0b0010, 0b0100) == 0b1000


def test_without_a_target_a_class_is_a_permanent_cycle() -> None:
    en = Engine()
    s = spectrum(en, "S", dims := {X: 1})
    lines(en, (s, dims))
    assert s.state(X, 1).life == INF


def test_nothing_known_is_not_zero() -> None:
    en = Engine()
    s = spectrum(en, "S", dims := {X: 1, Y: 1})
    lines(en, (s, dims))
    state = s.state(X, 1)
    assert (state.life, state.end) == (2, INF)
    assert s.high(Y, 3) == 0b11
    assert not s.low(Y, 3).rows


def one_map(
    dims: dict[Deg, int],
    to: dict[Deg, int],
    rows: dict[Deg, list[tuple[int, int, int, int]]],
    columns: dict[Deg, Sequence[int]],
    last: int = 99,
) -> tuple[Engine, Spectrum]:
    en = Engine()
    s = spectrum(en, "S", dims)
    en.add(Map("i", s, table("T", to, rows, last), (0, 0, 0), matrix(columns)))
    lines(en, (s, dims))
    return en, s


def test_pull_names_a_differential_and_its_target_is_hit() -> None:
    """i(x) supports a d_2 with value i(y)."""
    dims = {X: 1, Y: 1}
    _, s = one_map(
        dims,
        dims,
        {X: [(1, 2, 1, INF)], Y: [(1, 0, 0, INF)]},
        {X: [1], Y: [1]},
    )
    state = s.state(X, 1)
    assert (state.life, state.end, state.cells[2][0]) == (2, 2, 0b10)
    assert 1 in s.low(Y, 3) and 1 not in s.low(Y, 2)
    assert s.state(Y, 1).life == INF


def test_pull_allows_the_kernel() -> None:
    """i(x) is a permanent cycle, i(y) = 0: nothing follows for d_2; d_3 is excluded, as i(z) is not zero."""
    dims = {X: 1, Y: 1, Z: 1}
    rows = {d: [(1, 0, 0, INF)] for d in (X, Z)}
    _, s = one_map(dims, {X: 1, Z: 1}, rows, {X: [1], Y: [], Z: [1]})
    state = s.state(X, 1)
    assert state.life == 2 and 2 not in state.cells
    assert state.cells[3][0] == 1


@pytest.mark.parametrize("through", [2, INF])
def test_a_table_speaks_only_as_far_as_it_goes(through: int) -> None:
    dims = {X: 1, Z: 1}
    rows = {X: [(1, 0, 0, through)], Z: [(1, 0, 0, INF)]}
    _, s = one_map(dims, dims, rows, {X: [1], Z: [1]})
    assert (s.state(X, 1).life == INF) == (through == INF)


def test_beyond_the_table_nothing_is_said() -> None:
    dims = {X: 1, Y: 1}
    rows = {X: [(1, 0, 0, INF)], Y: [(1, 0, 0, INF)]}
    _, s = one_map(dims, dims, rows, {X: [1], Y: [1]}, last=9)
    assert s.state(X, 1).life == 2


def test_a_value_that_shorter_differentials_may_hit_is_not_a_death() -> None:
    """In T a d_2 from elsewhere hits t, and d_3(i x) = t: that is zero on E_3."""
    other = at(10, 3)
    dims = {X: 1, Z: 1}
    rows = {
        X: [(1, 3, 1, INF)],
        other: [(1, 2, 1, INF)],
        Z: [(1, 0, 0, INF)],
    }
    _, s = one_map(dims, {**dims, other: 1}, rows, {X: [1], Z: [1]})
    assert s.state(X, 1).end == INF


def pushed(
    rows: dict[Deg, list[tuple[int, int, int, int]]],
    p: dict[Deg, Sequence[int]],
    dims: dict[Deg, int],
    over: dict[Deg, int],
) -> tuple[Engine, Spectrum]:
    en = Engine()
    s = spectrum(en, "S", dims)
    en.add(Map("p", table("T", over, rows), s, (0, 0, 0), matrix(p)))
    lines(en, (s, dims))
    return en, s


def test_push_from_a_lift() -> None:
    dims = {X: 1, Y: 1}
    _, s = pushed({X: [(1, 2, 1, INF)]}, {X: [1], Y: [1]}, dims, dims)
    assert s.state(X, 1).cells[2][0] == 0b10 and s.state(X, 1).end == 2
    _, s = pushed({X: [(1, 0, 0, INF)]}, {X: [1], Y: [1]}, dims, dims)
    assert s.state(X, 1).life == INF


def test_push_of_a_class_that_goes_to_zero_gives_a_hit() -> None:
    """d_3(z) = t with p(z) = 0 and p(t) = y: a shorter differential of S hits y."""
    dims = {at(10, 3): 1, Z: 1}
    _, s = pushed({X: [(1, 3, 1, INF)]}, {X: [0], Z: [1]}, dims, {X: 1, Z: 1})
    assert 1 in s.low(Z, 3)


def test_a_product_needs_a_permanent_cycle() -> None:
    """d_2 on x and a x: known only if a is a permanent cycle."""
    for good in (True, False):
        a = at(3, 1)
        dims = {a: 1, at(2, 3): 0 if good else 1, X: 1, Y: 1}
        high = {at(13, 3): 1, at(12, 5): 1}
        en = Engine()
        s = spectrum(en, "S", dims | high)
        columns = matrix({X: [1], Y: [1]})
        en.add(Map("a", s, s, (3, 1, 0), columns, by=(s, a, 1)))
        t = table("T", {X: 1, Y: 1}, {X: [(1, 2, 1, INF)], Y: [(1, 0, 0, INF)]})
        en.add(Map("i", s, t, (0, 0, 0), columns))
        lines(en, (s, dims | high))
        assert (s.state(at(13, 3), 1).end == 2) == good


def given(en: Engine, what: dict[tuple[Deg, int], tuple[int, int]]) -> None:
    def say(_: str, deg: Deg, x: int) -> tuple[int, int]:
        return what.get((deg, x), (2, INF))

    en.given = say


def test_sum_of_two_with_the_same_value_lives_longer() -> None:
    dims = {X: 2, Y: 1, Z: 1}
    rows = {X: [(1, 2, 1, INF), (2, 2, 1, INF)], Y: [(1, 0, 0, INF)]}
    _, s = one_map(dims, {X: 2, Y: 1}, rows, {X: [1, 2], Y: [1], Z: []})
    # in T the sum has d_2 = 0 and rows say nothing else about it
    assert s.state(X, 1).end == s.state(X, 2).end == 2
    assert s.state(X, 3).life == 3


def test_sum_rule_alone() -> None:
    en = Engine()
    s = spectrum(en, "S", {X: 2, Y: 1, Z: 1})
    given(en, {(X, 1): (2, 2), (X, 2): (3, INF)})
    lines(en, (s, {X: 2, Y: 1, Z: 1}))
    assert s.state(X, 1).cells[2][0] == 0b10
    assert s.state(X, 3).end == 2 and s.state(X, 3).cells[2][0] == 0b10
    assert s.state(X, 2).life == 3


def test_a_value_is_a_cycle() -> None:
    """y dies itself, so d_2(x) = 0."""
    en = Engine()
    v = at(8, 7)
    s = spectrum(en, "S", dims := {X: 1, Y: 1, v: 1})
    given(en, {(Y, 1): (2, 3)})
    lines(en, (s, dims))
    assert s.state(X, 1).life == INF


def test_the_last_page_that_is_left() -> None:
    en = Engine()
    s = spectrum(en, "S", dims := {X: 1, Y: 1, Z: 1})
    given(en, {(X, 1): (3, 4)})
    lines(en, (s, dims))
    assert s.state(X, 1).end == 3 and s.state(X, 1).cells[3][0] == 0b10
    assert 1 in s.low(Z, 4)


def test_two_pages_left_say_only_that_it_dies() -> None:
    en = Engine()
    s = spectrum(en, "S", dims := {X: 1, Y: 1, Z: 1})
    given(en, {(X, 1): (2, 3)})
    lines(en, (s, dims))
    state = s.state(X, 1)
    assert (state.life, state.end) == (2, 3) and not state.cells
    assert not s.low(Y, 9).rows


@pytest.mark.parametrize("said", [(INF, 3), (2, 3)])
def test_contradictions_are_kept(said: tuple[int, int]) -> None:
    """It survives and dies; or it dies and there is nothing to hit."""
    en = Engine()
    dims = {X: 1, Y: 1} if said[0] == INF else {X: 1}
    s = spectrum(en, "S", dims)
    given(en, {(X, 1): said})
    lines(en, (s, dims))
    assert len(en.disputes) == 1


def test_a_known_zero_hits_nothing() -> None:
    """The only source of a d_2 into z survives to E_3, so nothing hits z before E_3."""
    source = at(10, 3)
    en = Engine()
    s = spectrum(en, "S", dims := {source: 1, Z: 1, X: 1})
    given(en, {(source, 1): (3, INF)})
    lines(en, (s, dims))
    assert s.high(Z, 3) == 1
    assert s.high(Z, 4) == 0b11  # d_3 of x


def tau_setting(
    crossing: bool,
) -> tuple[Engine, Spectrum]:
    """d_2(x) = y, tau y = 0, y = p(z), d_2(z) = i(w): so d_3(tau x) = w. With `crossing`, i has a kernel at w."""
    x, y, z = at(20, 2, 5), at(19, 4, 5), at(20, 3, 4)
    tx, w = at(20, 2, 4), at(19, 5, 4)
    n = 1 + crossing
    dims = {x: 1, y: 1, tx: 1, w: n}
    en = Engine()
    s = spectrum(en, "S", dims)
    t = table(
        "T",
        {x: 1, y: 1, z: 1, w: 1},
        {
            x: [(1, 2, 1, INF)],
            z: [(1, 2, 1, INF)],
            y: [(1, 0, 0, INF)],
            w: [(1, 0, 0, INF)],
        },
    )
    columns: dict[Deg, Sequence[int]] = {x: [1]}
    tau = en.add(Map("tau", s, s, (0, 0, -1), matrix(columns)))
    i = en.add(
        Map("i", s, t, (0, 0, 0), matrix({x: [1], y: [1], w: [1, 0][:n]}))
    )
    p = en.add(Map("p", t, s, (-1, 1, 1), matrix({z: [1]})))
    en.triangles.append(Triangle(tau, i, p))
    lines(en, (s, dims))
    return en, s


def test_the_triangle() -> None:
    en, s = tau_setting(False)
    state = s.state(at(20, 2, 4), 1)
    assert (state.life, state.end) == (3, 3)
    assert state.cells[3][0] == 0b10
    assert any(f.kind == "exact" for f in en.facts) or not en.on


def test_the_triangle_with_a_kernel_says_nothing() -> None:
    _, s = tau_setting(True)
    state = s.state(at(20, 2, 4), 1)
    assert (state.life, state.end) == (3, INF)  # nothing to hit for d_2


def test_the_pairing() -> None:
    """a x with a not a permanent cycle, but j(a) and a class over x are."""
    a, x, ax = at(3, 1), at(10, 2), at(13, 3)
    dims = {a: 1, at(2, 3): 1, x: 1, at(9, 4): 1, ax: 1, at(12, 5): 1}
    for lives in (True, False):
        en = Engine()
        s = spectrum(en, "S", dims)
        over = at(12, 2)  # q lowers the stem by 2
        m_dims = {a: 1, over: 1, at(11, 4): 1}
        m = spectrum(en, "M", m_dims)
        f = Map("a", s, s, (3, 1, 0), matrix({x: [1]}), by=(s, a, 1))
        en.add(f)
        en.factors["a"] = f, a, 1
        j = Map("j", s, m, (0, 0, 0), matrix({a: [1]}))
        q = Map("q", m, s, (-2, 0, 0), matrix({over: [1]}))
        en.pairings.append(Pairing(j, q))
        what = {("M", a, 1): (INF, INF), ("S", a, 1): (2, 2)}
        if lives:
            what["M", over, 1] = INF, INF
        en.given = partial(look_up, what)
        lines(en, (s, dims), (m, m_dims))
        assert (s.state(ax, 1).life == INF) == lives


def test_a_map_known_up_to_a_space_excludes_only_what_is_never_possible() -> (
    None
):
    space = Space()
    space.add(2)
    rows = {X: [(1, 2, 1, INF), (2, 0, 0, INF)], Y: [(1, 0, 0, INF)]}
    for loose, dies in ((0, True), (1, True)):
        en = Engine()
        s = spectrum(en, "S", dims := {X: 1, Y: 1})
        t = table("T", {X: 2, Y: 1}, rows)
        en.add(
            Map(
                "rho",
                s,
                t,
                (0, 0, 0),
                matrix({X: [1], Y: [1]}),
                loose=partial(up_to, loose, space),
            )
        )
        lines(en, (s, dims))
        # both 1 and 1 + 2 have d_2 = y
        assert (s.state(X, 1).end == 2) == dies
    rows = {X: [(1, 2, 1, INF), (2, 2, 1, INF)], Y: [(1, 0, 0, INF)]}
    en = Engine()
    s = spectrum(en, "S", dims)
    en.add(
        Map(
            "rho",
            s,
            table("T", {X: 2, Y: 1}, rows),
            (0, 0, 0),
            matrix({X: [1], Y: [1]}),
            loose=partial(up_to, 1, space),
        )
    )
    lines(en, (s, dims))
    assert s.state(X, 1).end == INF  # 1 has a d_2, 1 + 2 has none


def test_replay_finds_a_premise_that_is_missing() -> None:
    en = Engine()
    s = spectrum(en, "S", {X: 1, Y: 1, Z: 1})
    given(en, {(X, 1): (3, 4)})
    en.run({("S", 10, 0): [X], ("S", 9, 0): [Y, Z]})
    facts = list(en.facts)
    assert s.state(X, 1).end == 3
    replay = Replay(en, facts)
    k = next(k for k, f in enumerate(facts) if f.kind == "cell")
    f = facts[k]
    assert replay.check(f) == "" and f.premises
    for lost in f.premises:
        rest = tuple(p for p in f.premises if p != lost)
        bad = replace(f, premises=rest)
        assert replay.check(bad) == "does not follow"


def test_blind_comparison_counts_every_page() -> None:
    class Print(bt.ByPage):
        def __init__(self) -> None:
            deg = 10, 2, 0
            self.dim = Counter({deg: 1})
            one = {deg: {("E3", "y", 0)}}
            self.sets = one, one

    deg = 10, 2, 0
    for life, end, bad in (
        (3, 3, 0),
        (2, INF, 0),
        (4, INF, 5),
        (INF, INF, 5),
        (2, 2, 1),
    ):
        found = bt.compare({deg: [(life, end)]}, Print(), 20)
        wrong = found["violations"]
        assert isinstance(wrong, list)
        assert bool(wrong) == bool(bad), (life, end, wrong)


# One rule at a time, on facts that are given


def tell(
    sp: Spectrum,
    deg: Deg,
    x: int,
    *,
    life: int = 2,
    end: int = INF,
    cells: dict[int, set[int]] | None = None,
) -> None:
    en = sp.engine
    en.begin("axiom", sp.name, deg, x)
    en.set_life(sp, deg, x, life)
    en.set_end(sp, deg, x, end)
    for r, vectors in (cells or {}).items():
        en.set_cell(sp, deg, x, r, sum(1 << v for v in vectors))


def cell(sp: Spectrum, deg: Deg, x: int, r: int) -> set[int]:
    mask = sp.cell(deg, x, r)
    return {v for v in range(mask.bit_length()) if mask >> v & 1}


def test_a_death_is_not_pulled_along_a_product_with_an_open_class() -> None:
    a, ax = at(3, 1), at(13, 3)
    for good in (True, False):
        en = Engine()
        s = spectrum(
            en, "S", {a: 1, at(2, 3): 1, X: 1, Y: 1, ax: 1, at(12, 5): 1}
        )
        f = en.add(Map("a", s, s, (3, 1, 0), matrix({X: [1]}), by=(s, a, 1)))
        tell(s, ax, 1, end=2)
        if good:
            tell(s, a, 1, life=INF)
        en.pull(f, X, 1)
        assert (s.state(X, 1).end == 2) == good


def test_push_of_a_class_that_goes_to_zero_needs_one_value() -> None:
    for vectors, hit in (({1}, True), ({1, 2}, False), ({0, 1}, False)):
        en = Engine()
        s = spectrum(en, "S", {Y: 2})
        m = spectrum(en, "M", {X: 1, Y: 2})
        p = en.add(Map("p", m, s, (0, 0, 0), matrix({X: [0], Y: [1, 2]})))
        tell(m, X, 1, cells={2: vectors})
        en.push(p, X, 1)
        assert (1 in s.low(Y, INF)) == hit


def test_push_adds_what_may_be_hit() -> None:
    """The value of a d_3 pushed forward is one representative; an open d_2 may hit the rest."""
    x, top = at(10, 3), at(9, 6)
    for other in (0, 1):
        en = Engine()
        s = spectrum(en, "S", {x: 1, at(10, 4): other, top: 2})
        m = spectrum(en, "M", {x: 1, top: 1})
        p = en.add(Map("p", m, s, (0, 0, 0), matrix({x: [1], top: [1]})))
        tell(m, x, 1, life=3, cells={3: {1}})
        en.push(p, x, 1)
        assert cell(s, x, 1, 3) == ({0, 1, 2, 3} if other else {1})


def test_a_sum_lives_as_long_as_both() -> None:
    en = Engine()
    s = spectrum(en, "S", {X: 2, Y: 1, Z: 1, at(9, 6): 1})
    tell(s, X, 1, life=3)
    tell(s, X, 2, life=4)
    en.sum(s, X, 1, 2)
    assert s.state(X, 3).life == 3


def test_a_sum_with_an_open_class_is_open() -> None:
    en = Engine()
    s = spectrum(en, "S", {X: 2, Y: 2})
    tell(s, X, 1, end=2)
    en.sum(s, X, 1, 2)
    assert s.state(X, 3).end == INF
    en = Engine()
    s = spectrum(en, "S", {X: 2, Y: 2})
    tell(s, X, 1, cells={2: {1}})
    en.sum(s, X, 1, 2)
    assert cell(s, X, 3, 2) == {0, 1, 2, 3}


def test_a_sum_with_a_class_that_lives_longer_has_the_same_value() -> None:
    en = Engine()
    s = spectrum(en, "S", {X: 2, Y: 2, Z: 1})
    tell(s, X, 1, cells={2: {1}})
    tell(s, X, 2, life=3)
    en.sum(s, X, 1, 2)
    assert cell(s, X, 3, 2) == {1}


def test_the_values_are_a_coset_of_what_is_hit() -> None:
    en = Engine()
    s = spectrum(en, "S", {X: 1, Z: 2, at(10, 3): 2})
    en.begin("axiom")
    en.set_hit(s, Z, 2, 3)
    tell(s, X, 1, life=3, cells={3: {1, 2, 3}})
    en.square(s, X, 1)
    assert cell(s, X, 1, 3) == {1, 3}


def test_a_value_known_up_to_two_hits_nothing() -> None:
    for hit in (False, True):
        en = Engine()
        s = spectrum(en, "S", {X: 1, Z: 2, at(10, 3): 2})
        if hit:
            en.begin("axiom")
            en.set_hit(s, Z, 2, 3)
        tell(s, X, 1, life=3, cells={3: {1, 3}})
        en.target_rule(s, X, 1)
        assert (1 in s.low(Z, 4)) == (3 in s.low(Z, 4)) == hit
        assert 1 not in s.low(Z, 3)


def test_what_is_hit_is_a_permanent_cycle() -> None:
    en = Engine()
    s = spectrum(en, "S", {X: 1, at(9, 4): 1})
    en.begin("axiom")
    en.set_hit(s, X, 1, 3)
    en.cycles(s, X, 1)
    assert s.state(X, 1).life == INF


@pytest.mark.parametrize("other", [0, 1])
def test_one_value_is_exact_only_if_nothing_may_hit_it(other: int) -> None:
    en = Engine()
    s = spectrum(en, "S", {X: 1, Z: 2, at(10, 3): other})
    tau = en.add(Map("tau", s, s, (0, 0, -1), matrix({})))
    tell(s, X, 1, life=3, cells={3: {1}})
    assert bool(list(en.exact(tau, X, 1))) == (not other)


def test_two_exact_values_differ_by_what_may_be_hit() -> None:
    for other in (0, 1):
        en = Engine()
        s = spectrum(en, "S", {X: 1, Z: 2, at(10, 3): other})
        en.begin("axiom")
        en.set_exact(s, X, 1, 3, 1)
        en.set_exact(s, X, 1, 3, 2)
        assert len(en.disputes) == 1 - other


def test_beyond_the_known_groups_everything_may_be_hit() -> None:
    en = Engine()
    s = en.spectrum("S", lambda d: None if d[0] > 9 else int(d == Y))
    assert s.high(Y, 2) == 1
    assert s.high(Y, 3) == 0b11


def test_what_a_table_may_hit() -> None:
    dims = {X: 1, Y: 1, Z: 1, at(9, 6): 1}
    t = table("T", dims, {X: [(1, 0, 0, 3)]})
    for y, r, known in ((Y, 3, True), (Z, 4, True), (at(9, 6), 5, False)):
        assert (t.high(y, r) is not None) == known
    assert table("T", dims, {}).high(Y, 3) is None


@pytest.mark.parametrize(("ja", "life"), [(INF, INF), (2, 2)])
def test_the_pairing_needs_both(ja: int, life: int) -> None:
    a, x, ax, over = at(3, 1), at(10, 2), at(13, 3), at(12, 2)
    en = Engine()
    s = spectrum(en, "S", {a: 1, x: 1, ax: 1, at(12, 5): 1})
    m = spectrum(en, "M", {a: 1, at(2, 3): 1, over: 1, at(11, 4): 1})
    f = Map("a", s, s, (3, 1, 0), matrix({x: [1]}), by=(s, a, 1))
    en.factors["a"] = f, a, 1
    en.pairings.append(
        Pairing(
            Map("j", s, m, (0, 0, 0), matrix({a: [1]})),
            Map("q", m, s, (-2, 0, 0), matrix({over: [1]})),
        )
    )
    tell(m, a, 1, life=ja)
    tell(m, over, 1, life=INF)
    en.pairing(0, "a", x, 1, swap=False)
    assert s.state(ax, 1).life == life


def test_the_pairing_names_a_differential() -> None:
    """d_2(z) = v gives d_2(a x) = a q(v)."""
    a, x, ax, over, v = at(3, 1), X, at(13, 3), at(12, 2), at(11, 4)
    en = Engine()
    s = spectrum(en, "S", {a: 1, x: 1, Y: 1, ax: 1, at(12, 5): 2})
    m = spectrum(en, "M", {a: 1, over: 1, v: 1})
    f = Map("a", s, s, (3, 1, 0), matrix({x: [1], Y: [2]}), by=(s, a, 1))
    en.factors["a"] = f, a, 1
    en.pairings.append(
        Pairing(
            Map("j", s, m, (0, 0, 0), matrix({a: [1]})),
            Map("q", m, s, (-2, 0, 0), matrix({over: [1], v: [1]})),
        )
    )
    tell(m, a, 1, life=INF)
    tell(m, over, 1, cells={2: {1}})
    en.pairing(0, "a", x, 1, swap=False)
    assert cell(s, ax, 1, 2) == {2}


def test_an_argument_from_outside_is_asked_until_nothing_is_new() -> None:
    en = Engine()
    s = spectrum(en, "S", dims := {X: 1, Y: 1})

    def argument() -> None:
        en.begin("outside", "made up", X, 1)
        en.set_end(s, X, 1, 14)

    en.outside.append(argument)
    lines(en, (s, dims))
    assert (s.state(X, 1).life, s.state(X, 1).end) == (2, 2)


# Cofibre sequences: A -f-> B -g-> C -p-> A

type Sizes = dict[Deg, int]
type Matrices = dict[Deg, Sequence[int]]


def sequence(
    h: Deg,
    sizes: tuple[Sizes, Sizes],
    matrices: tuple[Matrices, Matrices, Matrices],
) -> tuple[Engine, Spectrum, Spectrum, Triangle]:
    """S -h-> S -j-> M -q-> S for a class h of filtration 1."""
    en = Engine()
    s, m = spectrum(en, "S", sizes[0]), spectrum(en, "M", sizes[1])
    f = en.add(Map("h", s, s, h, matrix(matrices[0])))
    j = en.add(Map("j", s, m, (0, 0, 0), matrix(matrices[1])))
    q = en.add(Map("q", m, s, (-h[0] - 1, 0, 0), matrix(matrices[2])))
    t = Triangle(f, j, q)
    en.cofibres += t.turned()
    return en, s, m, t


def h2h5() -> tuple[Engine, Spectrum, Spectrum, Triangle]:
    """Lin, Wang, Xu, Example 6.7: d_2(h5) = h0 h4^2, nu h0 h4^2 = h0 p, seen as a d_2 in the cofibre of nu."""
    x, v, hx, w, z = at(31, 1), at(30, 3), at(34, 2), at(33, 5), at(34, 3)
    return sequence(
        (3, 1, 0),
        ({x: 1, v: 1, hx: 1, w: 1}, {z: 1, w: 1}),
        ({x: [1]}, {w: [1]}, {z: [1]}),
    )


def test_leibniz_h2h5() -> None:
    en, s, m, t = h2h5()
    tell(s, at(31, 1), 1, life=2, end=2, cells={2: {1}})
    tell(m, at(34, 3), 1, life=2, end=2, cells={2: {1}})
    en.leibniz(t, at(31, 1), 1)
    assert cell(s, at(34, 2), 1, 3) == {1}  # d_3(h2 h5) = h0 p


def test_leibniz_read_backwards() -> None:
    """The same with d_3(h2 h5) given: the differential in the cofibre follows; and with neither, nothing."""
    for known in (True, False):
        en, s, m, t = h2h5()
        tell(s, at(31, 1), 1, life=2, end=2, cells={2: {1}})
        if known:
            tell(s, at(34, 2), 1, life=3, end=3, cells={3: {1}})
        en.leibniz(t, at(31, 1), 1)
        assert cell(m, at(34, 3), 1, 2) == ({1} if known else {0, 1})


def test_leibniz_refuses_a_value() -> None:
    """If h2 h5 were a permanent cycle, h0 h4^2 could not be d_2(h5) with this differential in the cofibre."""
    for dies in (True, False):
        en, s, m, t = h2h5()
        tell(s, at(34, 2), 1, life=INF)
        if dies:
            tell(m, at(34, 3), 1, life=2, end=2, cells={2: {1}})
        en.leibniz(t, at(31, 1), 1)
        assert cell(s, at(31, 1), 1, 2) == ({0} if dies else {0, 1})


def h0h4(crossing: bool) -> tuple[Engine, Spectrum, Spectrum, Triangle]:
    """Lin, Wang, Xu, Example 6.8: d_2(h4) = h0 h3^2, and 2 [h0 h3^2] = 0 for one choice only, as h0 d0 is not zero."""
    x, v, hx, d0, w, z = (
        *(at(15, 1), at(14, 3), at(15, 2), at(14, 4), at(14, 5)),
        at(15, 3),
    )
    # h0 d0 goes to 0 in the cofibre of 2; without d0 it would be a class there
    below = {} if crossing else {w: 1}
    return sequence(
        (0, 1, 0),
        (
            {x: 1, v: 1, hx: 1, w: 1} | ({d0: 1} if crossing else {}),
            {z: 1, **below},
        ),
        (
            {x: [1], v: [0], d0: [1]},
            {v: [1], w: [0] if crossing else [1]},
            {z: [1]},
        ),
    )


@pytest.mark.parametrize("crossing", [True, False])
def test_leibniz_with_a_crossing_does_not_give_zero(crossing: bool) -> None:
    """Without the condition on crossings the published rule would say d_3(h0 h4) = 0; the truth is h0 d0."""
    en, s, m, t = h0h4(crossing)
    tell(s, at(15, 1), 1, life=2, end=2, cells={2: {1}})
    tell(m, at(15, 3), 1, life=INF)
    en.leibniz(t, at(15, 1), 1)
    assert cell(s, at(15, 2), 1, 3) == ({0, 1} if crossing else {0})
    assert not en.disputes


def test_the_true_differential_does_not_contradict_the_crossing() -> None:
    en, s, m, t = h0h4(True)
    tell(s, at(15, 1), 1, life=2, end=2, cells={2: {1}})
    tell(s, at(15, 2), 1, life=3, end=3, cells={3: {1}})
    tell(m, at(15, 3), 1, life=INF)
    en.leibniz(t, at(15, 1), 1)
    assert not en.disputes
    assert cell(s, at(15, 1), 1, 2) == {1}


def test_leibniz_from_the_cofibre_to_the_sphere() -> None:
    """d_2(x) = j(z) in M and d_2(z) = h w: so d_3(q x) = w, though q j = 0."""
    x, z, hw = at(20, 2), at(19, 4), at(18, 6)
    qx, w = at(16, 2), at(15, 5)  # h in stem 3
    en, s, m, t = sequence(
        (3, 1, 0),
        ({z: 1, hw: 1, qx: 1, w: 1}, {x: 1, z: 1}),
        ({w: [1]}, {z: [1]}, {x: [1]}),
    )
    tell(m, x, 1, life=2, end=2, cells={2: {1}})
    tell(s, z, 1, life=2, end=2, cells={2: {1}})
    en.leibniz(t.turned()[2], x, 1)
    assert cell(s, qx, 1, 3) == {1}


@pytest.mark.parametrize("hit", [True, False])
def test_a_value_that_may_be_hit_ends_the_argument(hit: bool) -> None:
    """d_3(f x) = w. If w may be hit by a d_2, then f x may go on, and nothing is known of d_4."""
    x, v, fx, z = at(31, 1), at(30, 3), at(34, 2), at(34, 3)
    w, w2, u = at(33, 5), at(33, 6), at(34, 3)
    sizes = {x: 1, v: 1, fx: 1, w: 1, w2: 1} | ({u: 1} if hit else {})
    en, s, m, t = sequence(
        (3, 1, 0),
        (sizes, {z: 1, w: 1, w2: 1}),
        ({x: [1]}, {w: [1], w2: [1]}, {z: [1]}),
    )
    tell(s, x, 1, life=2, end=2, cells={2: {1}})
    tell(m, z, 1, life=2, end=2, cells={2: {1}})
    en.leibniz(t, x, 1)
    assert cell(s, fx, 1, 3) == ({0, 1} if hit else {1})
    # without the hit f x is gone after d_3
    en.page(s, fx, 1)
    assert (s.state(fx, 1).end == 3) == (not hit)


def test_leibniz_needs_only_one_representative() -> None:
    """d_3(x) = v up to a hit u. Over v nothing is known, over v + u it is: that is enough."""
    x, v, fx, w, z, a = (
        *(at(31, 1), at(30, 4), at(34, 2), at(33, 6), at(34, 4)),
        at(31, 2),
    )
    for hit in (True, False):
        en, s, m, t = sequence(
            (3, 1, 0),
            ({x: 1, v: 2, fx: 1, w: 1, a: 1}, {z: 2, w: 1}),
            ({x: [1], v: [0, 0]}, {w: [1]}, {z: [1, 2]}),
        )
        if hit:
            tell(s, a, 1, life=2, end=2, cells={2: {2}})
            en.target_rule(s, a, 1)
        tell(s, x, 1, life=3, end=3, cells={3: {1, 3}})
        tell(m, z, 3, life=INF)
        en.leibniz(t, x, 1)
        assert cell(s, fx, 1, 4) == ({0} if hit else {0, 1})


def test_leibniz_reads_tables_too() -> None:
    """The setting of the triangle of tau, by the general rule alone, and replayed."""
    x, y, z = at(20, 2, 5), at(19, 4, 5), at(20, 3, 4)
    tx, w = at(20, 2, 4), at(19, 5, 4)
    dims = {x: 1, y: 1, tx: 1, w: 1}
    en = Engine()
    s = spectrum(en, "S", dims)
    rows = {x: [(1, 2, 1, INF)], z: [(1, 2, 1, INF)]}
    t = table("T", {x: 1, y: 1, z: 1, w: 1}, rows)
    tau = en.add(Map("tau", s, s, (0, 0, -1), matrix({x: [1]})))
    i = en.add(Map("i", s, t, (0, 0, 0), matrix({x: [1], y: [1], w: [1]})))
    p = en.add(Map("p", t, s, (-1, 1, 1), matrix({z: [1]})))
    en.cofibres += Triangle(tau, i, p).turned()
    lines(en, (s, dims))
    assert (s.state(tx, 1).life, s.state(tx, 1).end) == (3, 3)
    assert s.state(tx, 1).cells[3][0] == 0b10


def test_leibniz_asks_for_a_map() -> None:
    """A product by a class that is not known to be a permanent cycle is no map."""
    en, s, m, t = h2h5()
    t.f.by = s, at(33, 5), 1
    tell(s, at(31, 1), 1, life=2, end=2, cells={2: {1}})
    tell(m, at(34, 3), 1, life=2, end=2, cells={2: {1}})
    en.leibniz(t, at(31, 1), 1)
    assert cell(s, at(34, 2), 1, 3) == {0, 1}


def test_leibniz_in_a_run_is_replayed() -> None:
    en, s, m, _ = h2h5()
    what = {("S", at(31, 1), 1): (2, 2), ("M", at(34, 3), 1): (2, 2)}
    en.given = partial(look_up, what)
    dims = {at(31, 1): 1, at(30, 3): 1, at(34, 2): 1, at(33, 5): 1}
    lines(en, (s, dims), (m, {at(34, 3): 1, at(33, 5): 1}))
    assert (s.state(at(34, 2), 1).life, s.state(at(34, 2), 1).end) == (3, 3)


@pytest.mark.parametrize(
    "cells", [{0, 1}, {1, 2}], ids=["may live on", "two values"]
)
def test_backwards_needs_a_certain_value(cells: set[int]) -> None:
    """d_3(f x) is known, but not which v is d_2(x): nothing follows for the z over v."""
    x, v, fx, w, z = at(31, 1), at(30, 3), at(34, 2), at(33, 5), at(34, 3)
    en, s, m, t = sequence(
        (3, 1, 0),
        ({x: 1, v: 2, fx: 1, w: 1}, {z: 2, w: 1}),
        ({x: [1], v: [0, 0]}, {w: [1]}, {z: [1, 2]}),
    )
    tell(s, x, 1, cells={2: cells})
    tell(s, fx, 1, life=3, end=3, cells={3: {1}})
    en.leibniz(t, x, 1)
    assert cell(m, z, 1, 2) == cell(m, z, 2, 2) == {0, 1}


@pytest.mark.parametrize(
    ("other", "found"),
    [
        ({"life": INF}, {1}),
        ({"life": 2, "end": 2, "cells": {2: {2}}}, {1, 3}),
        ({}, {0, 1, 2, 3}),
    ],
    ids=["a permanent cycle", "a known value", "unknown"],
)
def test_backwards_some_z_is_not_every_z(
    other: dict[str, object], found: set[int]
) -> None:
    """The z over v differ by u from the sphere: d_2 is known for one of them, and for the others up to d_2(u)."""
    x, v, fx, w, z = at(31, 1), at(30, 3), at(34, 2), at(33, 5), at(34, 3)
    en, s, m, t = sequence(
        (3, 1, 0),
        ({x: 1, v: 1, fx: 1, w: 2, z: 1}, {z: 2, w: 2}),
        ({x: [1]}, {w: [1, 2], z: [2]}, {z: [1, 0]}),
    )
    tell(s, x, 1, life=2, end=2, cells={2: {1}})
    tell(s, fx, 1, life=3, end=3, cells={3: {1}})
    tell(m, z, 2, **other)  # type: ignore[arg-type]
    en.leibniz(t, x, 1)
    assert cell(m, z, 1, 2) == found


def test_backwards_uses_what_is_known_of_the_others() -> None:
    """z + u has d_2 = 0, so it is not the one with the value 1; z is, and its value is certain although d_2(u) is not."""
    x, v, fx, w, z = at(31, 1), at(30, 3), at(34, 2), at(33, 5), at(34, 3)
    en, s, m, t = sequence(
        (3, 1, 0),
        ({x: 1, v: 1, fx: 1, w: 1, z: 1}, {z: 2, w: 1}),
        ({x: [1]}, {w: [1], z: [2]}, {z: [1, 0]}),
    )
    tell(s, x, 1, life=2, end=2, cells={2: {1}})
    tell(s, fx, 1, life=3, end=3, cells={3: {1}})
    tell(m, z, 3, life=3)
    en.leibniz(t, x, 1)
    assert cell(m, z, 1, 2) == {1}


def test_backwards_the_value_counts_up_to_what_may_be_hit() -> None:
    """d_4(f x) = w and a d_2 that may hit g(w): z survives to E_3, and its d_3 is w or 0."""
    x, v, fx, w, z = at(31, 1), at(30, 3), at(34, 2), at(33, 6), at(34, 3)
    u = at(34, 4)
    en, s, m, t = sequence(
        (3, 1, 0),
        ({x: 1, v: 1, fx: 1, w: 1}, {z: 1, w: 1, u: 1}),
        ({x: [1]}, {w: [1]}, {z: [1]}),
    )
    tell(s, x, 1, life=2, end=2, cells={2: {1}})
    tell(s, fx, 1, life=4, end=4, cells={4: {1}})
    en.leibniz(t, x, 1)
    assert m.state(z, 1).life == 3
    assert cell(m, z, 1, 3) == {0, 1}


def test_a_value_that_is_never_seen_is_refused() -> None:
    """f x has d_3 = 0 and dies at last with a value that no z over v allows."""
    x, v, fx, z = at(31, 1), at(30, 3), at(34, 2), at(34, 3)
    w, w2 = at(33, 5), at(33, 6)
    for life, end, left in ((3, 3, {0}), (4, 4, {0, 1})):
        en, s, m, t = sequence(
            (3, 1, 0),
            ({x: 1, v: 1, fx: 1, w: 1, w2: 1}, {z: 1, w: 1, w2: 1}),
            ({x: [1]}, {w: [1], w2: [1]}, {z: [1]}),
        )
        tell(s, fx, 1, life=life, end=end, cells={end: {1}})
        tell(m, z, 1, life=3, end=3, cells={3: {1}})
        en.leibniz(t, x, 1)
        assert cell(s, x, 1, 2) == left


def test_leibniz_names_the_hit_among_its_premises() -> None:
    """d_3(x) = v up to a hit; only v + u has a z over it that is known here, and that is enough."""
    x, v, fx, w, z, a = (
        *(at(31, 1), at(30, 4), at(34, 2), at(33, 6), at(34, 4)),
        at(31, 2),
    )
    en, s, m, t = sequence(
        (3, 1, 0),
        ({x: 1, v: 2, fx: 1, w: 1, a: 1}, {z: 1, w: 1}),
        ({x: [1], v: [0, 0]}, {w: [1]}, {z: [3]}),
    )
    tell(s, a, 1, life=2, end=2, cells={2: {2}})
    en.target_rule(s, a, 1)
    hit = en.facts[-1]
    assert hit.kind == "hit"
    tell(s, x, 1, life=3, end=3, cells={3: {1, 3}})
    tell(m, z, 1, life=INF)
    en.leibniz(t, x, 1)
    assert cell(s, fx, 1, 4) == {0}
    assert hit.id in en.facts[-1].premises


def test_leibniz_allows_that_x_lives_on() -> None:
    en, s, m, t = h2h5()  # d_2(h5) may be 0
    tell(m, at(34, 3), 1, life=2, end=2, cells={2: {1}})
    en.leibniz(t, at(31, 1), 1)
    assert cell(s, at(34, 2), 1, 3) == {0, 1}
    # with a second value, that a shorter differential of h2 h5 would need, only 0 and the seen one are left
    x, v, hx, w, z = at(31, 1), at(30, 3), at(34, 2), at(33, 5), at(34, 3)
    en, s, m, t = sequence(
        (3, 1, 0),
        ({x: 1, v: 1, hx: 1, w: 2}, {z: 1, w: 2}),
        ({x: [1]}, {w: [1, 2]}, {z: [1]}),
    )
    tell(m, z, 1, life=2, end=2, cells={2: {1}})
    en.leibniz(t, x, 1)
    assert cell(s, hx, 1, 3) == {0, 1}


def test_an_unknown_group_refuses_nothing() -> None:
    en, s, _, t = h2h5()
    tell(s, at(34, 2), 1, life=INF)
    en.spectra["M"]._dim = lambda _: None
    en.leibniz(t, at(31, 1), 1)
    assert cell(s, at(31, 1), 1, 2) == {0, 1}


def test_backwards_a_z_lives_as_long_as_its_difference() -> None:
    """Some z over v survives to E_3; z + u and z both, only if u does."""
    x, v, fx, w, z = at(31, 1), at(30, 3), at(34, 2), at(33, 6), at(34, 3)
    for life in (2, 3):
        en, s, m, t = sequence(
            (3, 1, 0),
            ({x: 1, v: 1, fx: 1, w: 1, z: 1}, {z: 2, w: 1}),
            ({x: [1]}, {w: [1], z: [2]}, {z: [1, 0]}),
        )
        tell(s, x, 1, life=2, end=2, cells={2: {1}})
        tell(s, fx, 1, life=4, end=4, cells={4: {1}})
        tell(m, z, 2, life=life)
        en.leibniz(t, x, 1)
        assert m.state(z, 1).life == life


@pytest.mark.parametrize("hit", [True, False])
def test_one_value_that_may_be_hit_leaves_all_longer_ones_open(
    hit: bool,
) -> None:
    """d_2(x) is v1 or v2. For v1 d_3(f x) = w; if w may be hit, f x may go on to any d_4, though v2 says d_4(f x) = 0."""
    x, v, fx, z = at(31, 1), at(30, 3), at(34, 2), at(34, 3)
    w, w2, u = at(33, 5), at(33, 6), at(34, 3)
    sizes = {x: 1, v: 2, fx: 1, w: 1, w2: 1} | ({u: 1} if hit else {})
    en, s, m, t = sequence(
        (3, 1, 0),
        (sizes, {z: 2, w: 1, w2: 1}),
        ({x: [1], v: [0, 0]}, {w: [1], w2: [1]}, {z: [1, 2]}),
    )
    tell(s, x, 1, life=2, end=2, cells={2: {1, 2}})
    tell(m, z, 1, life=2, end=2, cells={2: {1}})
    tell(m, z, 2, life=INF)
    if hit:
        tell(s, u, 1, end=2)  # it does not reach w2
    en.leibniz(t, x, 1)
    assert cell(s, fx, 1, 3) == {0, 1}
    assert cell(s, fx, 1, 4) == ({0, 1} if hit else {0})


# The rule `product`: y in (5, 1) and x in (10, 2) with y x in (15, 3); u = d_r(y) and v = d_r(x)

YY, XX = at(5, 1), at(10, 2)


def leibniz_of_a_product(
    r: int,
    ux: int,
    yv: int,
    yx: int = 1,
    more: dict[Deg, int] | None = None,
    known: bool = True,
) -> tuple[Engine, Spectrum, Deg, Deg]:
    """d_r(y) = u, u x = `ux`, y v = `yv`, y x = `yx` times the class in (15, 3); all other classes are missing."""
    up, u, v = at(15, 3), at(4, 1 + r), at(9, 2 + r)
    top = at(14, 3 + r)
    dims = {YY: 1, XX: 1, up: 1, u: 1, v: 1, top: 2, **(more or {})}
    en = Engine()
    s = spectrum(en, "S", dims)
    by_y = Map(
        "by 5.1.0.1", s, s, YY, matrix({XX: [yx], v: [yv]}), by=(s, YY, 1)
    )
    by_u = Map(f"by 4.{1 + r}.0.1", s, s, u, matrix({XX: [ux]}), by=(s, u, 1))
    en.multiple = lambda deg, w: (
        by_y if deg == YY else by_u if deg == u and known else None
    )
    return en, s, up, top


def apply(en: Engine) -> None:
    en.product(YY, 1, XX, 1)


@pytest.mark.parametrize("r", [2, 3])
def test_a_product_has_both_terms(r: int) -> None:
    en, s, up, _ = leibniz_of_a_product(r, ux=1, yv=2)
    tell(s, YY, 1, life=r, cells={r: {1}})
    tell(s, XX, 1, life=r, cells={r: {1}})
    apply(en)
    assert s.life(up, 1) == r
    assert cell(s, up, 1, r) == {3}


def test_a_product_lives_only_as_long_as_both() -> None:
    en, s, up, _ = leibniz_of_a_product(3, ux=1, yv=2)
    tell(s, YY, 1, life=2, cells={2: {1}})
    tell(s, XX, 1, life=3, cells={3: {1}})
    apply(en)
    assert s.life(up, 1) == 2
    assert cell(s, up, 1, 3) == {0, 1, 2, 3}


def test_a_value_that_is_open_leaves_both() -> None:
    en, s, up, _ = leibniz_of_a_product(2, ux=1, yv=2)
    tell(s, YY, 1, cells={2: {1}})
    apply(en)
    assert cell(s, up, 1, 2) == {1, 3}


def test_a_product_with_the_value_that_is_not_known_says_nothing() -> None:
    en, s, up, _ = leibniz_of_a_product(2, ux=1, yv=2, known=False)
    tell(s, YY, 1, cells={2: {1}})
    tell(s, XX, 1, cells={2: {1}})
    tell(s, up, 1, cells={2: {0}})
    apply(en)
    assert cell(s, up, 1, 2) == {0}
    assert cell(s, XX, 1, 2) == {1}


def test_a_product_is_known_up_to_what_may_be_hit() -> None:
    en, s, up, _ = leibniz_of_a_product(3, 1, 2, more={at(15, 4): 1})
    tell(s, YY, 1, life=3, cells={3: {1}})
    tell(s, XX, 1, life=3, cells={3: {1}})
    tell(s, at(15, 4), 1, cells={2: {0, 1}})
    apply(en)
    assert cell(s, up, 1, 3) == {2, 3}


def test_a_factor_from_its_product() -> None:
    """d(y x) = 0 and d(y) x = y v: so d(x) is v, not 0."""
    en, s, up, _ = leibniz_of_a_product(2, ux=1, yv=1)
    tell(s, YY, 1, cells={2: {1}})
    tell(s, up, 1, life=INF)
    apply(en)
    assert cell(s, XX, 1, 2) == {1}


def test_a_factor_from_a_product_that_is_zero() -> None:
    """y x = 0 in Ext: u x + y v is hit by a shorter differential, and of d_2 there is none."""
    en, s, _, _ = leibniz_of_a_product(2, ux=1, yv=1, yx=0)
    tell(s, YY, 1, cells={2: {1}})
    apply(en)
    assert cell(s, XX, 1, 2) == {1}


@pytest.mark.parametrize("hit", [False, True])
def test_a_factor_dies_with_its_product_only_if_the_value_is_not_hit(
    hit: bool,
) -> None:
    """There is no v: d_3(y x) = u x, and it is known that d_3(y x) = 0. So x is gone before E_3, unless u x may be hit."""
    en, s, up, _ = leibniz_of_a_product(
        3, 1, 0, more={at(9, 5): 0, at(9, 4): 1, at(15, 4): int(hit)}
    )
    tell(s, YY, 1, life=3, cells={3: {1}})
    tell(s, up, 1, life=INF)
    apply(en)
    assert s.end(XX, 1) == (INF if hit else 2)


def test_the_longer_differentials_of_x_are_not_read_off_a_product_with_y() -> (
    None
):
    """y is gone after d_2: a dead y x says nothing about d_3(x)."""
    en, s, up, _ = leibniz_of_a_product(3, 0, 1)
    tell(s, YY, 1, end=2)
    tell(s, up, 1, end=2)
    apply(en)
    assert s.end(XX, 1) == INF
    assert cell(s, XX, 1, 3) == {0, 1}


def test_a_product_that_is_zero_gives_a_hit() -> None:
    en, s, _, top = leibniz_of_a_product(3, 1, 2, yx=0)
    tell(s, YY, 1, life=3, cells={3: {1}})
    tell(s, XX, 1, life=3, cells={3: {1}})
    apply(en)
    assert 3 in s.low(top, 3)
    assert 3 not in s.low(top, 2)


def test_a_product_that_is_zero_with_two_possible_values_gives_no_hit() -> None:
    en, s, _, top = leibniz_of_a_product(3, 1, 2, yx=0)
    tell(s, YY, 1, life=3, cells={3: {1}})
    tell(s, XX, 1, life=3)
    apply(en)
    assert not s.hits[top]


def test_the_rule_product_in_a_run_is_replayed() -> None:
    en, s, up, _ = leibniz_of_a_product(2, ux=1, yv=2)
    s.dim(up)
    pages = {(YY, 1): 2, (XX, 1): 2}
    en.given = lambda _, deg, x: (2, pages.get((deg, x), INF))
    en.candidates = []
    by = en.multiple(YY, 1)
    assert by is not None
    en.active[YY, 1] = by
    en.out_of["S"].append(by)
    en.into["S"].append(by)
    assert "product" in lines(en, (s, {YY: 1, XX: 1, up: 1}))
    assert cell(s, up, 1, 2) == {3}


def test_the_classes_that_are_tried() -> None:
    """y dies by d_2; h y lives to E_3 and is tried, h h y, which lives as long, is not."""
    h, hy, hhy = at(0, 1), at(5, 2), at(5, 3)
    en = Engine()
    s = spectrum(en, "S", {h: 1, YY: 1, hy: 1, hhy: 1})
    f = en.add(Map("h", s, s, h, matrix({YY: [1], hy: [1]})))
    en.factors["h"] = f, h, 1
    maps = {
        d: Map(f"by {d}", s, s, d, matrix({}), by=(s, d, 1))
        for d in (YY, hy, hhy)
    }
    en.multiple = lambda deg, _: maps.get(deg)
    en.candidates = [YY, hy, hhy]
    tell(s, YY, 1, end=2)
    tell(s, hy, 1, life=3)
    tell(s, hhy, 1, life=3)
    en.choose()
    assert list(en.active) == [(hy, 1)]


def test_a_product_with_a_class_that_dies_before_y() -> None:
    """x is gone after d_2, y lives on: nothing is known of d_3(y x)."""
    en, s, up, _ = leibniz_of_a_product(3, ux=1, yv=2)
    tell(s, YY, 1, life=3, cells={3: {1}})
    tell(s, XX, 1, end=2)
    apply(en)
    assert s.life(up, 1) == 2
    assert cell(s, up, 1, 3) == {0, 1, 2, 3}


def test_a_term_that_is_not_known_is_not_zero() -> None:
    """u x is not in the table: d(x) and d(y x) stay open."""
    en, s, up, _ = leibniz_of_a_product(2, ux=1, yv=1, known=False)
    tell(s, YY, 1, cells={2: {1}})
    tell(s, up, 1, cells={2: {1}})
    apply(en)
    assert cell(s, XX, 1, 2) == {0, 1}
    tell(s, XX, 1, cells={2: {0}})
    en, s, up, _ = leibniz_of_a_product(2, ux=1, yv=1, known=False)
    tell(s, YY, 1, cells={2: {1}})
    tell(s, XX, 1, cells={2: {0}})
    apply(en)
    assert cell(s, up, 1, 2) == {0, 1, 2, 3}


def test_the_lives_are_among_the_premises() -> None:
    """d_3(y) = 0 as y lives to E_4, and d_3(x) = v; and the other way round."""
    for long, short in ((YY, XX), (XX, YY)):
        en, s, up, _ = leibniz_of_a_product(3, ux=1, yv=2)
        tell(s, long, 1, life=4)
        tell(s, short, 1, life=3, cells={3: {1}})
        lives = {s.state(YY, 1).life_id, s.state(XX, 1).life_id}
        apply(en)
        made = [f for f in en.facts if f.rule == "product" and f.kind == "cell"]
        assert made
        assert all(lives <= set(f.premises) for f in made)
        assert cell(s, up, 1, 3) == {2 if long == YY else 1}


@pytest.mark.parametrize("loose", [False, True])
def test_a_loose_map_pushes_no_more_than_it_knows(loose: bool) -> None:
    """x -> a, d_2(x) = v; the image of v is b, or b up to c."""
    en = Engine()
    s = spectrum(en, "S", {at(5, 0): 1, at(4, 2): 1})
    t = spectrum(en, "T", {at(5, 0): 1, at(4, 2): 2})
    space = Space()
    space.add(0b10)
    f = Map(
        "f",
        s,
        t,
        (0, 0, 0),
        matrix({at(5, 0): [1], at(4, 2): [0b01]}),
        loose=lambda deg: (1, space) if loose and deg[1] == 2 else (0, Space()),
    )
    en.add(f)
    en.begin("axiom")
    en.set_cell(s, at(5, 0), 1, 2, 1 << 1)
    en.push(f, at(5, 0), 1)
    assert t.cell(at(5, 0), 1, 2) == (
        1 << 0b01 | 1 << 0b11 if loose else 1 << 0b01
    )


def test_a_loose_image_is_not_pushed() -> None:
    en = Engine()
    s = spectrum(en, "S", {at(5, 0): 1})
    t = spectrum(en, "T", {at(5, 0): 2})
    space = Space()
    space.add(0b10)
    f = Map(
        "f",
        s,
        t,
        (0, 0, 0),
        matrix({at(5, 0): [1]}),
        loose=lambda _: (1, space),
    )
    en.add(f)
    en.begin("axiom")
    en.set_life(s, at(5, 0), 1, INF)
    en.push(f, at(5, 0), 1)
    assert t.life(at(5, 0), 1) == 2
