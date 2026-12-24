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


def lines(en: Engine, *of: tuple[Spectrum, dict[Deg, int]]) -> None:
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
