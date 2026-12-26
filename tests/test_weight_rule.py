"""The weight rule on toy tables. The real tables of Lin, Wang and Xu are not in the repository; the results of the run on them, with
the commands, are in research/stems-second-reading-116-128.md."""

from collections import defaultdict

import weight_rule as wr

X: wr.Place = (10, 3)


def toy(
    weights: dict[wr.Place, list[int]],
    rows: dict[wr.Place, list[wr.Row]],
    torsion: dict[wr.Place, list[tuple[int, int]]] | None = None,
    ctau: wr.Ctau | None = None,
) -> wr.Rule:
    """Basis element i of a place has exactly the i-th weight; all places without products."""
    sphere = wr.Sphere.__new__(wr.Sphere)
    sphere.rows = defaultdict(list, rows)
    w = wr.Weights.__new__(wr.Weights)
    w.weights, w.low, w.up = weights, {}, {}
    for k, ws in weights.items():
        for v in set(ws):
            space = wr.echelon(1 << i for i, x in enumerate(ws) if x >= v)
            w.low[k, v], w.up[k, v] = dict(space), dict(space)
    motivic: wr.Motivic = defaultdict(list)
    for k, classes in (torsion or {}).items():
        motivic[k] = [(g, o, {}) for g, o in classes]
    # an entry for every cell in question: without one the table says that E_2 is 0 there
    return wr.Rule(sphere, motivic, ctau or {}, w)


def test_linear_algebra() -> None:
    assert len(wr.meet([0b011, 0b100], [0b111, 0b001])) == 1
    assert wr.meet([0b011, 0b100], [0b111, 0b001]) == [0b111]
    assert wr.kernel([(1, 0b1), (2, 0b1), (4, 0b10)]) == [0b11]
    assert wr.rest(wr.echelon([0b110, 0b011]), 0b101) == 0


def open_class(target_weight: int, r: int = 3) -> wr.Rule:
    t = (9, 3 + r)
    return toy(
        {X: [7], t: [target_weight]},
        {X: [(1, None, 10000 - r)], t: [(1, None, 9000)]},
        ctau={(*X, 7): (1, {r: 1}, {}), (*t, 7): (1, {}, {r: 1})},
    )


def test_a_target_of_smaller_weight_is_excluded() -> None:
    assert open_class(6).excluded(X, 3)
    assert not open_class(7).excluded(X, 3)
    assert not open_class(8).excluded(X, 3)


def test_the_cofibre_gives_one_more() -> None:
    """Without a differential of the cofibre of τ from the class, its value is divisible by τ."""
    rule = open_class(7)
    rule.ctau[*X, 7] = (1, {}, {})
    rule.ctau[9, 6, 7] = (1, {}, {})
    assert rule.excluded(X, 3)
    rule.ctau[9, 6, 7] = (1, {}, {2: 1})  # hit earlier: no conclusion
    assert not rule.excluded(X, 3)


def test_torsion_met_on_the_way_costs_weight() -> None:
    """A d_2 of the lift onto a class killed by τ^2: only the multiple by τ^2 lives on."""
    rule = open_class(5)
    rule.motivic[9, 5] = [(7, 2, {})]
    rule.ctau[9, 5, 7] = (1, {}, {2: 1})
    rule.ctau[9, 6, 5] = (1, {}, {2: 1})
    # no d_2 of the cofibre of τ leaves: the value is divisible by τ, and the torsion class is not
    assert rule.good(X, 1, 3, True) == (7, False)
    rule.cache.clear()
    rule.ctau[*X, 7] = (1, {2: 1}, {})
    assert rule.good(X, 1, 3, True) == (5, True)
    assert not rule.excluded(X, 3)


def test_an_earlier_boundary_costs_weight() -> None:
    """The class y of weight 7 at (9, 6) is d_2 of a class of weight 5: d_3 over C may be τ^-2 of a boundary."""
    y, z = (9, 6), (10, 4)
    rule = toy(
        {X: [7], y: [7], z: [5], (9, 7): [6]},
        {
            X: [(1, None, 9996)],
            y: [(1, 1, 2)],
            z: [(1, 1, 9998)],
            (9, 7): [(1, None, 9000)],
        },
        ctau={(9, 7, v): (1, {}, {2: 1}) for v in (5, 6, 7)},
    )
    assert rule.good(X, 1, 4, True)[0] == 5
    assert not rule.excluded(X, 4)
    rule.cache.clear()
    rule.boundaries = False
    assert rule.excluded(X, 4)


def test_a_value_with_a_class_that_is_hit_later() -> None:
    """d_3 may be c + y with y hit by a longer known differential; then c dies too, although only the sum has the weight."""
    t = (9, 6)
    rule = toy(
        {X: [7], t: [6, 6], (10, 1): [6]},
        {
            X: [(1, None, 9997)],
            t: [(1, None, 9000), (2, 1, 5)],
            (10, 1): [(1, 2, 9995)],
        },
        ctau={(*X, 7): (1, {3: 1}, {}), (*t, 7): (1, {}, {3: 1})},
    )
    assert rule.excluded(X, 3)
    # now c + y has weight 7
    rule.weights.weights[t] = [7, 6]
    rule.weights.up[t, 7] = wr.echelon([0b11])
    assert not rule.excluded(X, 3)


def test_flow_counts_each_source_and_each_target_once() -> None:
    a, b = (5, 9), (5, 10)
    assert wr.flow([[a], [a], [a, b]], {a: 1, b: 1}) == 2
    assert wr.flow([[a], [a]], {a: 2}) == 2
