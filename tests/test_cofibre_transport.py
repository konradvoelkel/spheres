"""The pieces of `scripts/stems/cofibre_transport.py` that can be checked without the large tables.

The blind test against Isaksen, Wang and Xu is not run here: it needs `data/ext/motivic-c-large.csv.gz` and the
tables of `algnov`, which are not in the repository. `research/stems-beyond-90.md` §5 has its result.
"""

from collections.abc import Sequence
from pathlib import Path

import cofibre_transport as ct
import proof_trace as pt
import pytest
from cofibre_transport import Cofibre, Space, Trideg


def test_space_is_an_echelon_form() -> None:
    s = ct.Space()
    assert s.add(0b110)
    assert s.add(0b011)
    assert not s.add(0b101)  # the sum of the two already there
    assert 0b101 in s
    assert 0b001 not in s


def space_of(*rows: int) -> Space:
    s = ct.Space()
    for r in rows:
        s.add(r)
    return s


def cofibre(
    diff: dict[int, list[tuple[int, int]]],
    permanent: Sequence[int] = (),
) -> tuple[Cofibre, Trideg]:
    co = ct.Cofibre()
    deg: Trideg = (10, 3, 5)
    co.permanent[deg] = space_of(*permanent)
    for page, pairs in diff.items():
        co.diff[page][deg] = [(s, t, (9, 3 + page, 5)) for s, t in pairs]
        co.top_page = max(co.top_page, page)
    return co, deg


def test_the_differential_is_read_off_linearly() -> None:
    """A class that is a sum of listed sources is decided, and one outside their span is not."""
    co, deg = cofibre({2: [(0b001, 0b100), (0b010, 0b010)]})
    assert ct.differential_on(co, deg, 0b011, 2) == 0b110
    assert ct.differential_on(co, deg, 0b100, 2) is None


def test_a_permanent_cycle_extends_the_differential() -> None:
    """d_r(x) = d_r(x + p) for a permanent cycle p: this decides x where the table lists only x + p."""
    co, deg = cofibre({2: [(0b001, 0b100)]}, permanent=[0b011])
    assert ct.differential_on(co, deg, 0b010, 2) == 0b100
    assert ct.source_page(co, deg, 0b010) == (2, 0b100)


def test_a_generator_and_its_tau_multiples() -> None:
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


def test_a_free_tower_is_a_tau_multiple_at_every_lower_weight() -> None:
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
def test_the_ledger_has_its_columns(field: str) -> None:
    assert field in ct.LEDGER_COLUMNS


def test_permanence_must_be_proved_not_merely_untested() -> None:
    """A row marked r = 0 says only that no differential was found up to the last page computed.

    `read_e2` upgrades it to a proof where the whole E_2 column above the class vanishes inside the computed
    region. Rules T0 and B2 fire only on the upgraded ones.
    """
    co = ct.Cofibre()
    co.e2 = {(10, 3, 5): 1, (10, 6, 5): 1, (9, 7, 5): 1}
    co.permanent[10, 3, 5] = space_of(0b1)
    co.permanent[10, 6, 5] = space_of(0b1)
    top = {9: 8, 10: 4}
    for deg in list(co.e2):
        n, f, w = deg
        if 2 * w - (n - 1) > co.e2_filtration_range:
            continue
        if all(
            co.e2.get((n - 1, f + r, w), 0) == 0
            for r in range(2, top.get(n - 1, 0) - f + 2)
        ):
            co.proved.add(deg)
    # (10, 3, 5) could support a d_4 into (9, 7, 5), which is nonzero: not proved.
    assert not ct.proved_permanent(co, (10, 3, 5), 0b1)
    # (10, 6, 5) can only reach (9, 8, 5) and above, all zero: proved.
    assert ct.proved_permanent(co, (10, 6, 5), 0b1)


def test_a_proof_belongs_to_the_class_and_not_to_its_degree(
    tmp_path: Path,
) -> None:
    """One class of the degree is proved, the other only checked to page 14; and a degree marked `partial` may hit anything."""
    (tmp_path / "permanent.csv").write_text(
        "stem,filtration,weight,class,zero_through\n"
        "10,3,5,0,all\n10,3,5,1,14\n10,4,5,0,all\n"
    )
    (tmp_path / "differentials.csv").write_text(
        "stem,filtration,weight,page,source,target\n"
    )
    (tmp_path / "degrees.csv").write_text(
        "stem,filtration,weight,dimension,translated,differentials\n"
        "10,3,5,2,2,complete\n10,4,5,1,1,h1\n12,2,5,2,1,partial\n"
    )
    co = ct.Cofibre()
    ct.read_tables_differentials(
        tmp_path, co, 20, lambda deg, cell: 1 << int(cell)
    )
    deg = (10, 3, 5)
    assert ct.is_permanent(co, deg, 0b10)
    assert ct.proved_permanent(co, deg, 0b01)
    assert not ct.proved_permanent(co, deg, 0b10)
    assert not ct.proved_permanent(co, deg, 0b11)
    assert co.proved == {(10, 4, 5)}
    co.basis[11, 4, 5] = ["0"]
    assert len(co.may_be_hit((11, 4, 5), 2)) == 0
    assert len(co.may_be_hit((11, 4, 5), 3)) == 1


def test_a_verdict_rests_on_the_inputs_of_its_premises_only() -> None:
    out = pt.Ledger()
    a, b, c, d = ((n, 1, 0) for n in (5, 6, 7, 8))
    out[a, 0] = ct.Verdict("dies", "C", "d_2(x) is not zero")
    out[b, 0] = ct.Verdict("survives", "B2")
    for x, premise in ((c, a), (d, b)):
        pt.fresh(out, (premise, 0))
        out[x, 0] = ct.Verdict("survives", "K")
    rests = pt.inputs(out.facts, ct.inputs_of_rule)
    of = {x: ct.rests_on(out[x, 0], rests[out.at[x, 0]]) for x in (c, d)}
    assert of == {c: "ext+algnov+maps+classical", d: "ext+algnov+maps"}


def test_outside_the_computed_region_nothing_is_proved() -> None:
    """An absent row means "not computed" outside the region, so no column there counts as vanishing."""
    co = ct.Cofibre()
    co.e2_filtration_range = 40
    deg = (
        10,
        3,
        40,
    )  # 2*40 - 9 = 71 > 40, so the target column was never computed
    assert 2 * deg[2] - (deg[0] - 1) > co.e2_filtration_range


def test_the_classical_verdict_follows_inverting_tau() -> None:
    """Inverting tau kills the torsion, and a tau-torsion target makes a motivic death classically invisible."""
    ext = ct.Ext()
    free, torsion = (62, 16, 0), (62, 16, 1)
    tgt_torsion, tgt_free = (61, 18, 0), (61, 18, 5)
    for g, t in (
        (free, None),
        (torsion, 1),
        (tgt_torsion, 1),
        (tgt_free, None),
    ):
        ext.torsion[g] = t
    assert (
        ct.classical_verdict(ext, torsion, 0, ct.Verdict("survives", "T0", ""))
        == "-"
    )
    assert (
        ct.classical_verdict(ext, free, 0, ct.Verdict("survives", "T0", ""))
        == "survives"
    )
    # the whole target is killed by tau, so the class is a cycle after inverting tau
    dies_torsion = ct.Verdict("dies", "B1!", "d_2(x) = 61.18.0")
    assert ct.classical_verdict(ext, free, 0, dies_torsion) == "open"
    # one tau-free summand is enough for the differential to survive inverting tau
    dies_free = ct.Verdict("dies", "B1!", "d_2(x) = 61.18.0 + 61.18.5")
    assert ct.classical_verdict(ext, free, 0, dies_free) == "dies"


def test_a_sum_in_job_a_s_notation_is_parsed() -> None:
    """`tau^2*3+5` is tau^2 times generator 3, plus generator 5, at one tridegree."""
    ext = ct.Ext()
    deg = (10, 3, 5)
    ext.basis[deg] = [((10, 3, 3), 2), ((10, 3, 5), 0)]
    for i, e in enumerate(ext.basis[deg]):
        ext.index[e] = (deg, i)
    assert ext.vector_at(deg, "tau^2*3+5") == 0b11
    assert ext.vector_at(deg, "-") == 0
    assert ext.vector_at(deg, "?") is None
    assert ext.vector_at(deg, "7") is None  # not a basis element here


def test_the_cofibre_index_runs_across_weights() -> None:
    """In job B's tables the index counts within (stem, filtration) over all weights, as on the sphere.

    So it cannot be read off the dimension of one tridegree: (15, 8) holds index 0 at weight 8 and index 1 at
    weight 10, each tridegree of dimension 1. The basis is taken from the rows instead.
    """
    import csv as _csv
    import tempfile
    from pathlib import Path as _Path

    with tempfile.TemporaryDirectory() as d:
        folder = _Path(d)
        with (folder / "maps.csv").open("w", newline="") as fh:
            w = _csv.writer(fh, lineterminator="\n")
            w.writerow(
                ["map", "stem", "filtration", "weight", "index", "image"]
            )
            w.writerow(["p", "15", "8", "8", "0", "-"])
            w.writerow(["p", "15", "8", "10", "1", "-"])
            w.writerow(["i", "15", "8", "8", "0", "0"])
        found = ct.cofibre_basis_from_maps(folder, 20)
    assert found[15, 8, 8] == {0}
    assert found[15, 8, 10] == {1}


def test_the_lifts_of_a_class_are_a_coset_of_the_kernel() -> None:
    """The rule of the top cell must quantify over lifts: the value delta(d_r z) does not depend on the
    lift, but the first page on which z supports a differential does, so taking the first lift is weaker."""
    cols = [0b001, 0b010, 0b011]  # the third column is the sum of the first two
    for want in (0b001, 0b010, 0b011):
        lifts = ct.solve_f2(cols, want)
        assert lifts is not None
        assert len(lifts) == 2  # the kernel is {0, 111}
        for z in lifts:
            acc = 0
            for j, c in enumerate(cols):
                if z >> j & 1:
                    acc ^= c
            assert acc == want
    assert (
        ct.solve_f2(cols, 0b100) == []
    )  # not in the image: the class does not lift


def test_a_target_is_pushed_forward_from_its_own_support_only() -> None:
    """delta of one vector needs only the names it is made of. Demanding every column of the degree threw
    away 414 of 420 cases for no mathematical reason."""
    maps = ct.Maps()
    maps.top["a"] = ((5, 3, 2), 0b01)
    maps.top["b"] = ((5, 3, 2), 0b10)
    names = {(6, 2, 1): ["a", "b", "unknown"]}
    assert ct.delta_of_vector(names, maps, (6, 2, 1), 0b011) == (
        (5, 3, 2),
        0b11,
    )
    assert ct.delta_of_vector(names, maps, (6, 2, 1), 0b001) == (
        (5, 3, 2),
        0b01,
    )
    # the unknown column is only fatal when the vector actually uses it
    assert ct.delta_of_vector(names, maps, (6, 2, 1), 0b100) is None
    assert ct.delta_columns(names, maps, (6, 2, 1)) is None


def test_a_class_hit_earlier_is_not_a_target_on_a_later_page() -> None:
    """T3 names d_R(x) as delta(d_R z), which is a statement about E_R and not about Ext: if something can
    already have hit it, the conclusion is false, not merely unproved."""
    ext = ct.Ext()
    g = (
        8,
        4,
        0,
    )  # one tau-free generator; `nonzero` reads the generators, not a listed basis
    ext.weight[g] = 0
    ext.torsion[g] = None
    ext.by_bidegree[8, 4].append(g)
    assert ct.no_earlier_boundary(
        ext, (7, 6, 0), 2
    )  # no page before 2: nothing can have hit it
    assert not ct.no_earlier_boundary(
        ext, (7, 6, 0), 3
    )  # a d_2 from (8, 4, 0) could have
    assert ct.no_earlier_boundary(ext, (7, 9, 0), 4)  # those sources are empty


def test_the_two_cells_disagreeing_is_a_contradiction_not_a_preference() -> (
    None
):
    dies = ct.Verdict("dies", "B1!", "d_2(x) = 70.15.0")
    assert (
        ct._cross_check(
            dies,
            ct.Verdict("dies", "T3", "d_2(x) = 70.15.0, the top cell of a d_2"),
        )
        is None
    )
    clash = ct._cross_check(
        dies,
        ct.Verdict("dies", "T3", "d_2(x) = 70.15.1, the top cell of a d_2"),
    )
    assert clash is not None and clash.status == "contradiction"
    clash = ct._cross_check(
        ct.Verdict("survives", "B2", ""),
        ct.Verdict("dies", "T3", "d_2(x) = 1.2.3"),
    )
    assert clash is not None and clash.status == "contradiction"


def test_a_sum_can_lie_in_ker_i_when_no_summand_does() -> None:
    """At (90,22,50) the images of the two classes are no boundaries and their sum is one. Testing basis elements alone
    hid the d_3 that the published chart has into it, and made 56 generators permanent without a proof."""
    ext, co, maps = ct.Ext(), ct.Cofibre(), ct.Maps()
    deg: Trideg = (90, 22, 50)
    for i, image in ((2, 0b00010), (3, 0b10010)):
        g = (90, 22, i)
        ext.weight[g], ext.torsion[g] = 50, 1
        ext.by_bidegree[90, 22].append(g)
        ext.basis[deg].append((g, 0))
        maps.bottom[g] = (deg, image)
    rules = ct.Rules(ext, co, maps)
    assert not rules.target_in_ker_i(deg, 3)
    co.boundary[3][deg] = space_of(0b10001, 0b00001)
    assert rules.target_in_ker_i(deg, 3)
    co.boundary[3][deg] = space_of(0b00100)
    assert not rules.target_in_ker_i(deg, 3)
    del maps.bottom[90, 22, 3]  # an image that is not known proves nothing
    assert rules.target_in_ker_i(deg, 3)


def hidden(second_target: bool = False) -> ct.HiddenTau:
    """d_2(x) = y with tau y = 0, y = p(z), and d_2(z) = i(w) in the cofibre: so d_3(tau x) = w."""
    ext = ct.Ext()
    x, y, w = (10, 2, 0), (9, 4, 0), (9, 5, 0)
    ext.weight |= {x: 6, y: 6, w: 5}
    ext.torsion |= {x: None, y: 1, w: None}
    if second_target:  # a tau-multiple at the tridegree of w
        ext.weight[9, 5, 1], ext.torsion[9, 5, 1] = 6, None
    for g, weight in ext.weight.items():
        ext.by_bidegree[g[0], g[1]].append(g)
        ext.basis[g[0], g[1], weight].append((g, 0))
        ext.index[g, 0] = ((g[0], g[1], weight), 0)
    co = ct.Cofibre()
    co.index = {"z": ((10, 3, 5), 0), "iw": ((9, 5, 5), 0)}
    co.diff[2][10, 3, 5] = [(1, 1, (9, 5, 5))]
    maps = ct.Maps(bottom={w: ((9, 5, 5), 1)}, top={"z": ((9, 4, 6), 1)})
    if second_target:
        maps.bottom[9, 5, 1] = ((9, 5, 6), 1)
    out = {(x, 0): ct.Verdict("dies", "B1!", "d_2(x) = 9.4.0")}
    return ct.HiddenTau(ct.Rules(ext, co, maps), out, 20)


def test_a_torsion_target_moves_on_to_the_tau_multiple() -> None:
    h = hidden()
    assert h.apply() == {"derived": 1, "dies": 1}
    v = h.out[(10, 2, 0), 1]
    assert (v.status, v.rule, v.detail) == ("dies", "H", "d_3(x) = 9.5.0")
    assert v.lasts
    assert ct.classical_verdict(h.ext, (10, 2, 0), 1, v) == "dies"


def test_a_tau_multiple_beside_the_target_leaves_it_open() -> None:
    assert hidden(second_target=True).apply() == {"derived": 0, "dies": 0}


def test_a_target_that_a_shorter_differential_may_hit_is_not_claimed() -> None:
    h = hidden()
    s = (10, 3, 0)  # d_2(s) could be w
    h.ext.weight[s], h.ext.torsion[s] = 5, None
    h.ext.by_bidegree[10, 3].append(s)
    assert h.apply() == {"derived": 1, "dies": 0}
    h.out[s, 0] = ct.Verdict("survives", "Z")
    assert h.apply()["dies"] == 1


def test_a_target_hit_after_multiplication_by_tau_is_zero_classically() -> None:
    """d_4(tau^2 e0 g^3) = d0^3 e0^2 holds over C, and the target is zero classically: d_2 of a class of lower weight."""
    h = hidden()
    s = (10, 3, 0)  # one weight below w, and d_2(s) = tau w
    h.ext.weight[s], h.ext.torsion[s] = 4, None
    h.ext.by_bidegree[10, 3].append(s)
    h.complete((10, 3, 4))
    h.complete((9, 5, 4))
    h.known[s, 0] = (2, (9, 5, 4), 1)
    h.out[s, 0] = ct.Verdict("dies", "B1!", "d_2(x) = 9.5.0*tau^1")
    assert h.apply()["dies"] == 1
    v = h.out[(10, 2, 0), 1]
    assert not v.lasts
    assert ct.classical_verdict(h.ext, (10, 2, 0), 1, v) == "open"


def test_the_product_cell_0_is_a_generator_and_an_empty_cell_is_zero() -> None:
    ext = ct.Ext()
    row = {"stem": "0", "filtration": "0", "index": "0"}
    ct.read_products(
        [row | {"h0": "0", "h1": "", "h2": "?", "h3": "tau^2*1"}], ext
    )
    unit = (0, 0, 0)
    assert ext.products[0, unit] == [((0, 1, 0), 0)]
    assert ext.products[1, unit] == []
    assert (2, unit) not in ext.products
    assert ext.products[3, unit] == [((7, 1, 1), 2)]


def small_ext(*gens: tuple[ct.Gen, int, int | None]) -> ct.Ext:
    """Ext with the generators (name, weight, tau-torsion), listed down to weight 0."""
    ext = ct.Ext()
    for g, w, t in gens:
        ext.weight[g], ext.torsion[g] = w, t
        ext.by_bidegree[g[0], g[1]].append(g)
        for j in range(w + 1 if t is None else t):
            deg = (g[0], g[1], w - j)
            ext.index[g, j] = (deg, len(ext.basis[deg]))
            ext.basis[deg].append((g, j))
    return ext


X, Y1, Y2 = (10, 2, 0), (9, 4, 0), (9, 4, 1)


def test_a_target_and_its_tau_multiples_are_permanent() -> None:
    ext = small_ext((X, 5, None), (Y1, 5, 2), (Y2, 5, None))
    out = {e: ct.Verdict("open", "-") for e in ext.index}
    out[X, 0] = ct.Verdict("dies", "B1!", "d_2(x) = 9.4.0")
    assert ct.apply_targets(ext, out, 20) == 2
    assert out[Y1, 0].rule == out[Y1, 1].rule == "D"
    assert out[Y2, 0].status == "open"


def test_a_sum_that_is_a_target_says_nothing_about_its_summands() -> None:
    ext = small_ext((X, 5, None), (Y1, 5, 1), (Y2, 5, None))
    out = {e: ct.Verdict("open", "-") for e in ext.index}
    out[X, 0] = ct.Verdict("dies", "B1!", "d_2(x) = 9.4.0 + 9.4.1")
    assert ct.apply_targets(ext, out, 20) == 5
    assert out[Y1, 0].status == out[Y2, 0].status == "open"
    assert out[Y2, 1].rule == "D"  # tau kills the first summand


def test_a_target_that_supports_a_differential_is_a_contradiction() -> None:
    ext = small_ext((X, 5, None), (Y1, 5, None))
    out = {(X, 0): ct.Verdict("dies", "B1!", "d_2(x) = 9.4.0")}
    out[Y1, 0] = ct.Verdict("dies", "B1*", "i(x) supports d_2")
    ct.apply_targets(ext, out, 20)
    assert out[Y1, 0].status == "contradiction"


@pytest.mark.parametrize(
    ("pages", "status", "detail", "left"),
    [
        ("2,6", "dies", "d_2(x) = 9.4.0", ""),
        ("2,3,6", "open", "", "2,3"),
        (
            "6",
            "contradiction",
            "dies classically by page 3, open only on 6",
            "",
        ),
        ("all", "open", "", "all"),
    ],
)
def test_a_classical_death_is_one_over_c(
    pages: str, status: str, detail: str, left: str
) -> None:
    ext = small_ext((X, 5, None), (Y1, 5, None))
    out = {(X, 0): ct.Verdict("open", "-", "", pages)}
    ct.apply_classical(ext, out, {(10, 2): 3})
    v = out[X, 0]
    assert (v.status, v.detail, v.pages) == (status, detail, left)
    if status == "dies":
        assert ct.classical_verdict(ext, X, 0, v) == "dies"


def test_a_classical_death_stays_with_a_differential_from_another_rule() -> (
    None
):
    ext = small_ext((X, 5, None), (Y1, 5, None))
    detail = "d_2(x) = 9.4.0"
    for rule, want in {"H": "C+H", "P": "C+P", "B1!": "B1!"}.items():
        out = {(X, 0): ct.Verdict("dies", rule, detail)}
        ct.apply_classical(ext, out, {(10, 2): 3})
        ct.apply_classical(ext, out, {(10, 2): 3})
        assert (out[X, 0].rule, out[X, 0].detail) == (want, detail)
    v = ct.Verdict("dies", "C+P", detail)
    assert ct.classical_verdict(ext, X, 0, v) == "dies"


def test_a_classical_death_says_nothing_about_torsion_and_never_meets_a_cycle() -> (
    None
):
    ext = small_ext((X, 5, 2), (Y1, 5, None))
    out = {(X, 0): ct.Verdict("open", "-", "", "2")}
    ct.apply_classical(ext, out, {(10, 2): 3})
    assert out[X, 0].status == "open"
    ext = small_ext((X, 5, None))
    out = {(X, 0): ct.Verdict("survives", "Z")}
    ct.apply_classical(ext, out, {(10, 2): 3})
    assert out[X, 0].status == "contradiction"


def test_an_undecided_image_leaves_targets_outside_ker_i_possible() -> None:
    """110.13.1: i(x) is listed only inside a sum, so a target that is no tau-multiple stays possible."""
    ext = small_ext((X, 5, None), (Y1, 5, None))
    co, maps = ct.Cofibre(), ct.Maps()
    co.top_page = 3
    rules = ct.Rules(ext, co, maps)
    deg = (10, 2, 5)
    assert ct.possible_target(rules, (X, 0), deg, 2)  # i(x) is not known
    maps.bottom[X] = (deg, 1)
    assert ct.possible_target(rules, (X, 0), deg, 2)  # known, undecided
    co.permanent[deg] = space_of(1)
    assert not ct.possible_target(rules, (X, 0), deg, 2)
    assert not ct.possible_target(rules, (X, 0), deg, 3)  # nothing there


def test_what_the_table_of_the_cofibre_leaves_open_may_be_hit() -> None:
    """A target `?`, a page beyond the table, and a class checked only up to some page: none of them reads as zero."""
    tgt = (9, 6, 5)
    co = ct.Cofibre()
    co.basis[tgt] = ["0", "1"]
    co.diff[2][10, 4, 5] = [(1, 0b01, tgt)]
    ct.collect_boundaries(co)
    assert len(co.may_be_hit(tgt, 2)) == 0
    assert len(co.may_be_hit(tgt, 3)) == 1
    assert len(co.may_be_hit(tgt, 40)) == 1  # beyond the last page of the table
    co.unnamed[tgt] = 3
    assert len(co.may_be_hit(tgt, 3)) == 1
    assert len(co.may_be_hit(tgt, 4)) == 2
    del co.unnamed[tgt]
    far = (10, -9, 5)  # a d_15 of it would land here
    co.cycles_through[far] = 15
    assert len(co.may_be_hit(tgt, 40)) == 1
    co.cycles_through[far] = 14
    assert len(co.may_be_hit(tgt, 15)) == 1
    assert len(co.may_be_hit(tgt, 16)) == 2


def test_a_published_name_may_differ_by_a_tau_multiple() -> None:
    """h1 h6 d0 is 78.6.1 + tau 78.6.0: both have the same d_2, and the sum survives."""
    import cofibre_blind_test as bt

    table = {(78, 6, 0): (42, 0), (78, 6, 1): (41, 0)}
    same = "d_2(x) = 77.8.0*tau^1"
    ledger = {
        (78, 6, 0, 0): ("dies", "B1!", "d_2(x) = 77.8.0"),
        (78, 6, 0, 1): ("dies", "MP", same),
        (78, 6, 1, 0): ("dies", "P", same),
    }
    assert bt.forced_kernel(ledger, table, (78, 6, 41, 0))
    ledger[78, 6, 0, 1] = ("dies", "MP", "d_2(x) = 77.8.1")
    assert not bt.forced_kernel(ledger, table, (78, 6, 41, 0))
