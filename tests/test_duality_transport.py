"""Rule F on a made-up sphere: y in (15, 1), a in (8, 3), e = y a in (23, 4), and t in (22, 7), where a d_3(e) could lie.

As h_4 does, y supports a differential, and its image in the cofibre of 2 need not.
"""

from __future__ import annotations

import csv
import gzip
from collections import Counter
from pathlib import Path

import cofibre_transport as ct
import complex_transport as cx
import product_transport as pt
import pytest
from duality_transport import FOREVER, ORDERS, Duality

Y, A, E, T = (15, 1, 0), (8, 3, 0), (23, 4, 0), (22, 7, 0)
B = (7, 6, 0)  # where a d_3(a) lies
U = (8, 6, 0)  # where a d_3 of the lift of a lies
V = (14, 4, 0)  # where a d_3 of j(y) lies
WEIGHTS = {Y: 8, A: 5, E: 13, T: 13}
CYCLE = ct.Verdict("survives", "B2")
DIES = ct.Verdict("dies", "B1", "in the literature")
HEADS = {
    "classes": "index,cell,name",
    "bottom": "generator,image",
    "top": "class,image",
    "differentials": "page,source,target",
    "permanent": "class,zero_through",
    "degrees": "differentials",
}


def setting(
    tmp_path: Path,
    more: dict[ct.Gen, int] | None = None,
    unseen: tuple[ct.Gen, ...] = (),
    h0: dict[ct.Gen, ct.Gen] | None = None,
    differentials: dict[tuple[int, int, int], str] | None = None,
    orders: bool = False,
    through: str = "all",
) -> Duality:
    """`unseen` are the classes that are zero in the cofibre of tau, `differentials` those of the cofibre of 2."""
    ext, co, maps = ct.Ext(), ct.Cofibre(), ct.Maps()
    gens = WEIGHTS | (more or {})
    for g, w in gens.items():
        ext.weight[g], ext.torsion[g] = w, 1
        ext.by_bidegree[g[0], g[1]].append(g)
        for h in range(3):
            ext.products[h, g] = []
        deg = g[0], g[1], w
        ext.index[g, 0] = deg, g[2]
        ext.basis[deg].append((g, 0))
        co.basis[deg].append(str(g[2]))
        maps.bottom[g] = deg, 0 if g in unseen else 1 << g[2]
    for g, to in (h0 or {}).items():
        ext.products[0, g] = [(to, 0)]
    co.basis[60, 0, 0].append("0")  # the tables reach this far
    co.vec = lambda deg, cell: (
        None
        if cell == "?"
        else sum(
            1 << co.basis[deg].index(x) for x in cell.split("+") if x != "-"
        )
    )
    sphere = cx.Sphere(ext, co, maps)

    tables: dict[str, list[list[object]]] = {k: [] for k in HEADS}
    for g, w in gens.items():
        low, up, k = (g[0], g[1], w), (g[0] + 1, g[1], w), g[2] or ""
        tables["classes"] += [
            [*low, f"b{k}", "bottom", ""],
            [*up, f"t{k}", "top", ""],
        ]
        tables["bottom"].append([*low, g[2], f"b{k}"])
        tables["top"] += [[*low, f"b{k}", "-"], [*up, f"t{k}", g[2]]]
        for place, name in ((low, f"b{k}"), (up, f"t{k}")):
            known = (differentials or {}).get(place)
            if known:
                page, target = known.split()
                tables["differentials"].append([*place, page, name, target])
            else:
                tables["permanent"].append([*place, name, through])
            tables["degrees"].append([*place, "complete"])
    tables["degrees"].append([60, 0, 0, "complete"])
    (tmp_path / "C2").mkdir()
    for name, lines in tables.items():
        with (tmp_path / "C2" / f"{name}.csv").open("w", newline="") as fh:
            fh.write(f"stem,filtration,weight,{HEADS[name]}\n")
            csv.writer(fh).writerows(lines)

    with (tmp_path / "factors.csv").open("w", newline="") as fh:
        csv.writer(fh).writerows(
            [
                ["ring", "factor", "stem", "filtration", "weight", "class"],
                ["S", "y", *Y[:2], 8, 0],
            ]
        )
    head = ["stem", "filtration", "weight", "index"]
    with gzip.open(tmp_path / "sphere.csv.gz", "wt", newline="") as fh:
        csv.writer(fh).writerows(
            [[*head, "tau_torsion"]]
            + [[g[0], g[1], w, g[2], 1] for g, w in gens.items()]
        )
    products = {A: "0", B: "0"}  # y a = e, y b = t
    with gzip.open(tmp_path / "products-sphere.csv.gz", "wt", newline="") as fh:
        csv.writer(fh).writerows(
            [[*head, "y"]]
            + [
                [g[0], g[1], w, g[2], products.get(g, "-")]
                for g, w in gens.items()
            ]
        )
    table = pt.Products(tmp_path, sphere, 60)
    small = cx.Complex(tmp_path, "C2", sphere)
    return Duality([small], table, ORDERS if orders else None)


def run(
    rule: Duality, pages: str = "3", **known: ct.Verdict
) -> tuple[Counter[str], ct.Verdict]:
    ledger = object.__new__(cx.RuleM)
    ledger.sphere, ledger.complexes = rule.s, [rule.products, rule]
    ledger.tally, ledger.checked = Counter(), False
    ledger.mortal, ledger.homotopy = {}, None
    out = {
        (Y, 0): DIES,
        (A, 0): known.get("a", CYCLE),
        (E, 0): ct.Verdict("open", "-", "", pages),
        (T, 0): CYCLE,
    }
    if B in rule.s.ext.weight:
        out[B, 0] = CYCLE
    ledger.apply(out, 50)
    return ledger.tally, out[E, 0]


def test_a_product_survives_though_one_factor_does_not(tmp_path: Path) -> None:
    rule = setting(tmp_path)
    _, found = run(rule)
    assert (found.status, found.rule) == ("survives", "F")
    assert rule.life(rule.complexes[0], (A, 0)) == (FOREVER, None)


def test_the_other_factor_must_be_killed_by_h(tmp_path: Path) -> None:
    rule = setting(tmp_path, more={(8, 4, 0): 5}, h0={A: (8, 4, 0)})
    assert run(rule)[1].status == "open"


def test_a_lift_that_may_die_unseen_speaks_up_to_that_page(
    tmp_path: Path,
) -> None:
    """d_3(z) = j(u) may happen, u zero modulo tau. Then <j(y), j(u)> = 0, so d_3(e) = 0, but nothing follows for d_4."""
    more = {U: 5, (22, 8, 0): 13}
    rule = setting(tmp_path, more=more, unseen=(U,))
    _, found = run(rule, "3,4")
    assert (found.status, found.pages) == ("open", "4")


def test_a_differential_on_the_image_of_y_ends_it(tmp_path: Path) -> None:
    more = {V: 8}
    rule = setting(tmp_path, more=more, differentials={(15, 1, 8): "3 b"})
    assert rule.end(rule.complexes[0], (Y, 0)) == 2
    assert run(rule)[1].status == "open"


def test_what_is_known_up_to_a_page_ends_there(tmp_path: Path) -> None:
    rule = setting(tmp_path, through="2")
    assert rule.end(rule.complexes[0], (Y, 0)) == 2
    assert run(rule)[1].status == "open"


def test_a_published_order_is_used_only_on_request(tmp_path: Path) -> None:
    for name, orders, status in (("n", False, "open"), ("y", True, "survives")):
        (tmp_path / name).mkdir()
        rule = setting(tmp_path / name, more={V: 8}, unseen=(V,), orders=orders)
        found = run(rule)[1]
        assert found.status == status
    assert found.rule == "O"
    assert ct.rests_on(found, "x") == "x"
    assert ct.RULE_RESTS_ON["O"].endswith("orders")


def test_an_order_that_the_tables_deny_stops_the_program(
    tmp_path: Path,
) -> None:
    rule = setting(
        tmp_path,
        more={V: 8},
        differentials={(15, 1, 8): "3 b"},
        orders=True,
    )
    with pytest.raises(ArithmeticError, match="2 sigma"):
        run(rule)


def test_a_known_differential_is_multiplied_by_y(tmp_path: Path) -> None:
    rule = setting(tmp_path, more={B: 5}, differentials={(9, 3, 5): "3 t"})
    a = ct.Verdict("dies", "B1", "d_3(x) = 7.6.0")
    # d_3(z) lies over d_3(a) in the cofibre of 2
    _, found = run(rule, a=a)
    assert (found.status, found.rule) == ("dies", "F")
    assert found.detail == "d_3(x) = 22.7.0"


def test_a_target_that_may_be_hit_earlier_gives_no_product(
    tmp_path: Path,
) -> None:
    """d_3(a) = b holds up to the target of a d_2 from (8, 4), so y b may be the wrong class."""
    more = {B: 5, (8, 4, 0): 5}
    rule = setting(tmp_path, more=more, differentials={(9, 3, 5): "3 t"})
    a = ct.Verdict("dies", "B1", "d_3(x) = 7.6.0")
    assert run(rule, a=a)[1].status == "open"


def test_the_lift_speaks_no_further_than_the_program(tmp_path: Path) -> None:
    """The differentials of the lift are known through page 2, so d_3(z) may be anything over 0, and d_4(e) stays open."""
    more = {(22, 8, 0): 13}
    rule = setting(tmp_path, more=more, through="2")
    m = rule.complexes[0]
    del m.through[15, 1, 8]  # j(y) is known to be a permanent cycle
    _, found = run(rule, "3,4")
    assert rule.life(m, (A, 0)) == (3, None)
    assert (found.status, found.pages) == ("open", "4")


def test_the_rest_of_the_product_must_be_a_permanent_cycle(
    tmp_path: Path,
) -> None:
    """y a = e + c says something about e only if c is known to be a permanent cycle."""
    c = (23, 4, 1)
    rule = setting(tmp_path, more={c: 13})
    rule.products.table["y", A] = "0+1"
    _, found = run(rule)
    assert found.status == "open"
