"""The index rules of every atlas kind (scripts/atlas/kinds.py) against cells worked out by hand.

Each kind has one cell whose indices are all different, so that an exchanged or wrongly signed index shows; the numbers
come from the definitions in SPEC §2.1-2.3 and §1.3, not from the code."""

from __future__ import annotations

from typing import Any

import pytest
from atlas.kinds import (
    GROUPS,
    INFTY,
    KINDS,
    MAPS,
    WITH_STABLE_ROW,
    transform,
)

MOT: Any = ({"p": 5, "q": 2}, {"a": 9, "b": 3})
MOT_AT = {"p": 5, "q": 2, "a": 9, "b": 3, "s": 3, "w": 2, "k": 4, "t": 1}
STAB: Any = ({}, {"s": 7, "w": 3})
TMF: Any = ({"e": 3}, {"k": 7})
CL: Any = ({"n": 4}, {"i": 7})
SO_INF: Any = ({"n": INFTY}, {"i": 7})
# π_{7,3} of a split group of size 4: the third contraction of π₄
SPLIT: Any = ({"n": 4}, {"a": 7, "b": 3})

# kind: a cell, its coordinates, where each view of the grid puts it (x, y), the sphere and the group in LaTeX
CELLS: dict[str, tuple[Any, dict[str, int], dict[str, Any], str, str]] = {
    "motivic_unstable": (
        MOT,
        {**MOT_AT, "m": 3},
        {"mw": (3, 1), "top": (4, 1)},
        "S^{5,2}",
        r"\pi_{9,3}(S^{5,2})",
    ),
    "motivic_stable": (
        STAB,
        {"s": 7, "w": 3, "m": 4},
        {"mw": (4, 3), "top": (7, 3)},
        r"\mathbb{1}",
        r"\pi_{7,3}(\mathbb{1})",
    ),
    "classical_unstable": (
        CL,
        {"n": 4, "i": 7, "k": 3},
        {"stem": (3, 4)},
        "S^{4}",
        r"\pi_{7}(S^{4})",
    ),
    "classical_stable": (
        ({}, {"k": 3}),
        {"k": 3, "row": 0},
        {"stem": (3, 0)},
        r"\mathbb{S}",
        r"\pi^s_{3}",
    ),
    "eta_periodic": (
        ({}, {"m": 3}),
        {"m": 3, "row": 0},
        {"stem": (3, 0)},
        r"\mathbb{1}[\eta^{-1}]",
        r"\pi_{3}(\mathbb{1}[\eta^{-1}])",
    ),
    "c2_unstable": (
        MOT,
        {**MOT_AT, "m": 3},
        {"mw": (3, 1), "top": (4, 1)},
        r"S^{3+2\sigma}",
        r"\pi^{C_2}_{6+3\sigma}(S^{3+2\sigma})",
    ),
    "c2_stable": (
        STAB,
        {"s": 7, "w": 3, "m": 4},
        {"mw": (4, 3), "top": (7, 3)},
        r"\mathbb{S}_{C_2}",
        r"\pi^{C_2}_{7,3}",
    ),
    "etale": (
        CL,
        {"n": 4, "i": 7, "k": 3},
        {"stem": (3, 4)},
        r"(S^{4})^\wedge_\ell",
        r"\pi_{7}((S^{4})^\wedge_\ell)",
    ),
    "classical_spectra": (
        TMF,
        {"e": 3, "k": 7, "row": 3},
        {"stem": (7, 3)},
        r"\mathrm{tmf}",
        r"\pi_{7}(\mathrm{tmf})",
    ),
    "motivic_spectra": (
        ({"e": 1}, {"s": 9, "w": 4}),
        {"e": 1, "s": 9, "w": 4, "m": 5},
        {"mw": (5, 4), "top": (9, 4)},
        r"\mathbf{kq}",
        r"\pi_{9,4}(\mathbf{kq})",
    ),
    "classical_exceptional": (
        CL,
        {"n": 4, "i": 7, "group": 2},  # F₄ is in the second row
        {"rank": (7, 2)},
        "F_{4}",
        r"\pi_{7}(F_{4})",
    ),
    **{
        kind: (
            CL,
            {"n": 4, "i": 7},
            {"rank": (7, 4)},
            f"\\operatorname{{{name}}}(4)",
            f"\\pi_{{7}}(\\operatorname{{{name}}}(4))",
        )
        for kind, name in [
            ("classical_su", "SU"),
            ("classical_so", "SO"),
            ("classical_sp", "Sp"),
        ]
    },
    **{
        kind: (
            SPLIT,
            {"n": 4, "a": 7, "b": 3, "i": 4},
            {"deg": (4, 3)},
            name,
            f"\\pi_{{7,3}}({name})",
        )
        for kind, name in [
            ("motivic_sl", r"\operatorname{SL}_{4}"),
            ("motivic_sp", r"\operatorname{Sp}_{4}"),
            ("motivic_spin", r"\operatorname{Spin}_{4}"),
            ("motivic_exceptional", "F_{4}"),
        ]
    },
    **{
        kind: (
            SPLIT,
            {"n": 4, "a": 7, "b": 3, "i": 4},
            {"deg": (4, 3)},
            name,
            f"\\pi^{{C_2}}_{{4+3\\sigma}}({name})",
        )
        for kind, name in [
            ("c2_su", r"\operatorname{SU}(4)"),
            ("c2_spin", r"\operatorname{Spin}(4)"),
            ("c2_sp", r"\operatorname{Sp}(4)"),
            ("c2_exceptional", "F_{4}"),
        ]
    },
}


@pytest.mark.parametrize("kind", sorted(KINDS))
def test_a_cell_of_each_kind(kind: str) -> None:
    (t, s), coords, places, sphere, group = CELLS[kind]
    k = KINDS[kind]
    assert k.coords(t, s) == coords
    assert {m: tuple(coords[c] for c in k.modes[m]) for m in k.modes} == places
    assert (k.sphere_tex(t), k.group_tex(t, s)) == (sphere, group)
    assert k.vanishing_names == set(coords) - {"row", "group"}
    # a page per target where target and source have more than two indices together, one table for all otherwise
    assert k.paged == (len(t) + len(s) > 2 and bool(t))


# S^{p,q} needs p >= q >= 0 and a circle, the source a >= b >= 0 (SPEC §2.1); S^n and G(n) need n >= 1, pi_i needs i >= 0
EDGES: dict[tuple[str, ...], tuple[list[Any], list[Any]]] = {
    ("p", "q", "a", "b"): (
        [(1, 0, 0, 0), (1, 1, 0, 0), (2, 1, 1, 1)],
        [
            (0, 0, 1, 0),
            (1, 2, 1, 0),
            (1, -1, 1, 0),
            (2, 1, 0, 1),
            (2, 1, 1, -1),
            (2, 1, -1, -1),
        ],
    ),
    ("n", "i"): ([(1, 0), (1, 1), (2, 0)], [(0, 1), (0, 0), (1, -1)]),
    # by rank: G₂, F₄, E₆, E₇, E₈
    ("classical_exceptional",): (
        [(2, 0), (4, 3), (6, 1), (7, 1), (8, 1)],
        [(1, 3), (3, 3), (5, 3), (9, 3), (2, -1)],
    ),
    # by number: ko, ku, tmf, 100 + p for the K(1)-local sphere at p; the degree may be negative
    ("classical_spectra",): (
        [(1, 0), (2, 3), (3, -1), (102, -1), (107, 0)],
        [(0, 1), (4, 1), (100, 1), (111, 1)],
    ),
    # by number: kq, kgl; any weight
    ("motivic_spectra",): ([(1, 0, 0), (2, 3, -1)], [(0, 1, 0), (3, 1, 0)]),
    # the split groups: any size for SL, even sizes for Sp, the ranks for the exceptional ones
    ("motivic_sl",): (
        [(1, 0, 0), (2, 1, 1), (INFTY, 3, 0)],
        [(0, 1, 0), (2, 0, 1), (2, 1, -1)],
    ),
    ("motivic_sp",): (
        [(2, 0, 0), (4, 1, 1), (INFTY, 3, 0)],
        [(0, 1, 0), (3, 1, 0), (4, 0, 1), (4, 1, -1)],
    ),
    ("motivic_spin",): (
        [(3, 0, 0), (4, 1, 1), (INFTY, 3, 0)],
        [(2, 1, 0), (0, 1, 0), (4, 0, 1), (4, 1, -1)],
    ),
    ("motivic_exceptional",): (
        [(2, 0, 0), (4, 3, 1), (6, 1, 0), (7, 1, 1), (8, 1, 0)],
        [(3, 1, 0), (5, 1, 0), (2, 0, 1), (2, 1, -1)],
    ),
    **{
        (kind,): (
            [(least, 0, 0), (4, 1, 1), (INFTY, 3, 0)],
            [(least - 1, 1, 0), (4, 0, 1), (4, 1, -1)],
        )
        for kind, least in [("c2_su", 1), ("c2_spin", 3), ("c2_sp", 1)]
    },
    ("c2_exceptional",): (
        [(2, 0, 0), (4, 3, 1), (8, 1, 0)],
        [(3, 1, 0), (5, 1, 0), (2, 0, 1), (2, 1, -1)],
    ),
    ("s", "w"): ([(-3, -5), (0, 0), (2, 7)], []),
    ("k",): ([(-2,), (0,)], []),
    ("m",): ([(-2,), (0,)], []),
}


@pytest.mark.parametrize("kind", sorted(KINDS))
def test_which_cells_exist(kind: str) -> None:
    k = KINDS[kind]
    exist, not_there = EDGES.get((kind,)) or EDGES[(*k.target, *k.source)]

    def valid(v: tuple[int, ...]) -> bool:
        n = len(k.target)
        return k.valid(
            dict(zip(k.target, v[:n], strict=True)),
            dict(zip(k.source, v[n:], strict=True)),
        )

    assert [v for v in exist if not valid(v)] == []
    assert [v for v in not_there if valid(v)] == []


@pytest.mark.parametrize(
    ("p", "q", "tex"),
    [
        (2, 0, "S^{2}"),
        (1, 1, r"S^{\sigma}"),
        (2, 1, r"S^{1+\sigma}"),
        (3, 3, r"S^{3\sigma}"),
    ],
)
def test_representation_spheres(p: int, q: int, tex: str) -> None:
    assert KINDS["c2_unstable"].sphere_tex({"p": p, "q": q}) == tex


# where each map sends the cell above
IMAGES: dict[tuple[str, str], Any] = {
    ("complex_betti", "motivic_unstable"): ({"n": 5}, {"i": 9}),
    ("complex_betti", "motivic_stable"): ({}, {"k": 7}),
    ("real_betti", "motivic_unstable"): ({"n": 3}, {"i": 6}),
    ("real_betti", "motivic_stable"): ({}, {"k": 4}),
    ("c2_betti", "motivic_unstable"): MOT,
    ("c2_betti", "motivic_stable"): STAB,
    ("etale", "motivic_unstable"): ({"n": 5}, {"i": 9}),
    ("eta_periodization", "motivic_stable"): ({}, {"m": 4}),
    ("stabilization", "motivic_unstable"): ({}, {"s": 4, "w": 1}),
    ("stabilization", "c2_unstable"): ({}, {"s": 4, "w": 1}),
    ("stabilization", "classical_unstable"): ({}, {"k": 3}),
    ("fixed_points", "c2_unstable"): ({"n": 3}, {"i": 6}),
    ("fixed_points", "c2_stable"): ({}, {"k": 4}),
    ("underlying", "c2_unstable"): ({"n": 5}, {"i": 9}),
    ("underlying", "c2_stable"): ({}, {"k": 7}),
    ("completion", "classical_unstable"): CL,
    # SU(4) acts on S^7, SO(4) on S^3, Sp(4) on S^15; J: pi_7(SO(4)) -> pi_11(S^4); Spin(6) = SU(4)
    ("evaluation", "classical_su"): ({"n": 7}, {"i": 7}),
    ("evaluation", "classical_so"): ({"n": 3}, {"i": 7}),
    ("evaluation", "classical_sp"): ({"n": 15}, {"i": 7}),
    ("j_homomorphism", "classical_so"): ({"n": 4}, {"i": 11}),
    ("covering", "classical_su"): ({"n": 6}, {"i": 7}),
    ("covering", "classical_sp"): None,  # Spin(m) = Sp(n) for n <= 2 only
    ("evaluation", "classical_exceptional"): None,  # G₂ only
    ("inclusion", "classical_exceptional"): None,  # G₂ only
    ("inclusion", "classical_su"): None,  # SU(3) only
    ("inclusion", "classical_so"): None,  # Spin(9) only
    ("stable_j_homomorphism", "classical_so"): None,  # from n = ∞ only
    ("unit_ko", "classical_stable"): ({"e": 1}, {"k": 3}),
    ("unit_ku", "classical_stable"): ({"e": 2}, {"k": 3}),
    ("unit_tmf", "classical_stable"): ({"e": 3}, {"k": 3}),
    **{
        (f"unit_k1_{p}", "classical_stable"): ({"e": 100 + p}, {"k": 3})
        for p in (2, 3, 5, 7)
    },
    ("complexification", "classical_spectra"): None,  # from ko only
    ("tmf_to_ko", "classical_spectra"): ({"e": 1}, {"k": 7}),
    ("unit_kq", "motivic_stable"): ({"e": 1}, {"s": 7, "w": 3}),
    ("forgetful", "motivic_spectra"): ({"e": 2}, {"s": 9, "w": 4}),
    ("complex_betti", "motivic_spectra"): ({"e": 1}, {"k": 9}),
    **{("stabilization", g): ({"n": INFTY}, {"i": 7}) for g in GROUPS},
    # SL₄ and Sp₄ both have the first column in A⁴∖0 = S^{7,4}; Sp₄(ℂ) is homotopy equivalent to Sp(2)
    ("stabilization", "motivic_sl"): ({"n": INFTY}, SPLIT[1]),
    ("stabilization", "motivic_sp"): ({"n": INFTY}, SPLIT[1]),
    ("evaluation", "motivic_sl"): ({"p": 7, "q": 4}, SPLIT[1]),
    ("evaluation", "motivic_sp"): ({"p": 7, "q": 4}, SPLIT[1]),
    ("evaluation", "motivic_exceptional"): None,  # G₂ only
    # the complex points with conjugation, their fixed points and the first columns
    ("c2_betti", "motivic_sl"): SPLIT,
    ("c2_betti", "motivic_spin"): SPLIT,
    ("c2_betti", "motivic_sp"): ({"n": 2}, SPLIT[1]),
    ("c2_betti", "motivic_exceptional"): SPLIT,
    **{
        ("underlying", kind): ({"n": 4}, {"i": 7})
        for kind in ("c2_su", "c2_spin", "c2_sp", "c2_exceptional")
    },
    ("fixed_points", "c2_su"): ({"n": 4}, {"i": 4}),
    ("fixed_points", "c2_sp"): ({"n": 4}, {"i": 4}),
    ("evaluation", "c2_su"): ({"p": 7, "q": 4}, SPLIT[1]),
    ("evaluation", "c2_sp"): ({"p": 15, "q": 8}, SPLIT[1]),
    ("inclusion", "c2_su"): ({"n": 6}, SPLIT[1]),
    ("inclusion", "c2_sp"): None,  # Sp(1) and Sp(2) only
    **{
        ("stabilization", kind): ({"n": INFTY}, SPLIT[1])
        for kind in ("c2_su", "c2_spin", "c2_sp")
    },
    # Spin₄/Spin₃ = Q₃; Spin₅ = Sp₄, Spin₆ = SL₄; G₂ → Spin₇
    ("stabilization", "motivic_spin"): ({"n": INFTY}, SPLIT[1]),
    ("evaluation", "motivic_spin"): ({"p": 3, "q": 2}, SPLIT[1]),
    ("complex_betti", "motivic_spin"): ({"n": 4}, {"i": 7}),
    ("inclusion", "motivic_sl"): ({"n": 6}, SPLIT[1]),
    ("inclusion", "motivic_sp"): ({"n": 5}, SPLIT[1]),
    ("inclusion", "motivic_exceptional"): None,  # G₂ only
    ("complex_betti", "motivic_sl"): ({"n": 4}, {"i": 7}),
    ("complex_betti", "motivic_sp"): ({"n": 2}, {"i": 7}),
    ("complex_betti", "motivic_exceptional"): ({"n": 4}, {"i": 7}),
}
# ... and the cells on which the maps of the groups behave differently
MORE: list[tuple[str, str, Any, Any]] = [
    (
        "complexification",
        "classical_spectra",
        ({"e": 1}, {"k": 7}),
        ({"e": 2}, {"k": 7}),
    ),
    ("tmf_to_ko", "classical_spectra", ({"e": 1}, {"k": 7}), None),
    ("covering", "classical_sp", ({"n": 1}, {"i": 7}), ({"n": 3}, {"i": 7})),
    ("covering", "classical_sp", ({"n": 2}, {"i": 7}), ({"n": 5}, {"i": 7})),
    ("covering", "classical_su", ({"n": 3}, {"i": 7}), None),
    # SU(3) → G₂ → S⁶, G₂ → Spin(7), Spin(9) → F₄
    ("inclusion", "classical_su", ({"n": 3}, {"i": 7}), ({"n": 2}, {"i": 7})),
    (
        "evaluation",
        "classical_exceptional",
        ({"n": 2}, {"i": 7}),
        ({"n": 6}, {"i": 7}),
    ),
    (
        "inclusion",
        "classical_exceptional",
        ({"n": 2}, {"i": 7}),
        ({"n": 7}, {"i": 7}),
    ),
    ("inclusion", "classical_so", ({"n": 9}, {"i": 7}), ({"n": 4}, {"i": 7})),
    ("stable_j_homomorphism", "classical_so", SO_INF, ({}, {"k": 7})),
    ("j_homomorphism", "classical_so", SO_INF, None),
    ("evaluation", "classical_so", SO_INF, None),
    ("stabilization", "classical_so", SO_INF, None),
    *[
        ("evaluation", "motivic_spin", ({"n": n}, SPLIT[1]), out)
        for n, out in [
            (3, None),
            (7, ({"p": 6, "q": 3}, SPLIT[1])),
            (8, ({"p": 7, "q": 4}, SPLIT[1])),
        ]
    ],
    ("inclusion", "motivic_sl", ({"n": 2}, SPLIT[1]), ({"n": 3}, SPLIT[1])),
    (
        "inclusion",
        "motivic_exceptional",
        ({"n": 2}, SPLIT[1]),
        ({"n": 7}, SPLIT[1]),
    ),
    # G₂/SL₃ = S^{6,3}; the stable group goes to the stable group, and has no first column
    (
        "evaluation",
        "motivic_exceptional",
        ({"n": 2}, SPLIT[1]),
        ({"p": 6, "q": 3}, SPLIT[1]),
    ),
    *[
        (m, k, ({"n": INFTY}, SPLIT[1]), out)
        for k in ("motivic_sl", "motivic_sp", "motivic_spin")
        for m, out in [
            ("stabilization", None),
            ("evaluation", None),
            ("complex_betti", ({"n": INFTY}, {"i": 7})),
        ]
    ],
]


def test_the_kinds_with_a_stable_row() -> None:
    assert {k for m, k in MAPS if m == "stabilization"} - {
        "motivic_unstable",
        "c2_unstable",
        "classical_unstable",
    } == WITH_STABLE_ROW


def test_every_map_has_a_case() -> None:
    assert set(IMAGES) == set(MAPS)


@pytest.mark.parametrize(
    ("map_kind", "kind", "cell", "image"),
    [(m, k, CELLS[k][0], out) for (m, k), out in IMAGES.items()] + MORE,
)
def test_where_a_map_sends_a_cell(
    map_kind: str, kind: str, cell: Any, image: Any
) -> None:
    assert transform(map_kind, kind, MAPS[map_kind, kind][0], *cell) == image


def test_fixed_points_of_sp_skip_degree_one() -> None:
    """Sp(n) has the fixed points U(n); pi_1(U(n)) = Z is not pi_1(SU(n)) = 0."""
    _, send = MAPS["fixed_points", "c2_sp"]
    assert send({"n": 3}, {"a": 2, "b": 1}) is None
    assert send({"n": 3}, {"a": 3, "b": 1}) == ({"n": 3}, {"i": 2})
