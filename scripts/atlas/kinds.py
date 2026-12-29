"""Kinds of atlases (SPEC §1.3): index names, coordinates, validity, grid axes, notation.

An atlas in the YAML names its kind; the kind fixes how a cell is indexed. A cell is
(target, source) with integer indices. The target is a sphere, the size of a classical group (SU(n), SO(n),
Sp(n): the groups that act on spheres, SPEC §2.10; the split SL_n, Sp_n and Spin_n, §2.13, §2.14; SU(n), Spin(n), Sp(n)
with an involution, §2.15) or the rank of an exceptional
group (SPEC §2.12), or the number of a spectrum (SPEC §2.8); stable kinds have no target (the sphere spectrum).
Maps between atlases (realizations, stabilization, fixed points, completion) transform indices by
`transform(map_kind, from_kind, to_kind, target, source)`.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass, field, replace
from typing import Any

import deal

Idx = dict[str, int]

# The size n of the stable groups SU = SU(∞), SO(∞), Sp(∞) (SPEC §2.11): an integer above every window, so that a
# region such as `i < n - 1` holds there as it should. Outside this package it is written "inf" (`shown_index`).
INFTY = 10**6


def shown_index(x: int) -> int | str:
    return "inf" if x == INFTY else x


def shown_indices(d: Idx) -> dict[str, int | str]:
    """Indices as the bundle and the data files give them."""
    return {k: shown_index(v) for k, v in d.items()}


@dataclass(frozen=True)
class Kind:
    target: tuple[
        str, ...
    ]  # index names of the target sphere ((), for stable kinds)
    source: tuple[str, ...]  # index names of the source
    coords: Callable[[Idx, Idx], Idx]
    valid: Callable[[Idx, Idx], bool]
    modes: dict[
        str, tuple[str, str]
    ]  # grid mode -> (x coordinate, y coordinate)
    mode_labels: dict[str, tuple[str, str]]
    paged: bool  # one grid page per target sphere (else one page per atlas)
    sphere_tex: Callable[[Idx], str]
    group_tex: Callable[[Idx, Idx], str]
    vanishing_names: frozenset[
        str
    ]  # names usable in `where` of rules for this kind
    # headings of the rows that are not headed by their number
    row_names: dict[int, str] = field(default_factory=dict)
    # the pages whose address has a name and not the number of the target
    page_names: dict[int, str] = field(default_factory=dict)


def _mot_coords(t: Idx, s: Idx) -> Idx:
    p, q, a, b = t["p"], t["q"], s["a"], s["b"]
    return {
        "p": p,
        "q": q,
        "a": a,
        "b": b,
        "s": p - q,
        "w": q,
        "k": a - p,
        "t": b - q,
        "m": (a - p) - (b - q),
    }


def _stab_coords(t: Idx, s: Idx) -> Idx:
    return {"s": s["s"], "w": s["w"], "m": s["s"] - s["w"]}


def _cl_coords(t: Idx, s: Idx) -> Idx:
    return {"n": t["n"], "i": s["i"], "k": s["i"] - t["n"]}


def _cls_coords(t: Idx, s: Idx) -> Idx:
    return {"k": s["k"], "row": 0}


def _eta_coords(t: Idx, s: Idx) -> Idx:
    return {"m": s["m"], "row": 0}


def _group_coords(t: Idx, s: Idx) -> Idx:
    return {"n": t["n"], "i": s["i"]}


def _rep(n: int, m: int) -> str:
    if m == 0:
        return str(n)
    sig = r"\sigma" if m == 1 else f"{m}\\sigma"
    return sig if n == 0 else f"{n}+{sig}"


def _rep_of(p: int | str, q: int | str) -> str:
    """The representation of p - q trivial and q sign summands; the indices of a rule can be expressions."""
    try:
        return _rep(int(p) - int(q), int(q))
    except ValueError:
        return f"({p}-{q})+{q}\\sigma"


MOTIVIC_MODES = {"mw": ("m", "t"), "top": ("k", "t")}
MOTIVIC_LABELS = {
    "mw": ("Milnor–Witt stem m = (a − b) − (p − q)", "weight shift t = b − q"),
    "top": ("topological stem k = a − p", "weight shift t = b − q"),
}
STABLE_MODES = {"mw": ("m", "w"), "top": ("s", "w")}
STABLE_LABELS = {
    "mw": ("Milnor–Witt stem m = s − w", "weight w"),
    "top": ("stem s", "weight w"),
}

# the classical groups: kind -> (name in LaTeX, dimension d of the division algebra). G(n) acts transitively on the
# sphere S^{dn-1} with stabilizer G(n-1), so π_i(G(n-1)) → π_i(G(n)) is an isomorphism for i < dn - 2
GROUPS: dict[str, tuple[str, int]] = {
    "classical_su": (r"\operatorname{SU}", 2),
    "classical_so": (r"\operatorname{SO}", 1),
    "classical_sp": (r"\operatorname{Sp}", 4),
}


def _group_kind(name: str) -> Kind:
    """π_i(G(n)) at the identity: one row per n, one column per degree i; the stable group G = G(∞) has a row too."""

    def group(t: Idx) -> str:
        return name if t["n"] == INFTY else f"{name}({t['n']})"

    return Kind(
        target=("n",),
        source=("i",),
        coords=_group_coords,
        valid=lambda t, s: t["n"] >= 1 and s["i"] >= 0,
        modes={"rank": ("i", "n")},
        mode_labels={"rank": ("degree i", "size n of the matrices")},
        paged=False,
        sphere_tex=group,
        group_tex=lambda t, s: f"\\pi_{{{s['i']}}}({group(t)})",
        vanishing_names=frozenset({"n", "i"}),
    )


# the compact, simply connected exceptional groups by rank, which determines the group: G_2, F_4, E_6, E_7, E_8
EXCEPTIONAL = {2: "G", 4: "F", 6: "E", 7: "E", 8: "E"}
# their pages: /motivic-exceptional/s/g2/
EXCEPTIONAL_PAGES = {n: f"{x.lower()}{n}" for n, x in EXCEPTIONAL.items()}
_EXCEPTIONAL_ROW = {n: row for row, n in enumerate(EXCEPTIONAL, start=1)}


def _exceptional_tex(t: Idx) -> str:
    return f"{EXCEPTIONAL.get(t['n'], 'X')}_{{{t['n']}}}"


# the split groups as motivic spaces (SPEC §2.13): kind -> (name in LaTeX, whether the size must be even). The target
# of SL and Sp is the size of the matrices, so Sp₄ has n = 4; that of Spin is the rank of the quadratic form; that of the
# exceptional groups is the rank
MOTIVIC_GROUPS: dict[str, tuple[str, bool]] = {
    "motivic_sl": (r"\operatorname{SL}", False),
    "motivic_sp": (r"\operatorname{Sp}", True),
    "motivic_spin": (r"\operatorname{Spin}", False),
}
# the compact groups with the involution of the split form (SPEC §2.15); n counts as for the compact groups, so the
# complex points of the split Sp₄ are Sp(2)
C2_GROUPS: dict[str, str] = {
    "c2_su": r"\operatorname{SU}",
    "c2_spin": r"\operatorname{Spin}",
    "c2_sp": r"\operatorname{Sp}",
}
# the kinds with a row for the stable group, n = ∞
WITH_STABLE_ROW = frozenset({*GROUPS, *MOTIVIC_GROUPS, *C2_GROUPS})


# the spectra of the atlas `classical_spectra` (SPEC §2.8): number -> (name in LaTeX, heading of the row). The numbers
# are part of the addresses and stay as they are; the K(1)-local sphere at the prime p has the number 100 + p
K1_LOCAL = 100
SPECTRA: dict[int, tuple[str, str]] = {
    1: (r"\mathrm{ko}", "ko"),
    2: (r"\mathrm{ku}", "ku"),
    3: (r"\mathrm{tmf}", "tmf"),
    **{
        K1_LOCAL + p: (rf"L_{{K(1)}}\mathbb{{S}}_{{({p})}}", f"K(1), p={p}")
        for p in (2, 3, 5, 7)
    },
}
_SPECTRUM_ROW = {e: row for row, e in enumerate(SPECTRA, start=1)}


def _spectrum_tex(t: Idx) -> str:
    return SPECTRA.get(t["e"], (r"\mathrm{?}", ""))[0]


def complete_at(kind: str, t: Idx) -> int | None:
    """The prime at which the target of a cell is complete by its definition: the K(1)-local sphere at p. Its groups are
    ℤ_p-modules, and no value of them is a localized one (SPEC §2.8)."""
    e = t.get("e")
    if kind != "classical_spectra" or not isinstance(e, int):
        return None
    return e - K1_LOCAL if e in SPECTRA and e > K1_LOCAL else None


# the spectra of the atlas `motivic_spectra` (SPEC §2.9), one page for each: number -> its name in LaTeX. The numbers
# name the cells; complex realization keeps them: kq goes to ko (1), kgl to ku (2)
MOTIVIC_SPECTRA: dict[int, str] = {1: r"\mathbf{kq}", 2: r"\mathbf{kgl}"}


def _motivic_spectrum_tex(t: Idx) -> str:
    return MOTIVIC_SPECTRA.get(t["e"], r"\mathrm{?}")


def _mot_group_coords(t: Idx, s: Idx) -> Idx:
    return {
        "n": t["n"],
        "a": s["a"],
        "b": s["b"],
        "i": s["a"] - s["b"],
    }


def _motivic_group_kind(
    group: Callable[[Idx], str], size: Callable[[int], bool]
) -> Kind:
    """π_{a,b}(G), the b-fold contraction of the sheaf π_i(G), i = a - b: one page per group, i against b."""
    return Kind(
        target=("n",),
        source=("a", "b"),
        coords=_mot_group_coords,
        valid=lambda t, s: size(t["n"]) and s["a"] >= s["b"] >= 0,
        modes={"deg": ("i", "b")},
        mode_labels={"deg": ("degree i = a − b", "weight b")},
        paged=True,
        sphere_tex=group,
        group_tex=lambda t, s: f"\\pi_{{{s['a']},{s['b']}}}({group(t)})",
        vanishing_names=frozenset({"n", "a", "b", "i"}),
    )


def _c2_group_kind(
    group: Callable[[Idx], str], size: Callable[[int], bool]
) -> Kind:
    """π^{C₂}_{i+bσ}(G), i = a - b, with the grid of the split groups."""
    return replace(
        _motivic_group_kind(group, size),
        group_tex=lambda t, s: (
            f"\\pi^{{C_2}}_{{{_rep_of(s['a'], s['b'])}}}({group(t)})"
        ),
    )


def _compact_group(name: str) -> Callable[[Idx], str]:
    return lambda t: name if t["n"] == INFTY else f"{name}({t['n']})"


def _matrix_group(name: str) -> Callable[[Idx], str]:
    return lambda t: name if t["n"] == INFTY else f"{name}_{{{t['n']}}}"


KINDS: dict[str, Kind] = {
    **{kind: _group_kind(name) for kind, (name, _) in GROUPS.items()},
    "motivic_sl": _motivic_group_kind(
        _matrix_group(MOTIVIC_GROUPS["motivic_sl"][0]), lambda n: n >= 1
    ),
    "motivic_sp": _motivic_group_kind(
        _matrix_group(MOTIVIC_GROUPS["motivic_sp"][0]),
        lambda n: n >= 2 and n % 2 == 0,
    ),
    "motivic_spin": _motivic_group_kind(
        _matrix_group(MOTIVIC_GROUPS["motivic_spin"][0]), lambda n: n >= 3
    ),
    "motivic_exceptional": replace(
        _motivic_group_kind(_exceptional_tex, lambda n: n in EXCEPTIONAL),
        page_names=EXCEPTIONAL_PAGES,
    ),
    "c2_su": _c2_group_kind(
        _compact_group(C2_GROUPS["c2_su"]), lambda n: n >= 1
    ),
    "c2_spin": _c2_group_kind(
        _compact_group(C2_GROUPS["c2_spin"]), lambda n: n >= 3
    ),
    "c2_sp": _c2_group_kind(
        _compact_group(C2_GROUPS["c2_sp"]), lambda n: n >= 1
    ),
    "c2_exceptional": replace(
        _c2_group_kind(_exceptional_tex, lambda n: n in EXCEPTIONAL),
        page_names=EXCEPTIONAL_PAGES,
    ),
    "classical_exceptional": Kind(
        target=("n",),
        source=("i",),
        coords=lambda t, s: {
            **_group_coords(t, s),
            "group": _EXCEPTIONAL_ROW.get(t["n"], 0),
        },
        valid=lambda t, s: t["n"] in EXCEPTIONAL and s["i"] >= 0,
        modes={"rank": ("i", "group")},
        mode_labels={"rank": ("degree i", "group")},
        paged=False,
        sphere_tex=_exceptional_tex,
        group_tex=lambda t, s: f"\\pi_{{{s['i']}}}({_exceptional_tex(t)})",
        vanishing_names=frozenset({"n", "i"}),
        row_names={
            row: EXCEPTIONAL[n] + chr(ord("₀") + n)
            for n, row in _EXCEPTIONAL_ROW.items()
        },
    ),
    "classical_spectra": Kind(
        target=("e",),
        source=("k",),
        coords=lambda t, s: {
            "e": t["e"],
            "k": s["k"],
            "row": _SPECTRUM_ROW.get(t["e"], 0),
        },
        valid=lambda t, s: t["e"] in SPECTRA,
        modes={"stem": ("k", "row")},
        mode_labels={"stem": ("degree k", "spectrum")},
        paged=False,
        sphere_tex=_spectrum_tex,
        group_tex=lambda t, s: f"\\pi_{{{s['k']}}}({_spectrum_tex(t)})",
        vanishing_names=frozenset({"e", "k"}),
        row_names={row: SPECTRA[e][1] for e, row in _SPECTRUM_ROW.items()},
    ),
    "motivic_unstable": Kind(
        target=("p", "q"),
        source=("a", "b"),
        coords=_mot_coords,
        valid=lambda t, s: (
            t["p"] >= t["q"] >= 0 and t["p"] >= 1 and s["a"] >= s["b"] >= 0
        ),
        modes=MOTIVIC_MODES,
        mode_labels=MOTIVIC_LABELS,
        paged=True,
        sphere_tex=lambda t: f"S^{{{t['p']},{t['q']}}}",
        group_tex=lambda t, s: (
            f"\\pi_{{{s['a']},{s['b']}}}(S^{{{t['p']},{t['q']}}})"
        ),
        vanishing_names=frozenset(
            {"p", "q", "a", "b", "s", "w", "k", "t", "m"}
        ),
    ),
    "motivic_stable": Kind(
        target=(),
        source=("s", "w"),
        coords=_stab_coords,
        valid=lambda t, s: True,
        modes=STABLE_MODES,
        mode_labels=STABLE_LABELS,
        paged=False,
        sphere_tex=lambda t: r"\mathbb{1}",
        group_tex=lambda t, s: f"\\pi_{{{s['s']},{s['w']}}}(\\mathbb{{1}})",
        vanishing_names=frozenset({"s", "w", "m"}),
    ),
    "motivic_spectra": Kind(
        target=("e",),
        source=("s", "w"),
        coords=lambda t, s: {"e": t["e"], **_stab_coords({}, s)},
        valid=lambda t, s: t["e"] in MOTIVIC_SPECTRA,
        modes=STABLE_MODES,
        mode_labels=STABLE_LABELS,
        paged=True,
        sphere_tex=_motivic_spectrum_tex,
        group_tex=lambda t, s: (
            f"\\pi_{{{s['s']},{s['w']}}}({_motivic_spectrum_tex(t)})"
        ),
        vanishing_names=frozenset({"e", "s", "w", "m"}),
        page_names={1: "kq", 2: "kgl"},
    ),
    "classical_unstable": Kind(
        target=("n",),
        source=("i",),
        coords=_cl_coords,
        valid=lambda t, s: t["n"] >= 1 and s["i"] >= 0,
        modes={"stem": ("k", "n")},
        mode_labels={"stem": ("stem k = i − n", "sphere dimension n")},
        paged=False,
        sphere_tex=lambda t: f"S^{{{t['n']}}}",
        group_tex=lambda t, s: f"\\pi_{{{s['i']}}}(S^{{{t['n']}}})",
        vanishing_names=frozenset({"n", "i", "k"}),
    ),
    "classical_stable": Kind(
        target=(),
        source=("k",),
        coords=_cls_coords,
        valid=lambda t, s: True,
        modes={"stem": ("k", "row")},
        mode_labels={"stem": ("stem k", "")},
        paged=False,
        sphere_tex=lambda t: r"\mathbb{S}",
        group_tex=lambda t, s: f"\\pi^s_{{{s['k']}}}",
        vanishing_names=frozenset({"k"}),
    ),
    "eta_periodic": Kind(
        target=(),
        source=("m",),
        coords=_eta_coords,
        valid=lambda t, s: True,
        modes={"stem": ("m", "row")},
        mode_labels={"stem": ("Milnor–Witt stem m = s − w", "")},
        paged=False,
        sphere_tex=lambda t: r"\mathbb{1}[\eta^{-1}]",
        group_tex=lambda t, s: (
            f"\\pi_{{{s['m']}}}(\\mathbb{{1}}[\\eta^{{-1}}])"
        ),
        vanishing_names=frozenset({"m"}),
    ),
    "c2_unstable": Kind(
        target=("p", "q"),
        source=("a", "b"),
        coords=_mot_coords,
        valid=lambda t, s: (
            t["p"] >= t["q"] >= 0 and t["p"] >= 1 and s["a"] >= s["b"] >= 0
        ),
        modes=MOTIVIC_MODES,
        mode_labels=MOTIVIC_LABELS,
        paged=True,
        sphere_tex=lambda t: f"S^{{{_rep_of(t['p'], t['q'])}}}",
        group_tex=lambda t, s: (
            f"\\pi^{{C_2}}_{{{_rep_of(s['a'], s['b'])}}}(S^{{{_rep_of(t['p'], t['q'])}}})"
        ),
        vanishing_names=frozenset(
            {"p", "q", "a", "b", "s", "w", "k", "t", "m"}
        ),
    ),
    "c2_stable": Kind(
        target=(),
        source=("s", "w"),
        coords=_stab_coords,
        valid=lambda t, s: True,
        modes=STABLE_MODES,
        mode_labels=STABLE_LABELS,
        paged=False,
        sphere_tex=lambda t: r"\mathbb{S}_{C_2}",
        group_tex=lambda t, s: f"\\pi^{{C_2}}_{{{s['s']},{s['w']}}}",
        vanishing_names=frozenset({"s", "w", "m"}),
    ),
    "etale": Kind(
        target=("n",),
        source=("i",),
        coords=_cl_coords,
        valid=lambda t, s: t["n"] >= 1 and s["i"] >= 0,
        modes={"stem": ("k", "n")},
        mode_labels={"stem": ("stem k = i − n", "sphere dimension n")},
        paged=False,
        sphere_tex=lambda t: f"(S^{{{t['n']}}})^\\wedge_\\ell",
        group_tex=lambda t, s: (
            f"\\pi_{{{s['i']}}}((S^{{{t['n']}}})^\\wedge_\\ell)"
        ),
        vanishing_names=frozenset({"n", "i", "k"}),
    ),
}


def _evaluation(d: int) -> Callable[[Idx, Idx], tuple[Idx, Idx] | None]:
    return lambda t, s: (
        None if t["n"] == INFTY else ({"n": d * t["n"] - 1}, dict(s))
    )


def _into_stable_group(t: Idx, s: Idx) -> tuple[Idx, Idx] | None:
    return None if t["n"] == INFTY else ({"n": INFTY}, dict(s))


def _first_column(t: Idx, s: Idx) -> tuple[Idx, Idx] | None:
    n = t["n"]
    return None if n == INFTY else ({"p": 2 * n - 1, "q": n}, dict(s))


def _between(
    ranks: dict[int, int],
) -> Callable[[Idx, Idx], tuple[Idx, Idx] | None]:
    """A map that exists for single groups only: the index of its source -> that of its target."""
    return lambda t, s: (
        ({"n": ranks[t["n"]]}, dict(s)) if t["n"] in ranks else None
    )


# the maps that exist for single groups only, (map kind, from kind) -> the index of the source -> that of the target:
# Spin(3) = Sp(1), Spin(5) = Sp(2), Spin(6) = SU(4); SU(3) → G₂ → S⁶, G₂ → Spin(7), Spin(9) → F₄ (SPEC §2.12)
RANKS: dict[tuple[str, str], dict[int, int]] = {
    ("covering", "classical_sp"): {1: 3, 2: 5},
    ("covering", "classical_su"): {4: 6},
    ("evaluation", "classical_exceptional"): {2: 6},
    ("inclusion", "classical_su"): {3: 2},
    ("inclusion", "classical_so"): {9: 4},
    ("inclusion", "classical_exceptional"): {2: 7},
    # SL₂ = Spin₃, SL₄ = Spin₆, Sp₄ = Spin₅, G₂ → Spin₇
    ("inclusion", "motivic_sl"): {2: 3, 4: 6},
    ("inclusion", "motivic_sp"): {4: 5},
    ("inclusion", "motivic_exceptional"): {2: 7},
    ("inclusion", "c2_su"): {2: 3, 4: 6},
    ("inclusion", "c2_sp"): {1: 3, 2: 5},
}

# the unit maps from the sphere spectrum, map kind -> the number of the spectrum; and the maps between two spectra,
# map kind -> their numbers (SPEC §2.8)
UNITS: dict[str, int] = {
    "unit_ko": 1,
    "unit_ku": 2,
    "unit_tmf": 3,
    **{f"unit_k1_{e - K1_LOCAL}": e for e in SPECTRA if e > K1_LOCAL},
}
RING_MAPS: dict[str, tuple[int, int]] = {
    "complexification": (1, 2),
    "tmf_to_ko": (3, 1),
}


def _unit(e: int) -> Callable[[Idx, Idx], tuple[Idx, Idx] | None]:
    return lambda t, s: ({"e": e}, dict(s))


def _ring_map(e: int, f: int) -> Callable[[Idx, Idx], tuple[Idx, Idx] | None]:
    return lambda t, s: ({"e": f}, dict(s)) if t["e"] == e else None


# (map kind, from kind) -> (to kind, transform); the transform gives None where the map does not exist
MAPS: dict[
    tuple[str, str], tuple[str, Callable[[Idx, Idx], tuple[Idx, Idx] | None]]
] = {
    **{
        ("evaluation", kind): ("classical_unstable", _evaluation(d))
        for kind, (_, d) in GROUPS.items()
    },
    ("j_homomorphism", "classical_so"): (
        "classical_unstable",
        lambda t, s: (
            None if t["n"] == INFTY else (dict(t), {"i": s["i"] + t["n"]})
        ),
    ),
    # G(n) → G(∞), and J on the stable group SO
    **{
        ("stabilization", kind): (kind, _into_stable_group)
        for kind in WITH_STABLE_ROW
    },
    # the first column, onto 𝔸ⁿ∖0 = S^{2n-1,n}, for SLₙ and for Sp of size n
    **{
        ("evaluation", kind): ("motivic_unstable", _first_column)
        for kind in ("motivic_sl", "motivic_sp")
    },
    # Spin_n → Spin_n/Spin_{n-1} = Q_{n-1}, a sphere: Q_{2m-1} = S^{2m-1,m}, Q_{2m} = S^{2m,m}
    ("evaluation", "motivic_spin"): (
        "motivic_unstable",
        lambda t, s: (
            None
            if t["n"] == INFTY or t["n"] < 4
            else ({"p": t["n"] - 1, "q": t["n"] // 2}, dict(s))
        ),
    ),
    # the split G₂ → G₂/SL₃ = Q₆ ≃ S^{6,3}
    ("evaluation", "motivic_exceptional"): (
        "motivic_unstable",
        lambda t, s: ({"p": 6, "q": 3}, dict(s)) if t["n"] == 2 else None,
    ),
    # the complex points contract onto the compact form; the compact Sp(n) belongs to the size 2n
    ("complex_betti", "motivic_sl"): (
        "classical_su",
        lambda t, s: (dict(t), {"i": s["a"]}),
    ),
    ("complex_betti", "motivic_sp"): (
        "classical_sp",
        lambda t, s: (
            {"n": INFTY if t["n"] == INFTY else t["n"] // 2},
            {"i": s["a"]},
        ),
    ),
    # Spin(n) → SO(n) is a covering, an isomorphism on π_a for a ≥ 2
    ("complex_betti", "motivic_spin"): (
        "classical_so",
        lambda t, s: (dict(t), {"i": s["a"]}),
    ),
    **{
        ("inclusion", kind): (
            "motivic_spin",
            _between(RANKS["inclusion", kind]),
        )
        for kind in ("motivic_sl", "motivic_sp", "motivic_exceptional")
    },
    # the complex points with complex conjugation; without it, the compact group; on the fixed points SU(n) becomes SO(n),
    # and Sp(n) becomes U(n), which has the homotopy of SU(n) from degree 2 on
    ("c2_betti", "motivic_sl"): ("c2_su", lambda t, s: (dict(t), dict(s))),
    ("c2_betti", "motivic_spin"): ("c2_spin", lambda t, s: (dict(t), dict(s))),
    ("c2_betti", "motivic_sp"): (
        "c2_sp",
        lambda t, s: (
            {"n": INFTY if t["n"] == INFTY else t["n"] // 2},
            dict(s),
        ),
    ),
    ("c2_betti", "motivic_exceptional"): (
        "c2_exceptional",
        lambda t, s: (dict(t), dict(s)),
    ),
    **{
        ("underlying", kind): (to, lambda t, s: (dict(t), {"i": s["a"]}))
        for kind, to in (
            ("c2_su", "classical_su"),
            ("c2_spin", "classical_so"),
            ("c2_sp", "classical_sp"),
            ("c2_exceptional", "classical_exceptional"),
        )
    },
    ("fixed_points", "c2_su"): (
        "classical_so",
        lambda t, s: (dict(t), {"i": s["a"] - s["b"]}),
    ),
    # the fixed points of Sp(n) are U(n), whose pi_1 is Z and not that of SU(n)
    ("fixed_points", "c2_sp"): (
        "classical_su",
        lambda t, s: (
            None if s["a"] - s["b"] == 1 else (dict(t), {"i": s["a"] - s["b"]})
        ),
    ),
    ("evaluation", "c2_su"): ("c2_unstable", _first_column),
    ("evaluation", "c2_sp"): (
        "c2_unstable",
        lambda t, s: (
            None
            if t["n"] == INFTY
            else ({"p": 4 * t["n"] - 1, "q": 2 * t["n"]}, dict(s))
        ),
    ),
    **{
        ("inclusion", kind): ("c2_spin", _between(RANKS["inclusion", kind]))
        for kind in ("c2_su", "c2_sp")
    },
    ("complex_betti", "motivic_exceptional"): (
        "classical_exceptional",
        lambda t, s: (dict(t), {"i": s["a"]}),
    ),
    **{
        (kind, "classical_stable"): ("classical_spectra", _unit(e))
        for kind, e in UNITS.items()
    },
    **{
        (kind, "classical_spectra"): ("classical_spectra", _ring_map(e, f))
        for kind, (e, f) in RING_MAPS.items()
    },
    # the very effective K-theories (SPEC §2.9)
    ("unit_kq", "motivic_stable"): ("motivic_spectra", _unit(1)),
    ("forgetful", "motivic_spectra"): ("motivic_spectra", _ring_map(1, 2)),
    ("complex_betti", "motivic_spectra"): (
        "classical_spectra",
        lambda t, s: (dict(t), {"k": s["s"]}),
    ),
    ("stable_j_homomorphism", "classical_so"): (
        "classical_stable",
        lambda t, s: ({}, {"k": s["i"]}) if t["n"] == INFTY else None,
    ),
    ("covering", "classical_sp"): (
        "classical_so",
        _between(RANKS["covering", "classical_sp"]),
    ),
    ("covering", "classical_su"): (
        "classical_so",
        _between(RANKS["covering", "classical_su"]),
    ),
    ("evaluation", "classical_exceptional"): (
        "classical_unstable",
        _between(RANKS["evaluation", "classical_exceptional"]),
    ),
    ("inclusion", "classical_su"): (
        "classical_exceptional",
        _between(RANKS["inclusion", "classical_su"]),
    ),
    ("inclusion", "classical_so"): (
        "classical_exceptional",
        _between(RANKS["inclusion", "classical_so"]),
    ),
    ("inclusion", "classical_exceptional"): (
        "classical_so",
        _between(RANKS["inclusion", "classical_exceptional"]),
    ),
    ("complex_betti", "motivic_unstable"): (
        "classical_unstable",
        lambda t, s: ({"n": t["p"]}, {"i": s["a"]}),
    ),
    ("complex_betti", "motivic_stable"): (
        "classical_stable",
        lambda t, s: ({}, {"k": s["s"]}),
    ),
    ("real_betti", "motivic_unstable"): (
        "classical_unstable",
        lambda t, s: ({"n": t["p"] - t["q"]}, {"i": s["a"] - s["b"]}),
    ),
    ("real_betti", "motivic_stable"): (
        "classical_stable",
        lambda t, s: ({}, {"k": s["s"] - s["w"]}),
    ),
    ("c2_betti", "motivic_unstable"): (
        "c2_unstable",
        lambda t, s: (dict(t), dict(s)),
    ),
    ("c2_betti", "motivic_stable"): ("c2_stable", lambda t, s: ({}, dict(s))),
    ("etale", "motivic_unstable"): (
        "etale",
        lambda t, s: ({"n": t["p"]}, {"i": s["a"]}),
    ),
    ("eta_periodization", "motivic_stable"): (
        "eta_periodic",
        lambda t, s: ({}, {"m": s["s"] - s["w"]}),
    ),
    ("stabilization", "motivic_unstable"): (
        "motivic_stable",
        lambda t, s: ({}, {"s": s["a"] - t["p"], "w": s["b"] - t["q"]}),
    ),
    ("stabilization", "c2_unstable"): (
        "c2_stable",
        lambda t, s: ({}, {"s": s["a"] - t["p"], "w": s["b"] - t["q"]}),
    ),
    ("stabilization", "classical_unstable"): (
        "classical_stable",
        lambda t, s: ({}, {"k": s["i"] - t["n"]}),
    ),
    ("fixed_points", "c2_unstable"): (
        "classical_unstable",
        lambda t, s: ({"n": t["p"] - t["q"]}, {"i": s["a"] - s["b"]}),
    ),
    ("fixed_points", "c2_stable"): (
        "classical_stable",
        lambda t, s: ({}, {"k": s["s"] - s["w"]}),
    ),
    ("underlying", "c2_unstable"): (
        "classical_unstable",
        lambda t, s: ({"n": t["p"]}, {"i": s["a"]}),
    ),
    ("underlying", "c2_stable"): (
        "classical_stable",
        lambda t, s: ({}, {"k": s["s"]}),
    ),
    ("completion", "classical_unstable"): (
        "etale",
        lambda t, s: (dict(t), dict(s)),
    ),
}

# the maps that exist for single groups only
SINGLE_GROUPS = frozenset(RANKS) | {
    ("evaluation", "motivic_exceptional"),
    ("evaluation", "motivic_spin"),  # from Spin₄ on
    *((kind, "classical_spectra") for kind in RING_MAPS),
    ("forgetful", "motivic_spectra"),
}


def _lands(to_kind: str, out: tuple[Idx, Idx] | None) -> bool:
    if out is None:
        return True
    k = KINDS[to_kind]
    return set(out[0]) == set(k.target) and set(out[1]) == set(k.source)


def _stem(kind: str, t: Idx, s: Idx) -> tuple[int, ...]:
    """The stem of a cell: (a - p, b - q) unstable, (s, w) stable, i - n or k classically."""
    if kind in ("motivic_unstable", "c2_unstable"):
        return (s["a"] - t["p"], s["b"] - t["q"])
    if kind in ("motivic_stable", "c2_stable", "motivic_spectra"):
        return (s["s"], s["w"])
    if kind in ("classical_unstable", "etale"):
        return (s["i"] - t["n"],)
    if kind == "eta_periodic":
        return (s["m"],)
    if kind in GROUPS:
        return (s["i"],)
    if kind in MOTIVIC_GROUPS or kind in C2_GROUPS:
        return (s["a"], s["b"])
    return (s["k"],)


@deal.pre(
    lambda map_kind, from_kind, to_kind, t, s: (
        set(t) == set(KINDS[from_kind].target)
        and set(s) == set(KINDS[from_kind].source)
    )
)
@deal.ensure(
    lambda map_kind, from_kind, to_kind, t, s, result: _lands(to_kind, result)
)
@deal.ensure(
    lambda map_kind, from_kind, to_kind, t, s, result: (
        result is None
        or map_kind != "stabilization"
        or _stem(from_kind, t, s) == _stem(to_kind, *result)
    )
)
def transform(
    map_kind: str, from_kind: str, to_kind: str, t: Idx, s: Idx
) -> tuple[Idx, Idx] | None:
    hit = MAPS.get((map_kind, from_kind))
    if hit is None or hit[0] != to_kind:
        return None
    return hit[1](t, s)


def cell_key(t: Idx, s: Idx) -> tuple[Any, ...]:
    return (*sorted(t.items()), "|", *sorted(s.items()))
