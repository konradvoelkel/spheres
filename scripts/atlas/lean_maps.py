"""The maps of the atlas in Lean 4: each map's homomorphism between two cells, and what a map rule says of it.

`stab_classical` is the real stabilization `stabClassical`, `fixed_points_c2_unstable` the real fixed-point map
`c2FixedPoints`, `stab_c2` the real stabilization `c2Stab` (`EquivariantStable.lean`), `fixed_points_c2_stable` the
real fixed-point map `c2StableFixedPoints` (`EquivariantFixedPoints.lean`), `stab_motivic` the real stabilization
`motivicStab` (`MotivicStabilization.lean`, out of the abelian level) and, out of the sheaf of sets, the function
`motivicStabSet` (`MotivicStabilizationSet.lean`), stated like a map out of an unstable C₂ cell, `completion` the map `etaleCompletion` into the
homotopy groups `EtalePi` of the Bousfield–Kan completion (`BousfieldKan.lean`), `complex_unstable` and
`real_unstable` the real realizations `motivicComplex`, `motivicComplexGrp`, `motivicReal` and `motivicRealGrp`
(`RealizationMaps.lean`, `GroupRealization.lean`) and,
out of the sheaf of sets, the function `motivicComplexSet` (`ComplexRealizationSet.lean`);
a map out of an unstable C₂ cell is a function, stated only as bijective, injective or surjective, and so are
`fixed_points_c2su`, `fixed_points_c2sp`, `eval_c2su` and `eval_c2sp` (`c2SUFixed`, `c2SpFixed`, `c2EvalSU`, `c2EvalSp`,
`EquivariantGroupsMaps.lean`), `stab_c2su` and `stab_c2sp` (`stabC2SU`, `stabC2Sp`, `EquivariantGroupsStable.lean`) out of the groups with an involution, and the maps out of the split groups
(`Interface/MotivicGroups.lean`): `stab_msl`, `stab_msp`, `stab_mspin` into the stable groups, `msl_in_mspin`,
`msp_in_mspin`, `mg2_in_mspin` into the spin groups, and `eval_msl`, `eval_msp`, `eval_mspin` onto a punctured affine
space or a quadric, which the statement identifies with the motivic sphere; `complex_msl`, `complex_msp`,
`complex_mspin` and `complex_mexc` (for G₂) the homomorphisms `motivicComplexSL` and so on into the homotopy groups of
the compact groups (`Interface/Maps.lean`); `complex_stable`
and `c2_stable_realization` the real stable realizations `motivicComplexStable` and `motivicC2Stable`
(`StableRealization.lean`, `StableC2Realization.lean`). No map is a placeholder: a rule of a map without a
definition gets no statement.
A rule that holds after completion at p, between finitely generated groups, is about the map tensored with `ℤ_[p]`
(`localizedHom`, `completed_map`).
"""

from __future__ import annotations

import re
from collections.abc import Callable, Mapping
from dataclasses import replace

from .domain import Domain, MapRule
from .kinds import GROUPS, KINDS, MAPS, RANKS, RING_MAPS, transform
from .lean_terms import (
    BASE_ELL,
    BASE_FIELD,
    FACT_PRIMES,
    LOCALIZED_KINDS,
    REAL_KINDS,
    SPHERE_KINDS,
    Ctx,
    Ix,
    Unexpressible,
    Z,
    c2_set,
    cell,
    degree_floor,
    lean_expr,
    mot_sub,
    need_field,
    nexpr,
    quantify,
    zexpr,
)
from .lean_terms import _degree as group_degree
from .lean_terms import _py as lean_to_py


def affine(
    map_kind: str, fk: str, tk: str, single: bool = False
) -> tuple[dict[str, str], dict[str, str]]:
    """The map's index transform (kinds.MAPS) as Lean ℤ expressions over the source indices.

    Every transform is affine, so evaluating it at 0 and at the unit vectors determines it;
    a further point checks that it really is affine. A map that exists for single groups only
    (kinds.RANKS) has no value at 0: with `single`, for a map with a Lean term, its transform is the
    line through its points."""
    if fk in GROUPS and map_kind == "stable_j_homomorphism":
        raise Unexpressible(
            "the stable J-homomorphism starts from the row n = ∞ alone", "map"
        )
    FK = KINDS[fk]
    names = [*FK.target, *FK.source]
    ranks = RANKS.get((map_kind, fk))
    if single and ranks is not None and MAPS[map_kind, fk][0] == tk:
        return {"n": _through(ranks)}, {n: n for n in FK.source}

    def at(v: Mapping[str, int]) -> dict[str, int]:
        t = {n: v.get(n, 0) for n in FK.target}
        s = {n: v.get(n, 0) for n in FK.source}
        out = transform(map_kind, fk, tk, t, s)
        if out is None:
            raise Unexpressible(f"no {map_kind} map from {fk} to {tk}", "map")
        return {
            **{f"t.{n}": x for n, x in out[0].items()},
            **{f"s.{n}": x for n, x in out[1].items()},
        }

    zero = at({})
    coef = {n: {o: at({n: 1})[o] - zero[o] for o in zero} for n in names}
    probe = {n: 3 + i for i, n in enumerate(names)}
    want = {
        o: zero[o] + sum(coef[n][o] * probe[n] for n in names) for o in zero
    }
    if at(probe) != want:
        raise Unexpressible(f"the {map_kind} map is not affine", "map")

    def expr(o: str) -> str:
        terms = []
        for n in names:
            c = coef[n][o]
            if c:
                terms.append(
                    n if c == 1 else f"-{n}" if c == -1 else f"{c} * {n}"
                )
        if zero[o] or not terms:
            terms.append(str(zero[o]))
        return " + ".join(terms).replace("+ -", "- ")

    tt = {o[2:]: expr(o) for o in zero if o.startswith("t.")}
    ss = {o[2:]: expr(o) for o in zero if o.startswith("s.")}
    return tt, ss


def _through(ranks: Mapping[int, int]) -> str:
    """The index of the target of a map that exists for single groups (kinds.RANKS), as a Lean ℤ expression in
    `n`: the line through its one or two points. The statement's condition names the groups, and the Lean map
    asks for a proof that `n` is one of them."""
    (a, b), *more = sorted(ranks.items())
    slope = 1
    if more:
        ((c, d),) = more
        slope, rest = divmod(d - b, c - a)
        if rest:
            raise Unexpressible("the map's indices are not on a line", "map")
    head = "n" if slope == 1 else f"{slope} * n"
    shift = b - slope * a
    return head if not shift else f"{head} + {shift}".replace("+ -", "- ")


# the properties of a map that need no group structure on its source
C2_PROPERTIES = frozenset({"iso", "injective", "surjective"})

PROPERTY = {
    "iso": "Function.Bijective ({f})",
    "injective": "Function.Injective ({f})",
    "surjective": "Function.Surjective ({f})",
    "split_surjective": "∃ g : {b} →+ {a}, ({f}).comp g = AddMonoidHom.id _",
    "nonzero": "({f}) ≠ 0",
    # the image lies in n · B (SPEC §4.8)
    "image_in": "∀ x : {a}, ∃ y : {b}, ({f}) x = ({n} : ℤ) • y",
    # the map induces A ⊗ ℤ_ℓ ≅ B
    "completion": (
        "∃ e : TensorProduct ℤ ({a}) ℤ_[{ell}] ≃+ {b}, "
        "∀ x : {a}, e (TensorProduct.tmul ℤ x 1) = ({f}) x"
    ),
}


# the atlases whose cells are real definitions at all: the classical ones and the C₂ groups (Equivariant.lean,
# EquivariantStable.lean)
REAL_CELLS = REAL_KINDS | {"c2_unstable", "c2_stable"}


def map_rule_atlas(dom: Domain, mr: MapRule) -> str:
    """The atlas a map rule counts for: the one it starts from, unless that atlas is stated on real
    definitions and the target on placeholders; then the target, whose placeholder the statement
    needs (Konrad, 2026-12-07: `bousfield_kan_completion` is an étale statement, not a classical
    one)."""
    m = dom.maps[mr.map]
    fk, tk = dom.atlases[m.from_].kind, dom.atlases[m.to].kind
    return m.to if fk in REAL_CELLS and tk not in REAL_CELLS else m.from_


# the maps whose rule, completed at a prime on a region closed under (s, w) ↦ (s + 1, w + 1) and stated as an
# isomorphism, says that η : π_{s,w} → π_{s+1,w+1} is an isomorphism there on a completion of the sphere
# (`completedEta`, Interface/Motivic.lean): the η-periodization π_{s,w} → π_{s-w}(𝟙[η⁻¹]) is the colimit along η,
# so on such a region it is an isomorphism exactly when η is. This is what the source states (Gheorghe–Isaksen,
# Theorem 4.8); the periodization of a completed sphere has no Lean definition.
ETA_ON_COMPLETION = frozenset({"eta_periodization"})


def _shift_closed(where: str, ctx: Ctx) -> bool:
    """Whether `where` over (s, w) holds at (s + 1, w + 1) wherever it holds, on the integer points of a box."""
    cond = lean_to_py(f"({lean_expr(where, {'s': 's', 'w': 'w'})})")
    f = eval(  # an arithmetic condition over s and w only (from the data's `where`)
        f"lambda s, w: ({cond})", {"__builtins__": {}}
    )
    box = range(-40, 80)
    return all(f(s + 1, w + 1) for s in box for w in box if f(s, w))


def eta_on_completion(dom: Domain, mr: MapRule) -> bool:
    """Whether the map rule is stated as η on a completion of the sphere (`ETA_ON_COMPLETION`)."""
    loc = mr.localization or {}
    return (
        mr.map in ETA_ON_COMPLETION
        and loc.get("kind") == "completion"
        and not loc.get("eta")
        and int(loc["at"]) in FACT_PRIMES
        and mr.property == "iso"
        and dom.atlases[dom.maps[mr.map].from_].kind in SPHERE_KINDS
    )


# the maps between a motivic and a topological sphere whose rule, completed at a prime, is stated on a completion of
# each sphere (Theory/Realization/CompletedRealization.lean): the predicate on the maps, and the field
COMPLETED_REALIZATIONS = {
    "complex_stable": ("IsCompletedComplexStable", "ℂ"),
    "c2_stable_realization": ("IsCompletedC2Stable", "ℝ"),
}
COMPLETED_PROPERTY = {
    "iso": "Function.Bijective g",
    "injective": "Function.Injective g",
}
# The one completion that is at η too. Over ℝ it is the completion `SphereCompletionAtPrimeEta`; on the C₂ side it is
# the 2-completion: η is nilpotent on the underlying spectrum and acts by ±2 on the geometric fixed points, so a
# spectrum on which η is invertible has 2 invertible, and a 2-complete C₂-spectrum is η-complete (our argument).
AT_PRIME_ETA = "after completion at 2 and η"


def _completed_at(
    mr: MapRule, qualifier: str | None
) -> tuple[int, bool] | None:
    """The prime of a completed realization, and whether the motivic side is completed at η too."""
    if mr.map == "c2_stable_realization" and qualifier == AT_PRIME_ETA:
        return 2, True
    loc = mr.localization or {}
    if qualifier or loc.get("kind") != "completion" or loc.get("eta"):
        return None
    return int(loc["at"]), False


def completed_realization(mr: MapRule, qualifier: str | None) -> bool:
    """Whether the map rule is stated on completed spheres (`COMPLETED_REALIZATIONS`)."""
    at = _completed_at(mr, qualifier)
    return (
        mr.map in COMPLETED_REALIZATIONS
        and at is not None
        and at[0] in FACT_PRIMES
        and mr.property in COMPLETED_PROPERTY
    )


def completed_realization_statement(
    dom: Domain, mr: MapRule, qualifier: str | None, ctx: Ctx, binder: str
) -> tuple[str, str, list[str]]:
    """Every map that realization induces from the completed motivic sphere to the completed topological one has the
    property, and there is one; for every completion of each sphere."""
    fk = dom.atlases[dom.maps[mr.map].from_].kind
    names, _, s = quantify(fk, mr.where, ctx)
    at = _completed_at(mr, qualifier)
    assert at is not None
    p, eta = at
    predicate, field = COMPLETED_REALIZATIONS[mr.map]
    motivic = (
        f"SphereCompletionAtPrimeEta {field} {p}"
        if eta
        else f"SphereCompletion {field} {p}"
    )
    if mr.map == "complex_stable":
        target = "(Y : ClassicalSpectrum) (f : ClassicalSpectrum.sphere ⟶ Y)"
        completion = f"ClassicalSpectrum.IsSphereCompletionAt {p} f"
    else:
        target = "(Z : CircleSpectrum true)\n      (f : CircleSpectrum.Hom CircleSpectrum.c2Sphere Z)"
        completion = f"CircleSpectrum.IsSphereCompletionAt {p} f"
    g = f"{predicate} C f {zexpr(s['s'])} {zexpr(s['w'])} g"
    statement = (
        f"∀ (C : {motivic}) {target},\n"
        f"      {completion} →\n"
        f"      (∃ g, {g}) ∧\n"
        f"        ∀ g, {g} → {COMPLETED_PROPERTY[mr.property]}"
    )
    return (
        statement,
        binder,
        names,
    )


def completed_map(dom: Domain, mr: MapRule) -> bool:
    """Whether the map rule is stated as `f ⊗ ℤ_[p]` (`localizedHom`, Interface/Values.lean): completed at p,
    between atlases of finitely generated groups."""
    loc = mr.localization or {}
    m = dom.maps[mr.map]
    return (
        loc.get("kind") == "completion"
        and not loc.get("eta")
        and int(loc["at"]) in FACT_PRIMES
        and mr.property in C2_PROPERTIES
        and {dom.atlases[a].kind for a in (m.from_, m.to)} <= LOCALIZED_KINDS
    )


def eta_completion_statement(
    dom: Domain, mr: MapRule, ctx: Ctx, binder: str
) -> tuple[str, str, list[str]]:
    """η : π_{s,w}(𝟙^∧_p) → π_{s+1,w+1}(𝟙^∧_p) is bijective on the region of the rule, for every
    completion of the sphere (`SphereCompletion`, bound by the statement)."""
    fk = dom.atlases[dom.maps[mr.map].from_].kind
    if not _shift_closed(mr.where, ctx):
        raise Unexpressible(
            "the region is not closed under (s, w) ↦ (s + 1, w + 1)",
            "localized",
        )
    names, t, s = quantify(fk, mr.where, ctx)
    ctx.loc = ("completion", int((mr.localization or {})["at"]))
    ctx.sphere = True
    a, _ = cell(fk, "sections", t, s, ctx)
    m = re.fullmatch(
        r"\(CompletedStablePi (\S+) (\S+) (\S+) (\S+)\)\.sections", a
    )
    if not m:
        raise Unexpressible(
            "the completed cell is not CompletedStablePi", "map"
        )
    return (
        f"Function.Bijective (completedEta {' '.join(m.groups())})",
        binder,
        names,
    )


# the map rules whose text says that the kernel of the split surjection is uniquely divisible, which the property alone
# does not say (tests/test_lean_render.py compares the list with the texts)
DIVISIBLE_KERNEL = frozenset(
    {
        "sl_unstable_betti_divisible",
        "s_3_2_unstable_betti_divisible",
        "sp_unstable_betti_divisible",
        "g2_unstable_betti_divisible",
        "spin_7_8_unstable_betti_divisible",
    }
)


def _property(mr: MapRule, **parts: str | None) -> str:
    """What the rule says of the homomorphism `f`: its property, and the kernel for `DIVISIBLE_KERNEL`."""
    statement = PROPERTY[mr.property].format(**parts)
    if mr.id in DIVISIBLE_KERNEL:
        return f"({statement}) ∧ UniquelyDivisible ({parts['f']}).ker"
    return statement


def _own_statement(
    mr: MapRule, map_id: str, t: dict[str, Ix], s: dict[str, Ix], ctx: Ctx
) -> str | None:
    """The statement for a map whose Lean function takes the indices themselves and not the two cells."""
    if map_id in C2_GROUP_MAPS:
        f = _c2_group_map(mr, map_id, t, s, ctx)
    elif map_id in C2_GROUP_ISOS:
        return _c2_group_iso(mr, map_id, t, s, ctx)
    elif map_id in STABLE_SPLIT_GROUPS | SPLIT_INCLUSIONS:
        f = _split_group_map(mr, map_id, t, s, ctx)
    elif map_id in SPLIT_EVALUATIONS:
        return _split_evaluation(mr, map_id, t, s, ctx)
    elif map_id in COMPLEX_SPLIT_GROUPS:
        return _split_group_realization(mr, map_id, t, s, ctx)
    elif (
        map_id == "fixed_points_c2_unstable"
        and mr.property == "split_surjective"
    ):
        return _split_fixed_points(t, s, ctx)
    else:
        return None
    return PROPERTY[mr.property].format(f=f)


def _one_row(
    mr: MapRule, map_kind: str, fk: str
) -> tuple[str, tuple[dict[str, str], dict[str, str]] | None]:
    """The rule's condition and, for a map out of one row of its atlas, the indices of the target: a map between two
    spectra, which keeps the degree, and the stable J, π_i(SO) → π^s_i."""
    if fk == "classical_spectra" and map_kind in RING_MAPS:
        e, f = RING_MAPS[map_kind]
        same = {n: n for n in KINDS[fk].source}
        return f"e == {e} and {mr.where}", ({"e": str(f)}, same)
    if map_kind == "stable_j_homomorphism":
        return f"n >= 1000 and ({mr.where})", ({}, {"k": "i"})
    return mr.where, None


def map_statement(
    dom: Domain, mr: MapRule, ctx: Ctx, binder: str
) -> tuple[str, str, list[str]]:
    """What a map rule says of its map, the base binders it needs, and the index names it quantifies over."""
    m = dom.maps[mr.map]
    fk, tk = dom.atlases[m.from_].kind, dom.atlases[m.to].kind
    if ctx.fld in KINDS[fk].target or ctx.fld in KINDS[fk].source:
        raise Unexpressible(
            f"index {ctx.fld} clashes with the base field", "name"
        )
    one = (fk == "classical_exceptional" or m.id in ONE_GROUP) and re.fullmatch(
        r"n == (\d+)(?: and (.+))?", mr.where
    )
    where, target = _one_row(mr, m.kind, fk)
    names, t, s = quantify(fk, (one[2] or "") if one else where, ctx)
    if one:  # a map out of one group: its number is no variable
        names.remove("n")
        t["n"] = int(one[1])
        # what makes a number of a group valid is no hypothesis on the other indices
        ctx.hyps = [h for h in ctx.hyps if not re.search(r"\bn\b", h)]
    if MAPS.get((m.kind, fk), ("", None))[0] != tk:
        raise Unexpressible("the map's kinds do not match kinds.py", "map")
    own = _own_statement(mr, m.id, t, s, ctx)
    if own:
        return own, binder, names
    a, comm = _source_cell(mr, m.id, fk, t, s, ctx)
    tt, ss = target or affine(m.kind, fk, tk, single=m.id in MAP_TERMS)
    ranks = RANKS.get((m.kind, fk))
    if one and ranks is not None and int(one[1]) in ranks:
        tt["n"] = str(ranks[int(one[1])])
    to_base = m.to_base or ""
    # a map into an ℓ-adic atlas binds ℓ, after the source base's binders
    ell = BASE_ELL.get(to_base)
    if ell:
        binder = " ".join(x for x in (binder, BASE_FIELD[to_base][1]) if x)
    if mr.property == "completion":
        if ell is None:
            raise Unexpressible(
                "a completion needs a map into the base l_adic", "completed"
            )
        if not comm:
            if fk != "classical_unstable":
                raise Unexpressible(
                    "A ⊗ ℤ_ℓ needs a commutative group", "completed"
                )
            # π_i is commutative for i ≥ 2 (mathlib: `HomotopyGroup.commGroup`)
            ctx.inst(f"[Nontrivial (Fin {nexpr(s['i'], ctx)})]")
    b = ""
    if m.id == "fixed_points_c2_unstable":
        # the real map (Equivariant.lean); its target `π_{a-b}(S^{p-q})` is part of its type
        f = "c2FixedPoints " + a.removeprefix("C2Pi ")
    elif fk == "c2_unstable" and m.id != "stab_c2":
        # the source is only a pointed set for a = b, so a placeholder homomorphism does not fit
        raise Unexpressible(
            f"the map {m.id} out of an unstable C₂ cell has no Lean function yet",
            "map",
        )
    else:
        no_field = to_base in BASE_FIELD and BASE_FIELD[to_base][0] is None
        there = replace(ctx, fld=None, env={}, ell=ell) if no_field else ctx
        b, _ = cell(tk, "sections", _integers(tt), _integers(ss), there)
        f = map_term(m.id, a, b)
    if completed_map(dom, mr):
        if not comm:
            # π_i is commutative for i ≥ 2
            ctx.inst(f"[Nontrivial (Fin {nexpr(s['i'], ctx)})]")
        f = f"localizedHom ℤ_[{(mr.localization or {})['at']}] ({f})"
    n = lean_expr(mr.multiple, ctx.env) if mr.multiple is not None else ""
    statement = _property(mr, f=f, a=a, b=b, ell=ell, n=n)
    return statement, binder, names


def _split_fixed_points(
    t: Mapping[str, Ix], s: Mapping[str, Ix], ctx: Ctx
) -> str:
    """The unstable fixed-point map has a section that is a homomorphism. The rule must imply a - b ≥ 1, where the
    map is one (`c2FixedPointsHom`, Equivariant.lean): `omega` proves it in Lean from the statement's hypotheses."""
    degree = degree_floor(s["a"], s["b"], [*ctx.facts, *ctx.hyps])
    if degree is None or degree < 1:
        raise Unexpressible(
            "property split_surjective of a map out of a pointed set", "map"
        )
    p, q, a, b = (nexpr(i, ctx) for i in (t["p"], t["q"], s["a"], s["b"]))
    return (
        f"haveI : NeZero ({a} - {b}) := ⟨by omega⟩; "
        f"∃ g : SpherePi ({p} - {q}) ({a} - {b}) →* C2Pi {p} {q} {a} {b}, "
        f"(c2FixedPointsHom {p} {q} {a} {b}).comp g = MonoidHom.id _"
    )


# the maps with a function out of a motivic unstable sheaf of sets (`motivicStabSet`, Interface/Motivic.lean;
# `motivicComplexSet`, Interface/Maps.lean)
SET_MAPS = frozenset({"stab_motivic", "complex_unstable"})


def _source_cell(
    mr: MapRule,
    map_id: str,
    kind: str,
    t: dict[str, Ix],
    s: dict[str, Ix],
    ctx: Ctx,
) -> tuple[str, bool]:
    """The cell a map starts from, and whether it is a commutative group."""
    if kind == "c2_unstable":
        # a map out of an unstable C₂ cell is a function: the cell is a group only for a - b ≥ 1
        if mr.property not in C2_PROPERTIES:
            raise Unexpressible(
                f"property {mr.property} of a map out of a pointed set", "map"
            )
        return c2_set(t, s, ctx), False
    a, comm = cell(kind, "sections", t, s, ctx)
    if mot_sub(a) == "Set" and map_id in SET_MAPS:
        # the stabilization and complex realization out of the sheaf of sets are functions
        # (`motivicStabSet`, `motivicComplexSet`)
        if mr.property not in C2_PROPERTIES:
            raise Unexpressible(
                f"property {mr.property} of a map out of a sheaf of sets", "map"
            )
        return a, False
    if mot_sub(a) == "Set":
        raise Unexpressible(
            f"the map {map_id} out of a sheaf of sets has no Lean function yet",
            "map",
        )
    return a, comm


# the maps out of the split groups, functions on the sheaves of sets (Interface/MotivicGroups.lean): for every
# a ≥ b, on the group levels too; that they are the underlying functions of the homomorphisms there is not proved
STABLE_SPLIT_GROUPS = {
    "stab_msl": "stabMotSL",
    "stab_msp": "stabMotSp",
    "stab_mspin": "stabMotSpin",
}
SPLIT_INCLUSIONS = {
    "msl_in_mspin": "motSLInSpin",
    "msp_in_mspin": "motSpInSpin",
    "mg2_in_mspin": "motG2InSpin",
}
# those out of one group only, whose Lean function does not take its number; the number must be this one
ONE_GROUP = {"msp_in_mspin": 4, "mg2_in_mspin": 2, "complex_mexc": 2}


def _split_group_map(
    mr: MapRule, map_id: str, t: dict[str, Ix], s: dict[str, Ix], ctx: Ctx
) -> str:
    """`stabMotSL k n a b` and the like, π_{a,b}(G_n)(k) → π_{a,b}(G)(k); `motSLInSpin k n a b` into Spin of rank 3n/2;
    `motSpInSpin k a b` and `motG2InSpin k a b`."""
    if mr.property not in C2_PROPERTIES:
        raise Unexpressible(
            f"property {mr.property} of a map out of a sheaf of sets", "map"
        )
    k = need_field(ctx, "the motivic atlas")
    a, b = (nexpr(i, ctx) for i in (s["a"], s["b"]))
    if map_id in ONE_GROUP:
        if t["n"] != ONE_GROUP[map_id]:
            raise Unexpressible(f"{map_id} from the group {t['n']}", "map")
        return f"{SPLIT_INCLUSIONS[map_id]} {k} {a} {b}{OMEGA}"
    n = nexpr(t["n"], ctx)
    if map_id in STABLE_SPLIT_GROUPS:
        return f"{STABLE_SPLIT_GROUPS[map_id]} {k} {n} {a} {b}{OMEGA}"
    # n = 2 or n = 4, into Spin of rank 3n/2 (kinds.RANKS), which is a part of the type of the map
    return f"{SPLIT_INCLUSIONS[map_id]} {k} {n} {a} {b}{OMEGA * 2}"


# the evaluations of the split groups: the Lean function and the base coordinate of the punctured affine space
SPLIT_EVALUATIONS = {
    "eval_msl": ("evalMotSL", "(⟨0, by omega⟩ : Fin {n})"),
    "eval_msp": (
        "evalMotSp",
        "(.inl ⟨0, by omega⟩ : Fin ({n} / 2) ⊕ Fin ({n} / 2))",
    ),
    "eval_mspin": None,
}


def _split_evaluation(
    mr: MapRule, map_id: str, t: dict[str, Ix], s: dict[str, Ix], ctx: Ctx
) -> str:
    """There is an identification `e` of the target of the Lean map, 𝔸ⁿ ∖ 0 or a quadric, with the motivic sphere
    (`PiZigzag`, MotivicEvaluation.lean), and the map followed by `e` has the property. Any other identification
    would do as well, because `e` is a bijection on the homotopy sheaves."""
    k = need_field(ctx, "the motivic atlas")
    n, a, b = (nexpr(i, ctx) for i in (t["n"], s["a"], s["b"]))
    if map_id == "eval_mspin":
        # the quadric of rank n is S^{n-1, n/2}; `n / 2` is not affine, so not from `affine`
        p, q = nexpr(Z("n - 1"), ctx), f"({n} / 2)"
        if mr.property != "split_surjective":
            raise Unexpressible(f"property {mr.property} of {map_id}", "map")
        return (
            f"∃ e : PiZigzag (MotQuadric {k} {n} (by omega)) (MotSphere {k} {p} {q}), "
            f"MotSpinEvalSplits {k} {n} {p} {q} {a} {b}{OMEGA * 2} e"
        )
    if mr.property not in C2_PROPERTIES:
        raise Unexpressible(
            f"property {mr.property} of a map out of a sheaf of sets", "map"
        )
    f, base = SPLIT_EVALUATIONS[map_id] or ("", "")
    kind = "motivic_sl" if map_id == "eval_msl" else "motivic_sp"
    target = _integers(affine("evaluation", kind, "motivic_unstable")[0])
    p, q = (nexpr(target[i], ctx) for i in "pq")
    composite = f"e.onSections {a} {b}{OMEGA} ∘ {f} {k} {n} {a} {b}{OMEGA * 2}"
    return (
        f"∃ e : PiZigzag (MotPunctured {k} {base.format(n=n)}) (MotSphere {k} {p} {q}), "
        + PROPERTY[mr.property].format(f=composite)
    )


# complex realization of the split groups: the kind of the source, the Lean map and the homotopy groups of the compact
# group (Interface/Maps.lean)
COMPLEX_SPLIT_GROUPS = {
    "complex_msl": ("motivic_sl", "motivicComplexSL", "SUPi {n}"),
    "complex_msp": ("motivic_sp", "motivicComplexSp", "CompactSpPi ({n} / 2)"),
    "complex_mspin": ("motivic_spin", "motivicComplexSpin", "SOPi {n}"),
    "complex_mexc": ("motivic_exceptional", "motivicComplexG2", "G2Pi"),
}


def _split_group_realization(
    mr: MapRule, map_id: str, t: dict[str, Ix], s: dict[str, Ix], ctx: Ctx
) -> str:
    """`motivicComplexSL n a b : π_{a,b}(SLₙ)(ℂ) → πₐ(SU(n))` and the like, on the sheaf of groups (`…Grp`) where the
    rule contains a cell with a - b = 1. The compact group of `Sp` has the rank n / 2, which is not affine."""
    kind, name, target = COMPLEX_SPLIT_GROUPS[map_id]
    if map_id in ONE_GROUP and t["n"] != ONE_GROUP[map_id]:
        raise Unexpressible(
            "only G₂ has a complex realization in Lean", "exceptional"
        )
    if need_field(ctx, "the motivic atlas") != "ℂ":
        raise Unexpressible(f"{map_id} is defined over ℂ", "map")
    if map_id == "complex_mspin":
        # π₁(SO(n)) is not π₁ of the covering Spin(n)
        least = degree_floor(s["a"], 0, [*ctx.facts, *ctx.hyps])
        if least is None or least < 2:
            raise Unexpressible("π_1(SO(n)) is not π_1(Spin(n))", "map")
    source, _ = cell(kind, "sections", t, s, ctx)
    level = mot_sub(source) or ""
    if level == "Set":
        raise Unexpressible(
            f"the map {map_id} out of a sheaf of sets has no Lean function yet",
            "map",
        )
    n = "" if kind == "motivic_exceptional" else nexpr(t["n"], ctx)
    a, _ = group_degree(s["a"], ctx)
    indices = " ".join(x for x in (n, a, nexpr(s["b"], ctx)) if x)
    return _property(
        mr,
        f=f"{name}{level} {indices}{OMEGA}",
        a=source,
        b=f"Additive ({target.format(n=n)} {a})",
    )


# the maps out of a C₂ group cell with a Lean function (EquivariantGroupsMaps.lean)
C2_GROUP_MAPS = {
    "fixed_points_c2su": "c2SUFixed",
    "fixed_points_c2sp": "c2SpFixed",
    "eval_c2su": "c2EvalSU",
    "eval_c2sp": "c2EvalSp",
    "stab_c2su": "stabC2SU",
    "stab_c2sp": "stabC2Sp",
    "stab_c2spin": "stabC2Spin",
}
# the exceptional isomorphisms onto Spin(m): the Lean involutions of the two groups, m as in kinds.RANKS. A rule says
# that there is an isomorphism of topological groups with involution, bijective on the cells (`C2GroupIso.onPi`)
C2_GROUP_ISOS = {
    "c2su_in_c2spin": ("suInvolution", "3 * {n} / 2"),
    "c2sp_in_c2spin": ("spInvolution", "2 * {n} + 1"),
}


def _c2_group_iso(
    mr: MapRule, map_id: str, t: dict[str, Ix], s: dict[str, Ix], ctx: Ctx
) -> str:
    """`∃ e : C2GroupIso (suInvolution n) (spinInvolution (3 * n / 2)), Function.Bijective (e.onPi a b)`: no
    isomorphism is constructed, so that there is one is a part of the statement (EquivariantSpin.lean)."""
    if mr.property != "iso":
        raise Unexpressible(
            f"property {mr.property} of an exceptional isomorphism", "map"
        )
    n, a, b = (nexpr(i, ctx) for i in (t["n"], s["a"], s["b"]))
    involution, rank = C2_GROUP_ISOS[map_id]
    return (
        f"∃ e : C2GroupIso ({involution} {n}) (spinInvolution ({rank.format(n=n)})), "
        f"Function.Bijective (e.onPi {a} {b})"
    )


def _c2_group_map(
    mr: MapRule,
    map_id: str,
    t: dict[str, Ix],
    s: dict[str, Ix],
    ctx: Ctx,
) -> str:
    """A map out of `π^{C₂}_{a,b}` of SU(n) or Sp(n), a function because the cell is only a pointed set for a = b:
    `c2SUFixed n a b` into `SOPi n (a - b)`, `c2SpFixed n a b` into `SUPi n (a - b)`, `c2EvalSU n p a b` and
    `c2EvalSp n p q a b` into `C2Pi p q a b`, `stabC2SU n a b`, `stabC2Sp n a b` and `stabC2Spin n a b` into the stable groups."""
    if mr.property not in C2_PROPERTIES:
        raise Unexpressible(
            f"property {mr.property} of a map out of a pointed set", "map"
        )
    n, a, b = (nexpr(i, ctx) for i in (t["n"], s["a"], s["b"]))
    f = C2_GROUP_MAPS[map_id]
    kind = "c2_sp" if f == "c2EvalSp" else "c2_su"
    target = _integers(affine("evaluation", kind, "c2_unstable")[0])
    if f in ("c2SUFixed", "c2SpFixed", "stabC2SU", "stabC2Sp", "stabC2Spin"):
        return f"{f} {n} {a} {b}"
    p, q = (nexpr(target[i], ctx) for i in "pq")
    if f == "c2EvalSU":
        return f"{f} {n} {p} {a} {b}{OMEGA * 2}"
    return f"{f} {n} {p} {q} {a} {b}{OMEGA * 3}"


def _integers(d: dict[str, str]) -> dict[str, Ix]:
    return {
        n: int(x) if re.fullmatch(r"-?\d+", x) else Z(x) for n, x in d.items()
    }


# ---- the homomorphisms. Each reads the indices off the two cells as `cell` writes them; their conditions on the
# indices follow from the statement's hypotheses.

OMEGA = " (by omega)"
# a Lean argument: a name, a number, or something in parentheses
_ARG = r"(\([^()]*\)|\S+)"


def _stab_classical(a: str, b: str) -> str | None:
    """`stabClassical` (TauCeti.lean)."""
    src = re.fullmatch(r"Additive \(SpherePi (\S+) (\S+)\)", a)
    dst = re.fullmatch(r"StableStem (.+)", b)
    if src and dst:
        return f"stabClassical {src[1]} {src[2]} ({dst[1].strip('()')})"
    return None


def _stab_c2(a: str, b: str) -> str:
    """`c2Stab` (EquivariantStable.lean), into `C2StablePi s w` with s = a - p, w = b - q."""
    indices, stable = a.removeprefix("C2Pi "), b.removeprefix("C2StablePi ")
    return f"c2Stab {indices} {stable}{OMEGA * 4}"


def _stab_motivic(a: str, b: str) -> str | None:
    """`motivicStab` (MotivicStabilization.lean) of the sheaves of abelian groups, into `StablePi k s w` with
    s = a - p, w = b - q; out of the sheaf of sets the function `motivicStabSet` (MotivicStabilizationSet.lean),
    for a range that reaches a = b. The group level alone (a = b + 1) has no map into the abelian sheaf."""
    dst = re.fullmatch(r"\(StablePi \S+ (.+)\)\.sections", b)
    for name, f in (
        ("UnstablePi", "motivicStab"),
        ("UnstablePiSet", "motivicStabSet"),
    ):
        src = re.fullmatch(
            rf"\({name} (\S+) \(MotSphere \S+ (\S+) (\S+)\) (\S+) (\S+)\)\.sections",
            a,
        )
        if src and dst:
            return f"{f} {' '.join(src.groups())} {dst[1]}{OMEGA * 4}"
    return None


def _fixed_points_c2_stable(a: str, b: str) -> str | None:
    """`c2StableFixedPoints` (EquivariantFixedPoints.lean), `C2StablePi s w →+ StableStem (s - w)`;
    a target written otherwise is reached by the cast of stems."""
    src = re.fullmatch(rf"C2StablePi {_ARG} {_ARG}", a)
    dst = re.fullmatch(r"StableStem (.+)", b)
    if not (src and dst):
        return None
    f = f"c2StableFixedPoints {src[1]} {src[2]}"
    if dst[1] == f"({src[1]} - {src[2]})":
        return f
    return f"(StableStem.castHom (k' := {dst[1]}){OMEGA}).comp ({f})"


def _completion(a: str, b: str) -> str | None:
    """`etaleCompletion`, into the Bousfield–Kan completion (BousfieldKan.lean)."""
    src = re.fullmatch(r"Additive \(SpherePi (\S+) (\S+)\)", a)
    dst = re.fullmatch(r"EtalePi (\S+) (\S+) (\S+)", b)
    if src and dst and src.groups() == dst.groups()[1:]:
        return f"etaleCompletion {' '.join(dst.groups())}"
    return None


def _unstable_realization(
    a: str, b: str, field: str
) -> tuple[str, str, re.Match[str]] | None:
    """(`Grp`, `Set` or nothing, p q a b, the sphere and degree of the target) for a motivic unstable cell over
    `field` and a classical one (RealizationMaps.lean)."""
    src = re.fullmatch(
        rf"\(UnstablePi(Grp|Set)? {field} \(MotSphere \S+ (\S+) (\S+)\) (\S+) (\S+)\)\.sections",
        a,
    )
    arg = r"(\(.+\)|\S+)"
    dst = re.fullmatch(rf"Additive \(SpherePi {arg} {arg}\)", b)
    if src and dst:
        return src[1] or "", " ".join(src.groups()[1:]), dst
    return None


def _real_unstable(a: str, b: str) -> str | None:
    hit = _unstable_realization(a, b, "ℝ")
    if hit is None:
        return None
    grp, indices, dst = hit
    if grp == "Set":
        return None
    conditions = OMEGA * (4 if grp else 3)
    return f"motivicReal{grp} {indices} {dst[1]} {dst[2]}{conditions}"


def _complex_unstable(a: str, b: str) -> str | None:
    hit = _unstable_realization(a, b, "ℂ")
    if hit is None:
        return None
    grp, indices, dst = hit
    p, _, i, _ = indices.split(" ")
    if (dst[1], dst[2]) != (p, i):
        return None
    # out of the sheaf of sets: the function `motivicComplexSet` (ComplexRealizationSet.lean)
    return f"motivicComplex{grp} {indices}{OMEGA * 2}"


def _complex_stable(a: str, b: str) -> str | None:
    """`motivicComplexStable` (StableRealization.lean)."""
    src = re.fullmatch(rf"\(StablePi ℂ {_ARG} {_ARG}\)\.sections", a)
    if src and b == f"StableStem {src[1]}":
        return f"motivicComplexStable {src[1]} {src[2]}"
    return None


def _c2_stable_realization(a: str, b: str) -> str | None:
    """`motivicC2Stable` (StableC2Realization.lean)."""
    src = re.fullmatch(rf"\(StablePi ℝ {_ARG} {_ARG}\)\.sections", a)
    if src and b == f"C2StablePi {src[1]} {src[2]}":
        return f"motivicC2Stable {src[1]} {src[2]}"
    return None


def _evaluation(a: str, b: str) -> str | None:
    """`evalSO`, `evalSU`, `evalSp` (ClassicalGroupsEval.lean): A ↦ Ae from πᵢ of the group to πᵢ of the sphere."""
    src = re.fullmatch(rf"Additive \((SO|SU|CompactSp)Pi {_ARG} {_ARG}\)", a)
    dst = re.fullmatch(rf"Additive \(SpherePi (\(.+\)|\S+) {_ARG}\)", b)
    if src and dst and src[3] == dst[2]:
        name = {"SO": "evalSO", "SU": "evalSU", "CompactSp": "evalSp"}[src[1]]
        return f"{name} {src[2]} {dst[1]} {src[3]}{OMEGA * 2}"
    return None


def _j_homomorphism(a: str, b: str) -> str | None:
    """`jHom` (JHomomorphism.lean), πᵢ(SO(n)) → πᵢ₊ₙ(Sⁿ)."""
    src = re.fullmatch(rf"Additive \(SOPi {_ARG} {_ARG}\)", a)
    dst = re.fullmatch(rf"Additive \(SpherePi {_ARG} (\(.+\)|\S+)\)", b)
    if src and dst and src[1] == dst[1]:
        return f"jHom {src[1]} {src[2]} {dst[2]}{OMEGA * 2}"
    return None


def _stable_j(a: str, b: str) -> str | None:
    """`JSuspension.stableJHom` (JStableHom.lean), πᵢ(SO) → πˢᵢ, for a natural number i."""
    src = re.fullmatch(rf"Additive \(SOStablePi {_ARG}\)", a)
    if src is None or not b.startswith("StableStem "):
        return None
    k = b.removeprefix("StableStem ")
    if src[1] != f"{k}.toNat":
        return None
    return f"(StableStem.castHom (k' := {k}){OMEGA}).comp (JSuspension.stableJHom {src[1]})"


def _spin_cover_sp(a: str, b: str) -> str | None:
    """`spinCoverSp` (SpinCover.lean), πᵢ(Sp(n)) → πᵢ(SO(m)) for (n, m) = (1, 3) and (2, 5)."""
    src = re.fullmatch(rf"Additive \(CompactSpPi {_ARG} {_ARG}\)", a)
    dst = re.fullmatch(rf"Additive \(SOPi (\(.+\)|\S+) {_ARG}\)", b)
    if src and dst and src[2] == dst[2]:
        return f"spinCoverSp {src[1]} {dst[1]} {src[2]}{OMEGA}"
    return None


def _spin_cover_su(a: str, b: str) -> str | None:
    """`spinCoverSU` (SpinSix.lean), πᵢ(SU(n)) → πᵢ(SO(m)) for (n, m) = (4, 6)."""
    src = re.fullmatch(rf"Additive \(SUPi {_ARG} {_ARG}\)", a)
    dst = re.fullmatch(rf"Additive \(SOPi (\(.+\)|\S+) {_ARG}\)", b)
    if src and dst and src[2] == dst[2]:
        return f"spinCoverSU {src[1]} {dst[1]} {src[2]}{OMEGA}"
    return None


def _g2_in_spin7(a: str, b: str) -> str | None:
    """`g2InSpin7` (G2Spin7.lean), πᵢ(G₂) → πᵢ(SO(7)), induced by G₂ → SO(7) (through Spin(7)); the cell of G₂
    brings the `[NeZero i]` it needs."""
    src = re.fullmatch(rf"Additive \(G2Pi {_ARG}\)", a)
    dst = re.fullmatch(rf"Additive \(SOPi 7 {_ARG}\)", b)
    if src and dst and src[1] == dst[1]:
        return f"g2InSpin7 {src[1]}"
    return None


def _stab_group(
    group: str, stable: str, name: str
) -> Callable[[str, str], str | None]:
    """`stabSU`, `stabSO`, `stabSp` (ClassicalStableGroups.lean), πᵢ(G(n)) → πᵢ(G)."""

    def term(a: str, b: str) -> str | None:
        src = re.fullmatch(rf"Additive \({group} {_ARG} {_ARG}\)", a)
        dst = re.fullmatch(rf"Additive \({stable} {_ARG}\)", b)
        if src and dst and src[2] == dst[1]:
            return f"{name} {src[1]} {src[2]}"
        return None

    return term


def _unit_of_spectrum(a: str, b: str) -> str | None:
    """`unitKo`, `unitKu` (ConnectiveK.lean) and `KOneLocalSphere.unit` (KOneLocal.lean), from the stable stems."""
    src = re.fullmatch(rf"StableStem {_ARG}", a)
    dst = re.fullmatch(rf"(KoPi|KuPi|L\.Pi) {_ARG}", b)
    if src and dst and src[1] == dst[2]:
        name = {"KoPi": "unitKo", "KuPi": "unitKu", "L.Pi": "L.unit"}[dst[1]]
        return f"{name} {src[1]}"
    return None


def _complexification(a: str, b: str) -> str | None:
    """`complexificationPi` (ConnectiveK.lean), πₖ(ko) → πₖ(ku)."""
    src = re.fullmatch(rf"KoPi {_ARG}", a)
    if src and b == f"KuPi {src[1]}":
        return f"complexificationPi {src[1]}"
    return None


MAP_TERMS: dict[str, Callable[[str, str], str | None]] = {
    "stab_classical": _stab_classical,
    "stab_c2": _stab_c2,
    "stab_motivic": _stab_motivic,
    "fixed_points_c2_stable": _fixed_points_c2_stable,
    "completion": _completion,
    "real_unstable": _real_unstable,
    "complex_unstable": _complex_unstable,
    "complex_stable": _complex_stable,
    "c2_stable_realization": _c2_stable_realization,
    "eval_so": _evaluation,
    "eval_su": _evaluation,
    "eval_sp": _evaluation,
    "j_homomorphism": _j_homomorphism,
    "j_stable": _stable_j,
    "stab_su": _stab_group("SUPi", "SUStablePi", "stabSU"),
    "stab_so": _stab_group("SOPi", "SOStablePi", "stabSO"),
    "stab_sp": _stab_group("CompactSpPi", "SpStablePi", "stabSp"),
    "spin_cover_sp": _spin_cover_sp,
    "spin_cover_su": _spin_cover_su,
    "g2_in_spin7": _g2_in_spin7,
    "unit_ko": _unit_of_spectrum,
    "unit_ku": _unit_of_spectrum,
    **{f"unit_k1_{p}": _unit_of_spectrum for p in (2, 3, 5, 7)},
    "complexification": _complexification,
}
# the maps defined between all their cells: two cells they do not fit are an error of the generator
DEFINED_EVERYWHERE = (
    "stab_classical",
    "fixed_points_c2_stable",
    "completion",
    "stab_su",
    "stab_so",
    "stab_sp",
)


def map_term(map_id: str, a: str, b: str) -> str:
    """The homomorphism of the atlas map `map_id` from cell `a` to cell `b`, a real definition. A rule of a map
    without one gets no statement."""
    f = MAP_TERMS[map_id](a, b) if map_id in MAP_TERMS else None
    if f is not None:
        return f
    if map_id in DEFINED_EVERYWHERE:
        raise ValueError(f"{map_id} between unexpected cells: {a!r} → {b!r}")
    raise Unexpressible(
        f"the map {map_id} has no Lean definition between these cells", "map"
    )
