"""How the atlas's notation reads in Lean 4 (SPEC §8, §8.4): bases, index expressions, cells and values.

Groups: `Z` is `ℤ`, `Z/n` is `ZMod n`, `+` is `×`, `0` is `Unit`, `A/n` is `ModN A n`, and an
extension `A . B` is `IsExtension A G B`, as an existential where it is not the whole value. The
ℓ-adic completion `(A)^_l` is `TensorProduct ℤ A ℤ_[ℓ]` and `Z_l` is `ℤ_[ℓ]`; ℓ is bound only by
the base `l_adic` (and by a map into it), so a completion over any other base has no statement. An
item of a classical atlas or of the stable C₂ atlas completed at p (rationalized) states its cell as
`TensorProduct ℤ G ℤ_[p]` (`TensorProduct ℤ G ℚ`), its value read in the same localization (SPEC §8.3). An
item of a motivic atlas with the characteristic inverted, with fixed primes inverted (N their product), or
rationalized, tensors the cell and the value with `Localization.Away (ringExpChar k : ℤ)`, `Localization.Away (N : ℤ)`
or `ℚ`: `TensorProduct ℤ G A` on the level of sections,
`AbSheaf.tensor F A` (`LocalizedSheaves.lean`) on the level of sheaves, and `Unit` or the zero sheaf for the
value 0 (`TENSOR_KINDS`). An item of the motivic unstable atlas completed at a prime p is read narrowly
(`TORSION_PART_KINDS`, decision 32 (a) of `research/lean-plan.md`, Konrad, 2026-12-19): cell and value tensored with `ℤ_[p]`, and only for
a value that is a finite p-group. What else a localized item states, and what has no statement: SPEC §8.3. An open value with bounds states them (`contains A`: an injection A → G; `surjects_onto A`: a
surjection G → A; `nonzero`: `Nontrivial G`), and a value known up to one end of an extension that end (`A . ?`
as `contains A`, `? . B` as `surjects_onto B`). At sheaf level the same with `ZSheaf`, `AbSheaf.const`, `AbSheaf.sum`, ...,
real definitions on the Nisnevich site of smooth schemes since 2026-12-10 (`SmoothNisnevich.lean`).

Cells: the motivic atlases use `UnstablePi` (`UnstablePiGrp` for a - b = 1, definitions since 2026-12-10 in
`MotivicHomotopy.lean`; `UnstablePiSet` for a = b, a definition since 2026-12-11 in `MotivicHomotopySet.lean`,
compared with `AbSheaf.toGrp` and `AbSheaf.toSet` of the value) and `StablePi` (a definition since
2026-12-10 in `MotivicStable.lean`: the colimit along the P¹-suspension), the classical unstable atlas mathlib's
`π_ i (Sⁿ)` (`SpherePi`), the classical stable atlas TauCeti's stable stems (`StableStem`), the unstable C₂ atlas
`C2Pi` (`Equivariant.lean`: `Additive (C2Pi p q a b)` with `[NeZero (a - b)]`, and `Subsingleton (C2Pi p q a b)`
for the value 0, which holds for a = b too), the stable C₂ atlas `C2StablePi` (`EquivariantStable.lean`, the
colimit under the ρ-suspension), the others the definitions of their file in `Interface/`.

A slot over `ℕ` takes `Int.toNat e` with the hypothesis `0 ≤ e`. Of the functions of the expression language,
`is_prime(n)` is `Nat.Prime (Int.toNat n)` and `adams_m(k)` is `adamsM k` (`Core.lean`, a natural number, so a
slot over `ℕ` takes it without hypothesis); the others have no rendering.
"""

from __future__ import annotations

import ast
import itertools
import math
import re
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from typing import Any

import deal

from . import terms as T
from .domain import Domain, Item, Value
from .kinds import EXCEPTIONAL, INFTY, K1_LOCAL, KINDS

# base id -> (field term or None, binders)
BASE_FIELD: dict[str, tuple[str | None, str]] = {
    "perfect_field": ("k", "(k : Type*) [Field k] [PerfectField k]"),
    "char0_field": ("k", "(k : Type*) [Field k] [CharZero k]"),
    "number_field": ("k", "(k : Type*) [Field k] [NumberField k]"),
    # q is odd (the base's label and `characteristic: {at_least: 3}`)
    "F_q": ("k", "(k : Type*) [Field k] [Fintype k] (hchar : ringChar k ≠ 2)"),
    "char2_field": ("k", "(k : Type*) [Field k] [CharP k 2]"),
    "alg_closed": ("k", "(k : Type*) [Field k] [IsAlgClosed k]"),
    "C": ("ℂ", ""),
    "R": ("ℝ", ""),
    "integral": (None, ""),
    "C2": (None, ""),
    "l_adic": (None, "(ℓ : ℕ) [Fact ℓ.Prime]"),
    # localized (completed at 2): the statement tensors the cell with ℤ_[2] (`localize`)
    "two_primary": (None, ""),
    "three_primary": (None, ""),
    # not fields: the placeholders take a commutative ring (Core.lean)
    "Spec_Z": ("ℤ", ""),
    "Spec_Z_p": ("(IntLocalization r)", "(r : ℕ) [Fact r.Prime] (hr : 5 < r)"),
    # a finite extension of ℚ_p (Ormsby's p-adic fields)
    "p_adic_field": (
        "k",
        "(p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]",
    ),
}
# base id -> the prime ℓ its binder introduces (for ℓ-adic completions)
BASE_ELL: dict[str, str] = {"l_adic": "ℓ"}
# the primes p with an instance `Fact p.Prime` (mathlib: 2, 3; AtlasOfSpheres/Core.lean: the others), needed by ℤ_[p]
FACT_PRIMES = frozenset({2, 3, 5, 7, 11, 13, 17, 19, 23})
REQUIRE = {
    "perfect": "[PerfectField k]",
    "infinite": "[Infinite k]",
    "char_ne_2": "(hchar : ringChar k ≠ 2)",
    "char_ne_3": "(hchar3 : ringChar k ≠ 3)",
    "char_0": "[CharZero k]",
    "nonreal": "(hnonreal : ¬ IsFormallyReal k)",
    "finite_cd_level_4": "(hcd : FiniteCdLevelFour k)",
    # Ormsby–Østvær's low-dimensional fields: cd k ≤ 2, the supremum over all primes (Interface/Motivic.lean)
    "cd_le_2": "(hcd2 : IsLowDimensional k)",
    "char_pos": "(hcharp : ringChar k ≠ 0)",
    "contains_quad_closed": "(hqc : ContainsQuadClosedSubfield k)",
    "contains_alg_closed": "(hac : ContainsAlgClosedSubfield k)",
    # the residue characteristic of a finite extension of ℚ_p is p
    "residue_char_odd": "(hp2 : p ≠ 2)",
    # q, the size of the residue field (of F_q, or of a p-adic field with p odd), is 1 or 3 mod 4 exactly when −1 is
    # or is not a square in k: in F_q with q odd by the cyclic unit group, in a p-adic field by Hensel's lemma (the
    # atlas's step, not a cited statement); `ringChar k ≠ 2` keeps F_{2^n} out
    "q_1_mod_4": "(hq : ringChar k ≠ 2 ∧ ∃ i : k, i ^ 2 = -1)",
    "q_3_mod_4": "(hq : ringChar k ≠ 2 ∧ ¬ ∃ i : k, i ^ 2 = -1)",
}
# sheaves of vocabularies.sheaves: Lean sheaf, slots as in symbols' `lean`. `KMSm`, `KMWSm`, `GWSm` and
# `WittSheafSm` are the sheaves on all morphisms of smooth schemes over a perfect field (SmKTheory.lean)
SHEAF_LEAN = {
    "KMW": "KMWSm {k} #0",
    "KM": "KMSm {k} #0",
    "GW": "GWSm {k}",
    "W": "WittSheafSm {k}",
    "Z": "ZSheaf {k}",
    "Gm": "GmSheaf {k}",
}
# symbols of a group whose name also stands for a sheaf in the values of sheaves: μ_n, the n-torsion of 𝔾ₘ
GROUP_SYMBOL_SHEAF_LEAN = {
    "mu": "AbSheaf.torsion (GmSheaf {k}) nat#0",
}
# sheaves whose sections over the field are a real definition on another site: `KM` and `KMW` are Morel's
# unramified sheaves on the smooth schemes with flat morphisms (MilnorKM.lean, MilnorWittSheaf.lean), with
# sections K^M_n(k) and K^MW_n(k); `GW` and `WittSheaf` are `KMW` in degrees 0 and -1 (WittSheaves.lean)
SHEAF_SECTIONS_LEAN = {
    "KM": "KM {k} #0",
    "KMW": "KMW {k} #0",
    "GW": "GW {k}",
    "W": "WittSheaf {k}",
}
# the bases that are not fields (`BASE_FIELD`): these definitions need a field, so the sections over such a
# base are those of the sheaf on all morphisms
NOT_A_FIELD = frozenset({"ℤ", "(IntLocalization r)"})
# the sheaves on all morphisms over such a base (Core.lean: symmetric complexes of vector bundles). `KMWSm` and
# `KMSm` have none; no statement needs one, and one that did would not type-check
SHEAF_OVER_RING_LEAN = {
    "GW": "GWSmOverRing {k}",
    "W": "WittSheafSmOverRing {k}",
}


# symbols of sheaves with a Lean definition that the vocabulary (`lean`) does not name
SYMBOL_SHEAF_LEAN = {
    "KMWmod12h": "KMWMod12h {k} #0",
    # the cokernel of K^M_n → K^Q_n: Quillen K-theory modulo the products of n units
    "Kind": "KIndSheaf {k} #0",
    # motivic cohomology by Grayson's complexes (GraysonComplex.lean)
    "Hsheaf": "HSheaf {k} #0 #1",
    "Hsheaf3": "HModSheaf {k} 3 #0 #1",
    "Hsheaf5": "HModSheaf {k} 5 #0 #1",
    "Hsheaf7": "HModSheaf {k} 7 #0 #1",
    # the cokernels of π(G) → π(G/H) for the first unstable groups, and their contractions
    # (Interface/MotivicGroups.lean); `AsokFaselS` is 𝐒_n for even n and `AsokFaselT` is 𝐓_n for odd n,
    # the only indices in the data
    "SAF": "AsokFaselS {k} #0",
    "SAFc": "AbSheaf.contracted (AsokFaselS {k} #0) nat#1",
    "TAF": "AsokFaselT {k} #0",
    "TAFc": "AbSheaf.contracted (AsokFaselT {k} #0) nat#1",
    "Tprimec": "AbSheaf.contracted (TprimeSheaf {k} #0) nat#1",
    "DWendt": "SpinOddCokernel {k} #0",
    "DWendtc": "AbSheaf.contracted (SpinOddCokernel {k} #0) nat#1",
    "DWendtp": "SpinEvenCokernel {k} #0",
    "DWendtpc": "AbSheaf.contracted (SpinEvenCokernel {k} #0) nat#1",
}


def _sheaf_on_all_morphisms(name: str, fld: str | None) -> str:
    """The Lean sheaf on all morphisms of smooth schemes over the base `fld`."""
    if fld in NOT_A_FIELD:
        return SHEAF_OVER_RING_LEAN.get(name, SHEAF_LEAN[name])
    return SHEAF_LEAN[name]


# the atlases whose cells are finitely generated real definitions (AtlasOfSpheres/TauCeti.lean), so that a
# completed or rationalized item can be stated as `G ⊗ ℤ_p`
GROUP_PI = {
    "classical_su": "SUPi",
    "classical_so": "SOPi",
    "classical_sp": "CompactSpPi",
}
REAL_KINDS = frozenset({"classical_unstable", "classical_stable", *GROUP_PI})
# the atlases whose localized items are stated with a tensor product. That G ⊗ ℤ_p is the p-completion needs finitely
# generated groups: Serre for the spheres and the compact Lie groups (simply connected finite complexes, or with
# such a covering), the exceptional ones included, Segal 1971 (Proposition 5 and the sentence after it) for the
# stable maps {S^V; S^W}_G of a finite group G, so for every stable C₂ cell. The motivic groups are not known to be
LOCALIZED_KINDS = REAL_KINDS | {"c2_stable", "classical_exceptional"}
# bases in which 2 is not invertible. The Lean spectrum `KQ` is meant for 2 invertible (HermitianKSpectrum.lean)
# the motivic atlases: an item with the characteristic inverted, or rationalized, tensors cell and value with
# ℤ[1/e] (e the exponential characteristic of the base field) or with ℚ. Their groups are not finitely
# generated, so a completion at a prime is not a tensor product and stays unstated (SPEC §4.13)
TENSOR_KINDS = frozenset(
    {
        "motivic_stable",
        "motivic_unstable",
        "eta_periodic",
        "motivic_sl",
        "motivic_sp",
        "motivic_spin",
        "motivic_exceptional",
    }
)
# Of these, the atlases whose items completed at a prime p are stated as `F ⊗ ℤ_[p]` too, and only for a value
# that is a finite p-group (`_iso_tensor`): the narrow reading of "completed at p" on an unstable sheaf, decided by
# Konrad (decision 32 (a) of research/lean-plan.md, 2026-12-19); a completion of sheaves may later replace it,
# with this reading as a lemma. The statement then says that `F ⊗ ℤ_(p)` is the
# value (ℤ_(p) → ℤ_p is faithfully flat), which is the p-primary part of F if F is torsion. It is not a statement
# about a p-completion of F: `F ⊗ ℤ_p` is that only for finitely generated F, and the sheaves are not.
TORSION_PART_KINDS = frozenset({"motivic_unstable"})
# the atlases whose items completed at a prime are stated on a completion of the sphere spectrum, an object of
# SH with the universal property (`SphereCompletion`, MotivicCompletion.lean): the statement holds for every
# completion, and that one exists is not proved (SPEC §4.13)
SPHERE_KINDS = frozenset({"motivic_stable", "motivic_spectra"})
TWO_NOT_INVERTIBLE = frozenset({"Spec_Z", "char2_field"})
# Morel's F^{𝔸¹}(1), the free strongly 𝔸¹-invariant sheaf of groups on 𝔾ₘ: in Lean a structure with the universal
# property (`FA1Gm`, Interface/Motivic.lean), not a sheaf with a name. A cell whose value is this symbol states
# that there is such a structure with the cell as its sheaf of groups, so that one exists is a part of the
# statement and no hypothesis of it (SPEC §8)
FREE_A1 = "FA1"
# Du's 𝐏_n = 𝐅^{𝔸¹}(n), n ≥ 3, by the universal property on 𝔾ₘ^{∧ n} (`FA1GmSmash`, Interface/MotivicFree.lean); the
# statement also says that the abelianization is 𝐊^MW_n and that the class is 2 or 3; not what γ₂ and γ₃ are
FREE_A1_DU = "Pdu"
# the cokernel of the unit map 𝐊^MW_4 → 𝐆𝐖^4_4: a property of the cell (`IsUnitCokernelFour`), not a sheaf with a name
UNIT_COKERNEL = "CokUnitGW44"
KQ_SYMBOLS = frozenset({"pi_kq", "pi_f0KQ"})
# symbols that are a group defined for every commutative ring, with no sheaf behind them: the naive Milnor–Witt
# K-theory of the base ring is the degree-n part of Morel's presentation over it (MilnorWitt.lean)
RING_GROUP_LEAN = {
    # K_{2i-1}(F_q) of Quillen, over the finite field the statement binds
    "CyclicFq": "ZMod (Fintype.card {k} ^ nat#0 - 1)",
    # the motivic cohomology of the base field (Interface/MotivicCohomology.lean)
    "Hmot": "MotivicCohomologyGroup {k} #0 #1",
    "KMW_naive": "↥(MilnorWittK.degree {k} #0)",
}
# symbols that are rational by their name, read only in a rationalized item, where the group is tensored with ℚ: the
# Adams weight #0 piece of K_{#1} ⊗ ℚ is by the vocabulary the rational motivic cohomology H^{2·#0 − #1}(−, ℚ(#0))
RATIONAL_SYMBOL_LEAN = {
    "KadamsQ": "MotivicCohomologyGroup {k} (2 * #0 - #1) #0",
}
# groups that may be infinitely divisible in part, so that their ℓ-completion is not the tensor product with ℤ_ℓ: in a
# value of the completed sphere they stand completed ℓ-adically, lim A/ℓⁿ
ADICALLY_COMPLETED = frozenset({"Hmot"})
# the Witt sheaf of symmetric bilinear forms, with no assumption on 2 (Interface/EtaPeriodic.lean)
W_CHAR_TWO = "BilinearWittSheaf {k}"
# the atlas's Lean namespace and folder
FOLDER = {
    "motivic_unstable": "Unstable",
    "motivic_stable": "MotivicStable",
    "classical_unstable": "ClassicalUnstable",
    "classical_stable": "ClassicalStable",
    "c2_unstable": "C2Unstable",
    "c2_stable": "C2Stable",
    "etale": "Etale",
    "eta_periodic": "EtaPeriodic",
    "classical_su": "ClassicalSU",
    "classical_so": "ClassicalSO",
    "classical_sp": "ClassicalSp",
    "classical_exceptional": "Exceptional",
    "classical_spectra": "ClassicalSpectra",
    "motivic_spectra": "MotivicSpectra",
    "motivic_sl": "MotivicSL",
    "motivic_sp": "MotivicSp",
    "motivic_spin": "MotivicSpin",
    "motivic_exceptional": "MotivicExceptional",
    "c2_su": "C2SU",
    "c2_spin": "C2Spin",
    "c2_sp": "C2Sp",
    "c2_exceptional": "C2Exceptional",
}
C2_GROUP_KINDS = ("c2_su", "c2_spin", "c2_sp", "c2_exceptional")
Names = Mapping[str, str]  # an index name -> its Lean ℤ expression


def _sphere_valid(v: Names) -> list[str]:
    return [f"1 ≤ {v['n']}", f"0 ≤ {v['i']}"]


def _bigraded_valid(v: Names) -> list[str]:
    return [
        f"{v['q']} ≤ {v['p']}",
        f"0 ≤ {v['q']}",
        f"1 ≤ {v['p']}",
        f"{v['b']} ≤ {v['a']}",
        f"0 ≤ {v['b']}",
    ]


def _split_group_valid(v: Names) -> list[str]:
    return [f"1 ≤ {v['n']}", f"{v['b']} ≤ {v['a']}", f"0 ≤ {v['b']}"]


# kind -> Lean hypotheses (over ℤ index variables) for a cell of the kind; a stable cell needs none
VALID: dict[str, Callable[[Names], list[str]]] = {
    "motivic_unstable": _bigraded_valid,
    "c2_unstable": _bigraded_valid,
    "classical_unstable": _sphere_valid,
    "etale": _sphere_valid,
    "classical_su": _sphere_valid,
    "classical_so": _sphere_valid,
    "classical_sp": _sphere_valid,
    "motivic_sl": _split_group_valid,
    "motivic_sp": lambda v: [*_split_group_valid(v), f"{v['n']} % 2 = 0"],
    "motivic_spin": lambda v: [f"3 ≤ {v['n']}", *_split_group_valid(v)[1:]],
    "motivic_exceptional": lambda v: [
        *_split_group_valid(v),
        " ∨ ".join(f"{v['n']} = {n}" for n in EXCEPTIONAL),
    ],
    **dict.fromkeys(C2_GROUP_KINDS, _split_group_valid),
}


def _sphere_coords(v: Names) -> dict[str, str]:
    return {"k": f"({v['i']} - {v['n']})"}


def _bigraded_coords(v: Names) -> dict[str, str]:
    return {
        "s": f"({v['p']} - {v['q']})",
        "w": v["q"],
        "k": f"({v['a']} - {v['p']})",
        "t": f"({v['b']} - {v['q']})",
        "m": f"(({v['a']} - {v['p']}) - ({v['b']} - {v['q']}))",
    }


def _stable_coords(v: Names) -> dict[str, str]:
    return {"m": f"({v['s']} - {v['w']})"}


def _split_group_coords(v: Names) -> dict[str, str]:
    return {"i": f"({v['a']} - {v['b']})"}


# kind -> coordinate name -> Lean ℤ expression over the index variables (SPEC §2.3); the other kinds have only those
COORDS: dict[str, Callable[[Names], dict[str, str]]] = {
    "motivic_unstable": _bigraded_coords,
    "c2_unstable": _bigraded_coords,
    "motivic_stable": _stable_coords,
    "motivic_spectra": _stable_coords,
    "c2_stable": _stable_coords,
    "classical_unstable": _sphere_coords,
    "etale": _sphere_coords,
    "motivic_sl": _split_group_coords,
    "motivic_sp": _split_group_coords,
    "motivic_spin": _split_group_coords,
    "motivic_exceptional": _split_group_coords,
    **dict.fromkeys(C2_GROUP_KINDS, _split_group_coords),
}


class Unexpressible(Exception):
    """The item has no Lean statement (open value, free text, a base the placeholders do not know...).

    `category` is one of the keys of SKIP_CATEGORIES; the message says what exactly."""

    def __init__(self, msg: str, category: str = "other") -> None:
        super().__init__(msg)
        self.category = category


# why an item has no statement, by category (the site's /lean/ page groups the skipped items so)
SKIP_CATEGORIES: dict[str, str] = {
    # an open value with no bound to state: counted as open, not as a missing statement (`lean.open_values`)
    "open": "the value is open",
    "bound": "a bound of the open value is not a term",
    "free_text": "the value is free text, not a term (W067)",
    "localized": "the value or the map rule is localized: completed at a prime, rationalized or with the characteristic inverted (SPEC §4.9, §4.10)",
    "completed": "a completed value outside an ℓ-adic statement",
    "symbol": "a symbol of the value has no Lean rendering",
    "base": "the placeholders know no ring for the base",
    "requirement": "a requirement of the base has no Lean rendering yet",
    "qualifier": "the map rule's qualifier has no Lean rendering",
    "index": "an index outside the range where the group is defined",
    "level": "the atlas has no sheaves",
    "map": "the map's index transform has no Lean rendering",
    "name": "a name clashes with the base field",
    "expression": "a condition has no Lean rendering",
    "exponent": "an exponent bound has no Lean rendering yet",
    "direct_sum": "a direct-sum rule has no Lean rendering yet (the classical π_i are multiplicative placeholders)",
    "exceptional": "an exceptional group has no Lean definition",
    "c2_group": "the compact groups with an involution have no Lean definition",
    "spin": "the split spin groups have no Lean definition",
    "spectrum": "the spectrum tmf has no Lean definition",
    "other": "other",
}


@dataclass(frozen=True)
class Z:
    """An index that is already a Lean expression over ℤ."""

    e: str


Ix = int | Z


@dataclass
class Ctx:
    fld: str | None
    voc: T.Vocabulary
    symbols: Mapping[str, Mapping[str, Any]]
    kinds: Mapping[str, str]  # atlas id -> kind
    base: str = ""  # the id of the base
    env: Names = field(default_factory=dict)  # param -> Lean ℤ
    hyps: list[str] = field(default_factory=list)
    insts: list[str] = field(default_factory=list)
    exts: list[tuple[str, str, str]] = field(default_factory=list)
    # the sheaves 𝐊^low the statement binds: variable, index (`IsKLow`)
    klows: list[tuple[str, str]] = field(default_factory=list)
    # the prime of an ℓ-adic base, if the statement binds one
    ell: str | None = None
    # whether 2 is invertible in the base (`TWO_NOT_INVERTIBLE`)
    half: bool = True
    # the item's localization: ("completion", p), ("rationalization", 0), ("inversion", 0) (the characteristic) or
    # ("inversion", N) (the primes of N, SPEC §2.6); values are read in it (`localize`)
    loc: tuple[str, int] | None = None
    # the localization tensors the cell and the value, read integrally, with a ring (`TENSOR_KINDS`)
    tensor: bool = False
    # the localization is a completion of the sphere spectrum (`SPHERE_KINDS`): the cell is the homotopy of a
    # completed sphere, which the statement binds, and the value is read as a completed one
    sphere: bool = False
    # which of kq and kgl the completion that the statement binds is of
    completed_spectrum: str | None = None
    # the completion of the sphere is at a prime and at η (`SphereCompletionAtPrimeEta`); only the value 0 and the
    # comparison of two cells are read in it (`iso`)
    eta: bool = False
    # the prime at which the cell is complete by its definition, the K(1)-local sphere (`kinds.complete_at`)
    complete: int | None = None
    # the `[NeZero (a - b)]` that an unstable C₂ cell added for its group structure (`cell`), dropped
    # again when the value is 0 and the statement is `Subsingleton` (`iso`)
    c2_inst: str | None = None
    # hypotheses of the statement over its ℤ variables beyond `hyps` (a family's or a rule's `where`), read
    # by `degree_floor` to choose the level of a motivic unstable cell
    facts: list[str] = field(default_factory=list)

    @deal.ensure(lambda self, h, result: len(set(self.hyps)) == len(self.hyps))
    def hyp(self, h: str) -> None:
        stronger = re.sub(r"^0 ≤ ", "1 ≤ ", h)
        if h not in self.hyps and stronger not in self.hyps:
            self.hyps.append(h)

    @deal.ensure(
        lambda self, i, result: len(set(self.insts)) == len(self.insts)
    )
    def inst(self, i: str) -> None:
        if i not in self.insts:
            self.insts.append(i)


# ---- expressions -------------------------------------------------------------------------

_OPS: dict[type, str] = {
    ast.Add: "+",
    ast.Sub: "-",
    ast.Mult: "*",
    ast.Mod: "%",
    # Python's floor division and Lean's `Int./` (Euclidean) agree for a positive divisor, the only
    # kind expr.py admits
    ast.FloorDiv: "/",
}
_CMPS: dict[type, str] = {
    ast.Eq: "=",
    ast.NotEq: "≠",
    ast.Lt: "<",
    ast.LtE: "≤",
    ast.Gt: ">",
    ast.GtE: "≥",
}


def _enclosed(s: str) -> bool:
    """Whether one pair of parentheses encloses the whole of `s`: `(a)` but not `(a) + (b)`."""
    if not (s.startswith("(") and s.endswith(")")):
        return False
    depth = 0
    for i, c in enumerate(s):
        depth += {"(": 1, ")": -1}.get(c, 0)
        if depth == 0 and i < len(s) - 1:
            return False
    return True


def _strip(s: str) -> str:
    """Without the parentheses around the whole, if there are any."""
    return s[1:-1] if _enclosed(s) else s


def _balanced(s: str) -> bool:
    """Every parenthesis closes, and none closes before it opens."""
    depth = 0
    for c in s:
        depth += {"(": 1, ")": -1}.get(c, 0)
        if depth < 0:
            return False
    return depth == 0


def _closed(s: str) -> bool:
    """A Lean term that can be an argument as it is: a name or number, or enclosed in parentheses."""
    return bool(re.fullmatch(r"[\w.']+", s)) or _enclosed(s)


# what Python writes and Lean does not
_PYTHON_ONLY = re.compile(r"\b(?:and|or|not)\b|//|==|!=|<=|>=")


@deal.post(lambda r: _balanced(r) and not _PYTHON_ONLY.search(r))
def lean_expr(src: object, names: Names) -> str:
    """An expression of the closed language (expr.py) as Lean over ℤ; names are substituted."""
    if isinstance(src, bool):
        raise Unexpressible("a boolean is not an expression", "expression")
    if isinstance(src, int):
        return str(src) if src >= 0 else f"({src})"
    tree = ast.parse(str(src).strip(), mode="eval").body
    return _strip(_lean(tree, names))


def _lean(n: ast.AST, names: Names) -> str:
    if isinstance(n, ast.Constant) and type(n.value) is int:
        return str(n.value) if n.value >= 0 else f"({n.value})"
    if isinstance(n, ast.Name):
        if n.id not in names:
            raise Unexpressible(f"unknown name {n.id}", "expression")
        return names[n.id]
    if isinstance(n, ast.BinOp) and type(n.op) in _OPS:
        return f"({_lean(n.left, names)} {_OPS[type(n.op)]} {_lean(n.right, names)})"
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
        return _lean_call(n.func.id, n.args, names)
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
        return f"(-{_lean(n.operand, names)})"
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.Not):
        return f"(¬{_lean(n.operand, names)})"
    if isinstance(n, ast.BoolOp):
        op = " ∧ " if isinstance(n.op, ast.And) else " ∨ "
        return "(" + op.join(_lean(v, names) for v in n.values) + ")"
    if isinstance(n, ast.Compare):
        parts, left = [], _lean(n.left, names)
        for cop, c in zip(n.ops, n.comparators, strict=True):
            right = _lean(c, names)
            parts.append(f"{_strip(left)} {_CMPS[type(cop)]} {_strip(right)}")
            left = right
        return parts[0] if len(parts) == 1 else "(" + " ∧ ".join(parts) + ")"
    raise Unexpressible(f"cannot render {type(n).__name__}", "expression")


# the functions of expr.py that are functions `ℤ → ℕ` in Core.lean
NAT_FUNCS = {
    "adams_m": "adamsM",
    "two_part": "twoPart",
    "factorial": "factorialZ",
    "gcd24": "gcd24",
}


def _lean_call(name: str, args: list[ast.expr], names: Names) -> str:
    if name == "is_prime" and len(args) == 1:
        return f"Nat.Prime (Int.toNat {paren_arg(_lean(args[0], names))})"
    if name in NAT_FUNCS and len(args) == 1:
        # a function ℤ → ℕ, read over ℤ here; `nexpr` takes it as ℕ directly
        arg = paren_arg(_strip(_lean(args[0], names)))
        return f"({NAT_FUNCS[name]} {arg} : ℤ)"
    if name == "prime_part" and len(args) == 2:
        p, n = (paren_arg(_strip(_lean(a, names))) for a in args)
        return f"(primePart {p} {n} : ℤ)"
    raise Unexpressible(
        f"the function {name} has no Lean rendering", "expression"
    )


@deal.post(_closed)
@deal.ensure(lambda s, result: result in (s, f"({s})"))
def paren_arg(s: str) -> str:
    """As the argument of a Lean function."""
    return s if re.fullmatch(r"[\w.']+", s) or _enclosed(s) else f"({s})"


# the size of the group in an item about the stable row alone, which the atlas writes `n >= 1000` (SPEC §2.11)
STABLE_ROW = "∞"
STABLE_ONLY = re.compile(r"\bn >= 1000 and ")


def ix_of(i: T.Index, ctx: Ctx) -> Ix:
    """A term's index (integer or template source) as an index of the statement."""
    if isinstance(i, int):
        return i
    if ctx.env.get(i) == STABLE_ROW:
        return INFTY
    e = lean_expr(i, ctx.env)
    if STABLE_ROW in e:
        raise Unexpressible(f"the index {i} of a stable group", "index")
    return Z(e)


def indices(d: Mapping[str, T.Index], ctx: Ctx) -> dict[str, Ix]:
    return {name: ix_of(i, ctx) for name, i in d.items()}


@deal.post(_closed)
def zexpr(i: Ix) -> str:
    """An index in a slot over ℤ."""
    if isinstance(i, int):
        return str(i) if i >= 0 else f"({i})"
    return i.e if re.fullmatch(r"[\w.]+", i.e) else f"({i.e})"


# a whole index that is a call of one of NAT_FUNCS, as `lean_expr` renders it (the outer parentheses stripped)
NAT_CALL = re.compile(
    rf"((?:{'|'.join([*NAT_FUNCS.values(), 'primePart'])}) .+) : ℤ"
)


@deal.post(_balanced)
@deal.ensure(
    lambda i, ctx, result: (
        isinstance(i, int)
        or NAT_CALL.fullmatch(i.e)
        or any(h.endswith(f"≤ {i.e}") for h in ctx.hyps)
    )
)
def nexpr(i: Ix, ctx: Ctx) -> str:
    """An index in a slot over ℕ; its hypothesis `0 ≤ i` goes to the statement."""
    if isinstance(i, int):
        if i < 0:
            raise Unexpressible(f"negative index {i} in a slot over ℕ", "index")
        return str(i)
    nat = NAT_CALL.fullmatch(i.e)
    if nat:  # a natural number already: no `0 ≤` hypothesis, no `toNat`
        return f"({nat[1]})"
    ctx.hyp(f"0 ≤ {i.e}")
    if re.fullmatch(r"\w+", i.e):
        return f"{i.e}.toNat"
    return f"(Int.toNat ({i.e}))"


# ---- cells ---------------------------------------------------------------------------------

# Lean's connectives and relations over ℤ as Python, for `degree_floor`
_LEAN_PY = (
    ("∧", " and "),
    ("∨", " or "),
    ("¬", " not "),
    ("≤", "<="),
    ("≥", ">="),
    ("≠", "!="),
)


def _py(e: str) -> str:
    """A Lean condition or expression over ℤ as Python."""
    for a, b in _LEAN_PY:
        e = e.replace(a, b)
    return re.sub(r"(?<![<>!=])=(?!=)", "==", e).replace("/", "//")


def degree_floor(a: Ix, b: Ix, facts: list[str]) -> int | None:
    """The least degree `a - b` of the cell π_{a,b} over the statement's instances, `facts` its hypotheses
    over its ℤ variables; None when it cannot be read off. Exact for integer indices; otherwise the least
    value at the integer points of a box of sample values that satisfy `facts`. Each such point is an
    instance, so the result is never below the true least degree; it can be above it when that lies outside
    the box, and then `omega` refuses the level's degree condition in Lean."""
    if isinstance(a, int) and isinstance(b, int):
        return a - b
    src = [_py(f"({x})") for x in facts]
    deg = _py(f"({zexpr(a)}) - ({zexpr(b)})")
    try:
        trees = [ast.parse(x, mode="eval") for x in [deg, *src]]
    except SyntaxError:
        return None
    if any(isinstance(n, ast.Call) for t in trees for n in ast.walk(t)):
        return None
    names = sorted(
        {n.id for t in trees for n in ast.walk(t) if isinstance(n, ast.Name)}
    )
    if len(names) > 5:
        return None
    try:
        f = eval(  # arithmetic and comparisons over the names only (checked above)
            f"lambda {', '.join(names) or '_'}: ({deg}) if ({' and '.join(src) or 'True'}) else None",
            {"__builtins__": {}},
        )
    except SyntaxError:
        return None
    box = range(-3, 13) if len(names) <= 4 else range(-2, 10)
    found = [
        d
        for pt in itertools.product(box, repeat=len(names))
        if (d := f(*pt)) is not None
    ]
    return min(found) if found else None


# a motivic unstable cell below the abelian level (`cell`): `UnstablePiSet` or `UnstablePiGrp`
MOT_SUB = re.compile(r"\(?UnstablePi(Set|Grp) ")


def mot_sub(lhs: str) -> str | None:
    """`Set` or `Grp` for a motivic unstable cell of sets or of groups, None otherwise."""
    m = MOT_SUB.match(lhs)
    return m[1] if m else None


def need_field(ctx: Ctx, what: str) -> str:
    if ctx.fld is None:
        raise Unexpressible(f"{what} needs a base field", "base")
    return ctx.fld


Indices = Mapping[str, Ix]


def cell(
    kind: str, level: str, t: Indices, s: Indices, ctx: Ctx
) -> tuple[str, bool]:
    """The cell's sheaf (level sheaf) or group, and whether the group is commutative."""
    if kind in SHEAF_CELLS:
        sh, comm = SHEAF_CELLS[kind](t, s, ctx)
        return (sh if level == "sheaf" else f"({sh}).sections"), comm
    if level == "sheaf":
        raise Unexpressible(f"no sheaves in the {kind} atlas", "level")
    if kind not in GROUP_CELLS:
        raise Unexpressible(f"unknown kind {kind}", "other")
    return GROUP_CELLS[kind](t, s, ctx)


def _motivic_unstable(t: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    """π_{a,b} is a sheaf of abelian groups for a - b ≥ 2, of groups for a - b = 1 and of (pointed) sets
    for a = b (`Core.lean`); the placeholder of the level checks its degree condition by `omega`."""
    k = need_field(ctx, "the motivic atlas")
    sphere = f"MotSphere {k} {nexpr(t['p'], ctx)} {nexpr(t['q'], ctx)}"
    return _unstable_pi(k, sphere, s, ctx)


def _unstable_pi(k: str, space: str, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    """π_{a,b} of a pointed motivic space over `k`."""
    degree = degree_floor(s["a"], s["b"], [*ctx.facts, *ctx.hyps])
    if degree is None or degree >= 2:
        name = "UnstablePi"
    else:
        name = "UnstablePiGrp" if degree == 1 else "UnstablePiSet"
    return (
        f"{name} {k} ({space}) {nexpr(s['a'], ctx)} {nexpr(s['b'], ctx)}",
        name == "UnstablePi",
    )


def _split_group(name: str) -> Callable[[Indices, Indices, Ctx], Any]:
    """π_{a,b} of SLₙ, of the symplectic group of matrices of size n or of Spinₙ (Interface/MotivicGroups.lean)."""

    def group(t: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
        k = need_field(ctx, "the motivic atlas")
        if t["n"] == INFTY:
            raise Unexpressible(
                "the stable split group has no Lean definition", "index"
            )
        return _unstable_pi(k, f"{name} {k} {nexpr(t['n'], ctx)}", s, ctx)

    return group


# the motivic spaces of the split exceptional groups by their rank (Interface/MotivicGroups.lean)
SPLIT_EXCEPTIONAL = {
    2: "MotG2",
    4: "MotF4",
    6: "MotE6",
    7: "MotE7",
    8: "MotE8",
}


def _split_exceptional(t: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    """π_{a,b} of the split G₂, F₄, E₆, E₇ or E₈. A rank that is a variable goes into `MotExceptional`, a function on
    ℕ whose value at other numbers means nothing; the hypotheses of the statement keep it to the five ranks."""
    k = need_field(ctx, "the motivic atlas")
    n = t["n"]
    if isinstance(n, Z):
        return _unstable_pi(k, f"MotExceptional {k} {nexpr(n, ctx)}", s, ctx)
    if n not in SPLIT_EXCEPTIONAL:
        raise Unexpressible(
            "this split exceptional group has no Lean definition",
            "exceptional",
        )
    return _unstable_pi(k, f"{SPLIT_EXCEPTIONAL[n]} {k}", s, ctx)


# the prime of the K(1)-local sphere, read off a spectrum number `100 + p` that contains a variable
_K1_PRIME = re.compile(rf"{K1_LOCAL} \+ (\w+)")


def above_k1(e: str, facts: list[str]) -> bool:
    """Whether the hypotheses keep the spectrum number `e` above `K1_LOCAL`: none of the numbers from 0 to
    `K1_LOCAL` satisfies them, in any degree of a box."""
    src = [_py(f"({x})") for x in facts]
    names = {
        n.id
        for x in src
        for n in ast.walk(ast.parse(x, mode="eval"))
        if isinstance(n, ast.Name)
    }
    if not src or not names <= {e, "k"}:
        return False
    f = eval(  # comparisons over the two indices only (checked above)
        f"lambda {e}, k: ({' and '.join(src)})", {"__builtins__": {}}
    )
    return not any(f(n, k) for n in range(K1_LOCAL + 1) for k in range(-24, 25))


def _classical_spectra(t: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    """π_k of ko, of ku or of a K(1)-localization `L` of the sphere (Interface/Spectra.lean); tmf has no Lean
    definition. A spectrum number that is a variable is a K(1)-local sphere: the rule must put it above `K1_LOCAL`."""
    e, k = t["e"], zexpr(s["k"])
    if isinstance(e, Z) and e.e.isdigit():
        e = int(e.e)
    if e in (1, 2):
        return f"{'KoPi' if e == 1 else 'KuPi'} {k}", True
    if isinstance(e, int):
        if e <= K1_LOCAL:
            raise Unexpressible(
                "this spectrum has no Lean definition", "spectrum"
            )
        ctx.complete = e - K1_LOCAL
        p = str(ctx.complete)
    elif hit := _K1_PRIME.fullmatch(e.e):
        p = nexpr(Z(hit[1]), ctx)
    elif above_k1(e.e, [*ctx.facts, *ctx.hyps]):
        # the numbers above 100 that name a spectrum are the 100 + p, p a prime
        p = nexpr(Z(f"{e.e} - {K1_LOCAL}"), ctx)
        ctx.inst(f"[Fact (Nat.Prime {p})]")
    else:
        raise Unexpressible(
            "a statement about ko, ku and tmf together: tmf has no Lean definition",
            "spectrum",
        )
    ctx.inst(f"(L : KOneLocalSphere {p})")
    return f"L.Pi {k}", True


# the two motivic spectra by their number (`Interface/Motivic.lean`)
MOTIVIC_SPECTRA = {1: "kq", 2: "kgl"}


def fixed_spectrum(e: str, facts: list[str]) -> int | None:
    """The number of the motivic spectrum that the hypotheses of a rule fix: the one of 1 and 2 with which
    they hold at some point of a box; None when both do, or neither."""
    src = [_py(f"({x})") for x in facts]
    names = {
        n.id
        for x in src
        for n in ast.walk(ast.parse(x, mode="eval"))
        if isinstance(n, ast.Name)
    }
    if e not in names or len(names) > 5:
        return None
    others = sorted(names - {e})
    f = eval(  # comparisons over the indices only (checked above)
        f"lambda {', '.join([e, *others])}: ({' and '.join(src)})",
        {"__builtins__": {}},
    )
    box = range(-12, 13) if len(others) <= 3 else range(-8, 9)
    found = [
        n
        for n in MOTIVIC_SPECTRA
        if any(f(n, *pt) for pt in itertools.product(box, repeat=len(others)))
    ]
    return found[0] if len(found) == 1 else None


def _motivic_spectra(t: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    """π_{s,w} of very effective hermitian K-theory 𝐤𝐪 or algebraic K-theory 𝐤𝐠𝐥; completed at a prime,
    of a completion of the spectrum, which the statement binds (`SpectrumCompletion`)."""
    k = need_field(ctx, "the motivic atlas")
    spectrum = t["e"]
    e: int | None = None
    if isinstance(spectrum, int):
        e = spectrum
    elif isinstance(spectrum, Z) and spectrum.e.isdigit():
        e = int(spectrum.e)
    elif isinstance(spectrum, Z):
        e = fixed_spectrum(spectrum.e, [*ctx.facts, *ctx.hyps])
    if e is None or e not in MOTIVIC_SPECTRA:
        raise Unexpressible("a statement about two spectra at once", "spectrum")
    name = MOTIVIC_SPECTRA[e]
    degrees = f"{zexpr(s['s'])} {zexpr(s['w'])}"
    if ctx.sphere:
        assert ctx.loc is not None
        ctx.completed_spectrum = name
        c = f"C_{k}" if re.fullmatch(r"\w+", k) else "C_c"
        ctx.inst(
            f"({c} : SpectrumCompletion {k} ({name}Spectrum {k}) {ctx.loc[1]})"
        )
        return f"{c}.pi {degrees}", True
    return f"Pi{name.upper()} {k} {degrees}", True


def _motivic_stable(_: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    k = need_field(ctx, "the motivic atlas")
    if ctx.sphere:
        assert ctx.loc is not None
        # one completion of the sphere for each base the statement names
        c = f"S_{k}" if re.fullmatch(r"\w+", k) else "S_c"
        sphere = "SphereCompletionAtPrimeEta" if ctx.eta else "SphereCompletion"
        ctx.inst(f"({c} : {sphere} {k} {ctx.loc[1]})")
        return (
            f"CompletedStablePi {k} {c} {zexpr(s['s'])} {zexpr(s['w'])}",
            True,
        )
    return f"StablePi {k} {zexpr(s['s'])} {zexpr(s['w'])}", True


def _eta_periodic(_: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    k = need_field(ctx, "the η-periodic atlas")
    return f"EtaPeriodicPi {k} {zexpr(s['m'])}", True


Cell = Callable[[Indices, Indices, Ctx], tuple[str, bool]]


def _degree(i: Ix, ctx: Ctx) -> tuple[str, bool]:
    """The degree of a π_i as a natural number, and whether the group is commutative whatever the hypotheses say.
    π_0 is no group at all; a variable i gets `[NeZero i]`."""
    if isinstance(i, int):
        if i < 1:
            raise Unexpressible("π_0 is not a group", "index")
        return nexpr(i, ctx), i >= 2
    degree = nexpr(i, ctx)
    ctx.inst(f"[NeZero {degree}]")
    return degree, False


def _classical_unstable(t: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    n = nexpr(t["n"], ctx)
    i, comm = _degree(s["i"], ctx)
    return f"Additive (SpherePi {n} {i})", comm


# the stable group of each: the colimit over n (ClassicalStableGroups.lean), the row n = ∞ (SPEC §2.11)
STABLE_GROUP_PI = {
    "SUPi": "SUStablePi",
    "SOPi": "SOStablePi",
    "CompactSpPi": "SpStablePi",
}


def _classical_group(name: str) -> Cell:
    """π_i of SU(n), SO(n) or Sp(n) at the identity (ClassicalGroups.lean), of SU, SO or Sp for n = ∞."""

    def group(t: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
        if t["n"] == INFTY:
            i, comm = _degree(s["i"], ctx)
            return f"Additive ({STABLE_GROUP_PI[name]} {i})", comm
        n = nexpr(t["n"], ctx)
        i, comm = _degree(s["i"], ctx)
        return f"Additive ({name} {n} {i})", comm

    return group


# the exceptional groups with a Lean definition, by their rank (ExceptionalGroups.lean): the automorphisms of the
# octonions and of the compact Albert algebra, the automorphisms of the complex Albert algebra that preserve
# the determinant and the Hermitian form, those of Freudenthal's space that preserve its cross product and
# its Hermitian form, and those of the Lie algebra 𝔢₈^ℂ that preserve its Hermitian form
EXCEPTIONAL_PI = {2: "G2Pi", 4: "F4Pi", 6: "E6Pi", 7: "E7Pi", 8: "E8Pi"}


def _exceptional(t: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    """π_i of G₂, F₄, E₆, E₇ or E₈ at the identity (ExceptionalGroups.lean).
    π_1 of a topological group at 1 is commutative too (TopologicalGroupPi.lean), so a given i ≥ 1 is."""
    name = EXCEPTIONAL_PI.get(t["n"]) if isinstance(t["n"], int) else None
    if name is None:
        raise Unexpressible(
            "this exceptional group has no Lean definition", "exceptional"
        )
    i, comm = _degree(s["i"], ctx)
    return f"Additive ({name} {i})", comm or isinstance(s["i"], int)


def _etale(t: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    """πᵢ of the Bousfield–Kan completion (BousfieldKan.lean): a group for i ≥ 1, abelian for i ≥ 2."""
    i, comm = _degree(s["i"], ctx)
    return f"EtalePi ℓ {nexpr(t['n'], ctx)} {i}", comm


def _classical_stable(_: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    return f"StableStem {zexpr(s['k'])}", True


def _c2_unstable(t: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    """π_{a-b}(Map_*(S^{bσ}, S^{p,q})^{C₂}) (`Equivariant.lean`): a group for a - b ≥ 1, abelian for
    a - b ≥ 2, a pointed set for a = b."""
    a, b = s["a"], s["b"]
    if isinstance(a, int) and isinstance(b, int):
        if a - b < 1:
            raise Unexpressible(
                "π^{C₂}_{a,a} is only a pointed set, not a group", "index"
            )
        return f"Additive ({c2_set(t, s, ctx)})", a - b >= 2
    ctx.c2_inst = f"[NeZero ({nexpr(a, ctx)} - {nexpr(b, ctx)})]"
    ctx.inst(ctx.c2_inst)
    return f"Additive ({c2_set(t, s, ctx)})", False


# the stable group with its involution: the colimit over n in groups (EquivariantGroupsStable.lean)
C2_STABLE_GROUP = {"C2SpinPi": "C2SpinStableGroup"}


def _c2_group(name: str) -> Cell:
    """π^{C₂}_{a,b} of SU(n), Sp(n), Spin(n) or the exceptional group of rank n with the split involution
    (`EquivariantGroups.lean`, `EquivariantSpin.lean`, `EquivariantExceptional.lean`), like `_c2_unstable`."""

    def group(t: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
        if t["n"] == INFTY:
            if name not in C2_STABLE_GROUP:
                raise Unexpressible(
                    "this stable group with an involution has no Lean definition",
                    "index",
                )
            head = C2_STABLE_GROUP[name]
        else:
            head = f"{name} {nexpr(t['n'], ctx)}"
        a, b = s["a"], s["b"]
        lhs = f"Additive ({head} {nexpr(a, ctx)} {nexpr(b, ctx)})"
        if isinstance(a, int) and isinstance(b, int):
            if a - b < 1:
                raise Unexpressible(
                    "π^{C₂}_{a,a} is only a pointed set in Lean, not a group",
                    "index",
                )
            return lhs, a - b >= 2
        ctx.c2_inst = f"[NeZero ({nexpr(a, ctx)} - {nexpr(b, ctx)})]"
        ctx.inst(ctx.c2_inst)
        return lhs, False

    return group


def _c2_stable(_: Indices, s: Indices, ctx: Ctx) -> tuple[str, bool]:
    return f"C2StablePi {zexpr(s['s'])} {zexpr(s['w'])}", True


# the kinds whose cells are sheaves (their groups: the sections over the base field), and those with groups only
SHEAF_CELLS: dict[str, Cell] = {
    "motivic_unstable": _motivic_unstable,
    "motivic_stable": _motivic_stable,
    "eta_periodic": _eta_periodic,
    "motivic_sl": _split_group("MotSL"),
    "motivic_sp": _split_group("MotSp"),
    "motivic_spin": _split_group("MotSpin"),
    "motivic_exceptional": _split_exceptional,
    "motivic_spectra": _motivic_spectra,
}
GROUP_CELLS: dict[str, Cell] = {
    "classical_unstable": _classical_unstable,
    "classical_stable": _classical_stable,
    "c2_unstable": _c2_unstable,
    "c2_stable": _c2_stable,
    "etale": _etale,
    **{kind: _classical_group(name) for kind, name in GROUP_PI.items()},
    "classical_exceptional": _exceptional,
    "c2_su": _c2_group("C2SUPi"),
    "c2_sp": _c2_group("C2SpPi"),
    "c2_spin": _c2_group("C2SpinPi"),
    "c2_exceptional": _c2_group("C2ExcPi"),
    "classical_spectra": _classical_spectra,
}


def c2_set(t: Indices, s: Indices, ctx: Ctx) -> str:
    """The unstable C₂ cell `π^{C₂}_{a,b}(S^{p,q})` as a type (`C2Pi`, `Equivariant.lean`), without its
    group structure: a vanishing statement and a map's function need none, and hold for a = b too."""
    return (
        f"C2Pi {nexpr(t['p'], ctx)} {nexpr(t['q'], ctx)} "
        f"{nexpr(s['a'], ctx)} {nexpr(s['b'], ctx)}"
    )


C2_GROUP = re.compile(r"Additive \((C2(?:|SU|Sp|Spin|Exc)Pi .+)\)")


# a condition on the cells of one spectrum
ONE_SPECTRUM = re.compile(r"e == (\d+) and (.+)")


def quantify(
    kind: str, where: str, ctx: Ctx
) -> tuple[list[str], dict[str, Ix], dict[str, Ix]]:
    """A statement about every cell of a kind with `where`: the index names, which become variables over ℤ, and
    the target and source they make. The conditions go to the hypotheses. An item about the row n = ∞ alone is about
    the stable group, and has no variable n: at a finite n ≥ 1000 it would be false in high degrees."""
    k = KINDS[kind]
    if k.target == ("n",) and STABLE_ONLY.search(where):
        v = {n: n for n in k.source}
        ctx.env = {**v, "n": STABLE_ROW}
        ctx.hyp(lean_expr(STABLE_ONLY.sub("", where), ctx.env))
        for h in VALID[kind](ctx.env):
            if STABLE_ROW not in h:
                ctx.hyp(h)
        return [*k.source], {"n": INFTY}, {n: Z(n) for n in k.source}
    one = kind == "classical_spectra" and ONE_SPECTRUM.fullmatch(where)
    if one:  # a statement about one spectrum: its number is no variable
        v = {n: n for n in k.source}
        ctx.env = v
        ctx.hyp(lean_expr(one[2], ctx.env))
        return (
            [*k.source],
            {"e": int(one[1])},
            {n: Z(n) for n in k.source},
        )
    names = [*k.target, *k.source]
    v = {n: n for n in names}
    ctx.env = {**v, **COORDS[kind](v)} if kind in COORDS else v
    if where:  # a base change may hold for every cell
        ctx.hyp(lean_expr(where, ctx.env))
    for h in VALID[kind](v) if kind in VALID else []:
        ctx.hyp(h)
    return names, {n: Z(n) for n in k.target}, {n: Z(n) for n in k.source}


# ---- values --------------------------------------------------------------------------------


def _fill(pat: str, idx: tuple[T.Index, ...], ctx: Ctx) -> str:
    """A symbol's Lean pattern with its indices (`#0` over ℤ, `nat#0` over ℕ) and the field `{k}`."""

    def slot(m: re.Match[str]) -> str:
        i = ix_of(idx[int(m.group(2))], ctx)
        return nexpr(i, ctx) if m.group(1) else zexpr(i)

    out = re.sub(r"(nat)?#(\d+)", slot, pat)
    if "{k}" in out:
        out = out.replace("{k}", need_field(ctx, "this symbol"))
    return out


def _cell_symbol(sym: Mapping[str, Any], t: T.Sym, ctx: Ctx, level: str) -> str:
    """A symbol that stands for a cell of an atlas, inside an abelian value; at sheaf level the cell of an atlas
    without sheaves is the constant sheaf."""
    spec = sym["cell"]

    def fill(side: str) -> dict[str, Ix]:
        out: dict[str, Ix] = {}
        for name, v in (spec.get(side) or {}).items():
            m = re.fullmatch(r"#(\d+)", str(v))
            out[name] = ix_of(t.idx[int(m.group(1))], ctx) if m else int(v)
        return out

    kind = ctx.kinds[spec["atlas"]]
    constant = level == "sheaf" and kind not in SHEAF_CELLS
    g, _ = cell(
        kind,
        "sections" if constant else level,
        fill("target"),
        fill("source"),
        ctx,
    )
    if constant:
        return f"AbSheaf.const {need_field(ctx, 'a constant sheaf')} ({g})"
    sub = mot_sub(g)
    if sub == "Set" or (sub and level == "sheaf"):
        raise Unexpressible(
            "a cell of sets or of groups inside an abelian value", "index"
        )
    return g


def _local_ring(ctx: Ctx) -> str:
    """ℤ_[p] for an item completed at p, ℚ for a rationalized one, ℤ[1/e] for one with the characteristic
    inverted: e is the exponential characteristic of the base field (1 in characteristic 0, so that
    nothing is inverted there); ℤ[1/N] for one with fixed primes inverted, N their product (`ctx.loc` is
    ("inversion", N), SPEC §2.6)."""
    assert ctx.loc is not None
    kind, p = ctx.loc
    if kind == "inversion" and p:
        return f"(Localization.Away ({p} : ℤ))"
    if kind == "inversion":
        k = need_field(ctx, "an inverted characteristic")
        if k in NOT_A_FIELD:
            raise Unexpressible(
                "an inverted characteristic over a base that is not a field",
                "localized",
            )
        return f"(Localization.Away (ringExpChar {k} : ℤ))"
    return f"ℤ_[{p}]" if kind == "completion" else "ℚ"


def _local_order(n: T.Index, ctx: Ctx) -> None:
    """A cyclic summand ℤ/n of a localized value: n a concrete power of p (completed at p), n concrete and
    prime to N (the primes of N inverted); none after a rationalization. Anything else would not be the
    localized group the value names."""
    assert ctx.loc is not None
    kind, p = ctx.loc
    if kind == "inversion" and p:
        if isinstance(n, int) and n > 1 and math.gcd(n, p) == 1:
            return
        raise Unexpressible(
            f"Z/{n} in a value with the primes of {p} inverted", "localized"
        )
    q = n if isinstance(n, int) else None
    while kind == "completion" and q is not None and q > 1 and q % p == 0:
        q //= p
    if q != 1:
        raise Unexpressible(
            f"Z/{n} in a value {'completed at ' + str(p) if kind == 'completion' else 'rationalized'}",
            "localized",
        )


def localization(dom: Domain, it: Item) -> tuple[str, int] | None:
    """The item's localization as `Ctx.loc`, or None for an integral item. The atlases of
    `LOCALIZED_KINDS` state completed and rationalized values (their groups are finitely generated, so the
    p-completion is G ⊗ ℤ_p), those of `TENSOR_KINDS` rationalized values and values with the characteristic
    inverted (`Ctx.tensor`), those of `SPHERE_KINDS` values completed at a prime, on a completion of the
    sphere (`Ctx.sphere`), at the prime and η too (`Ctx.eta`); the others and a prime without a `Fact` instance
    stay unstated."""
    loc = it.localization or dom.bases[it.base.id].localization
    if not loc:
        return None
    if loc["kind"] == "completion":
        how = f"completed at {loc['at']}{' and η' if loc.get('eta') else ''}"
    elif loc["kind"] == "rationalization":
        how = "rationalized"
    else:
        how = "characteristic inverted"
    kind = dom.atlases[it.atlas].kind
    primes = T.inverted_primes(loc)
    if primes is not None:
        # the cell tensored with ℤ[1/N], in the atlases of finitely generated groups (SPEC §2.6)
        # and in the motivic ones, where F ⊗ ℤ[1/N] is F[1/N] for every sheaf F of abelian groups
        if kind not in LOCALIZED_KINDS | TENSOR_KINDS:
            raise Unexpressible(
                f"localized ({', '.join(map(str, primes))} inverted), not an integral value",
                "localized",
            )
        return ("inversion", math.prod(primes))
    if kind in TENSOR_KINDS and not loc.get("eta"):
        if loc["kind"] == "inversion":
            return ("inversion", 0)
        if loc["kind"] == "rationalization":
            return ("rationalization", 0)
        if loc["kind"] == "completion" and kind in TORSION_PART_KINDS:
            p = int(loc["at"])
            if p not in FACT_PRIMES:
                raise Unexpressible(
                    f"localized ({how}); no instance `Fact (Nat.Prime {p})`",
                    "localized",
                )
            return ("completion", p)
    if (
        # not G ⊗ ℤ_ℓ of an integral group; a completion at η only of the sphere spectrum (SPEC §4.13)
        (loc.get("eta") and kind not in SPHERE_KINDS)
        or loc["kind"] == "inversion"
        or kind not in LOCALIZED_KINDS | SPHERE_KINDS
        or (kind in SPHERE_KINDS and loc["kind"] != "completion")
    ):
        raise Unexpressible(
            f"localized ({how}), not an integral value", "localized"
        )
    if loc["kind"] == "rationalization":
        return ("rationalization", 0)
    p = int(loc["at"])
    if p not in FACT_PRIMES:
        raise Unexpressible(
            f"localized ({how}); no instance `Fact (Nat.Prime {p})`",
            "localized",
        )
    return ("completion", p)


def tensored(x: str, level: str, ctx: Ctx) -> str:
    """`x ⊗ A` for the ring `A` of the item's localization: a group, or a sheaf (`AbSheaf.tensor`)."""
    if level == "sheaf":
        return f"AbSheaf.tensor ({x}) {_local_ring(ctx)}"
    return f"TensorProduct ℤ ({x}) {_local_ring(ctx)}"


def _locally_torsion_reading(lhs: str, level: str, ctx: Ctx) -> bool:
    """Whether the cell is a rationalized sheaf of groups (`UnstablePiGrp`, a = b + 1): "rationally 0" on it is read
    as `GrpSheaf.IsLocallyTorsion`, every section locally of finite order (decision 36, the present reading until a
    rationalization of sheaves of groups exists; on abelian sheaves it is `F ⊗ ℚ = 0`, `LocallyTorsion.lean`)."""
    return (
        level == "sheaf"
        and ctx.loc == ("rationalization", 0)
        and lhs.startswith("UnstablePiGrp ")
    )


def localize(
    lhs: str,
    comm: bool,
    kind: str,
    s: Indices,
    ctx: Ctx,
    level: str = "sections",
) -> str:
    """The cell of a localized item: `G ⊗ ℤ_[p]` (completed at p), `G ⊗ ℚ` (rationalized) or `G ⊗ ℤ[1/e]`
    (the characteristic inverted), for a sheaf `AbSheaf.tensor`.
    π_i with a variable i is commutative under the hypothesis `[Nontrivial (Fin i)]` (i ≥ 2)."""
    if ctx.loc is None or ctx.sphere:
        return lhs
    if ctx.tensor:
        if not comm:
            if _locally_torsion_reading(lhs, level, ctx):
                return lhs  # read in `iso`: rationally 0 is locally torsion
            raise Unexpressible(
                "a localization needs a sheaf of abelian groups", "localized"
            )
        return tensored(lhs, level, ctx)
    if not comm:
        i = s.get("i")
        unstable = (
            kind == "classical_unstable"
            or kind in GROUP_PI
            or kind == "classical_exceptional"
        )
        if not unstable or i is None or isinstance(i, int):
            raise Unexpressible(
                "a localization needs a commutative group", "localized"
            )
        ctx.inst(f"[Nontrivial (Fin {nexpr(i, ctx)})]")
    return f"TensorProduct ℤ ({lhs}) {_local_ring(ctx)}"


BOUND_LATEX = (
    (r"\\mathbb\{Z\}_\{?(\d+)\}?", r"Z_\1"),
    (r"\\mathbb\{Z\}", "Z"),
    (r"\\mathbb\{Q\}", "Q"),
    (r"\\oplus", " + "),
    (r"\\otimes", " (x) "),
    (r"\^\{(\d+)\}", r"^\1"),
)


def bound_plain(latex: str, voc: T.Vocabulary) -> str:
    """A bound's LaTeX in the plain notation of values (`Z/8 + (Z/3)^2`, `K^M_@{n+2}/24`): the LaTeX pattern of every
    symbol of the vocabulary is read back, the longest first, with its indices (numbers or templates)."""
    for sym in sorted(voc.symbols.values(), key=lambda s: -len(s.latex)):
        if "\\" not in sym.latex:
            continue  # nothing that only LaTeX would write
        parts = re.split(r"#(\d+)", sym.latex)
        rx = "".join(
            f"(?P<s{x}>{T.INDEX})" if i % 2 else re.escape(x)
            for i, x in enumerate(parts)
        )
        # the plain pattern as a template of `re`: `#0` is the group `s0`
        plain = re.sub(r"#(\d+)", r"\\g<s\1>", sym.plain)
        latex = re.sub(rx, plain, latex)
    for rx, sub in BOUND_LATEX:
        latex = re.sub(rx, sub, latex)
    return latex


# the 2-part of q^i - 1, q the order of the residue field of a p-adic field (`residueOrder`, PadicFields.lean)
RESIDUE_BOUND = re.compile(
    r"\\mathbb\{Z\}/2\^\{\\nu_2\(q\^\{@\{([^{}]+)\}\}-1\)\}"
)
P_ADIC_BASES = frozenset({"p_adic_field"})


def _residue_bound(latex: str, ctx: Ctx) -> str | None:
    """The group `ℤ/2^{ν₂(q^i - 1)}` of a bound over a p-adic field, a natural power of q."""
    m = RESIDUE_BOUND.fullmatch(latex)
    if not m:
        return None
    if ctx.base not in P_ADIC_BASES:
        raise Unexpressible("q names no field over this base", "bound")
    i = nexpr(Z(lean_expr(m[1], ctx.env)), ctx)
    return f"ZMod (twoPart ((residueOrder p {ctx.fld} : ℤ) ^ {i} - 1))"


def _bound(latex: str, ctx: Ctx, read: Callable[[T.Term, Ctx], str]) -> str:
    """The group or sheaf (`read`) a bound names (LaTeX as in the data:
    `\\mathbb{Z}/8\\oplus(\\mathbb{Z}/3)^{2}`)."""
    residue = _residue_bound(latex, ctx)
    if residue:
        return residue
    plain = bound_plain(latex, ctx.voc)
    try:
        t = T.parse(plain, ctx.voc)
    except T.TermError as ex:
        raise Unexpressible(
            f"the bound `{latex}` is not a term", "bound"
        ) from ex
    return _without_extension(t, ctx, read)


def _without_extension(
    t: T.Term, ctx: Ctx, read: Callable[[T.Term, Ctx], str]
) -> str:
    n = len(ctx.exts)
    g = read(t, ctx)
    if len(ctx.exts) != n:
        raise Unexpressible("an extension in a bound", "bound")
    return g


def known_end(t: T.Term | None) -> tuple[str, T.Term] | None:
    """The bound that an extension with one unknown end states: `A . ?` contains A, `? . B` surjects onto B."""
    if not isinstance(t, T.Ext):
        return None
    sub, quot = (isinstance(x, T.Unknown) for x in (t.sub, t.quot))
    if sub == quot:
        return None
    return ("surjects_onto", t.quot) if sub else ("contains", t.sub)


def _bind(
    exts: list[tuple[str, str, str]], main: str, level: str, ctx: Ctx
) -> str:
    """`main`, a statement that names the variables `exts`, with each of them bound: an extension of its two ends.
    At sheaf level the sheaves 𝐊^low that `main` names are bound too."""
    klows, ctx.klows = (ctx.klows, []) if level == "sheaf" else ([], ctx.klows)
    if not exts and not klows:
        return main
    if level == "sheaf":
        binder = f" : AbSheaf {need_field(ctx, 'a sheaf')}"
        cond = "AbSheaf.IsExtension ({a}) {x} ({b})"
    else:
        binder = " : Type) (_ : AddCommGroup {x}"
        cond = "IsExtension ({a}) {x} ({b})"
    bound = [(x, cond.format(a=a, x=x, b=b)) for x, a, b in exts]
    bound += [
        (d, f"IsKLow {need_field(ctx, 'a sheaf')} {i} {d}") for d, i in klows
    ]
    xs = " ".join(f"({x}{binder.format(x=x)})" for x, _ in bound)
    conds = " ∧ ".join(c for _, c in bound)
    return f"∃ {xs}, {conds} ∧ {main}"


# a homotopy group of a sphere, or a stable stem, that is infinite is ℤ up to a finite group: i = n, i = 2n - 1
# for even n, and the stem 0
FINITE_STEM = re.compile(r"StableStem ([1-9]\d*)")
FINITE_PI = re.compile(r"Additive \(SpherePi (\d+) (\d+)\)")
# Sp(n) is rationally the product of the spheres S^3, S^7, ..., S^(4n - 1)
FINITE_SP = re.compile(r"Additive \(CompactSpPi (\d+) (\d+)\)")


def _is_finite_cell(cell: str) -> bool:
    """Whether the classical cell (Lean, with numbers as indices) is a finite group, by Serre's theorem."""
    if FINITE_STEM.fullmatch(cell):
        return True
    if m := FINITE_SP.fullmatch(cell):
        n, i = int(m[1]), int(m[2])
        return i % 4 != 3 or i > 4 * n - 1
    m = FINITE_PI.fullmatch(cell)
    if not m:
        return False
    n, i = int(m[1]), int(m[2])
    return i > n >= 1 and not (n % 2 == 0 and i == 2 * n - 1)


def _order_statement(
    lhs: str, order: tuple[int, int, int | None], level: str, ctx: Ctx
) -> str:
    """The order of the p-primary part of a finite cell (SPEC §3.5), for an item completed at p: `G ⊗ ℤ_p` has
    2^e elements, e in the range. `Nat.card` of an infinite type is 0, so this says that `G ⊗ ℤ_p` is finite."""
    p, low, high = order
    tensor = re.fullmatch(r"TensorProduct ℤ \((.+)\) ℤ_\[(\d+)\]", lhs)
    if level == "sheaf" or ctx.sphere or not tensor or int(tensor[2]) != p:
        raise Unexpressible(
            "the order of the torsion is stated only for an item completed at the same prime",
            "bound",
        )
    if not _is_finite_cell(tensor[1]):
        raise Unexpressible(
            "the order of the torsion of a group that is not known to be finite",
            "bound",
        )
    card = f"Nat.card ({lhs})"
    if low == high:
        return f"{card} = {p} ^ {low}"
    upper = "" if high is None else f"e ≤ {high} ∧ "
    return f"∃ e : ℕ, {low} ≤ e ∧ {upper}{card} = {p} ^ e"


def _bound_statement(
    kind: str, lhs: str, bound: str, level: str, ctx: Ctx
) -> str:
    """One bound of a cell: `contains`, `surjects_onto` or `nonzero`. A sheaf of groups (not abelian) has the
    second only."""
    if level == "sheaf" and mot_sub(lhs) == "Grp":
        if kind != "surjects_onto":
            raise Unexpressible(
                f"the bound `{kind}` on a sheaf of groups", "bound"
            )
        return f"GrpSheaf.SurjectsOnto ({lhs}) ({bound})"
    if level == "sheaf":
        if kind == "nonzero":
            zero = f"ZeroSheaf {need_field(ctx, 'a sheaf')}"
            return f"¬ AbSheaf.Iso ({lhs}) ({zero})"
        name = "Contains" if kind == "contains" else "SurjectsOnto"
        return f"AbSheaf.{name} ({lhs}) ({bound})"
    if kind == "nonzero":
        return f"Nontrivial ({lhs})"
    if kind == "contains":
        return f"∃ f : {bound} →+ {lhs}, Function.Injective f"
    return f"∃ f : {lhs} →+ {bound}, Function.Surjective f"


# a bound `A ⊗ ℚ` (and a second name of the same sheaf after `=`): it bounds the rationalized cell
RATIONAL_BOUND = re.compile(r"(.+?)\\otimes\\mathbb\{Q\}(?:=.*)?")


def _rational_bound(
    kind: str, lhs: str, latex: str, level: str, ctx: Ctx
) -> str:
    """A bound `A ⊗ ℚ` of an integral cell `G` bounds `G ⊗ ℚ`: an injection `A ⊗ ℚ → G ⊗ ℚ` or a surjection
    `G ⊗ ℚ → A ⊗ ℚ`. (A surjection of `G` itself onto `A ⊗ ℚ` would say more than the source does.)"""
    if ctx.loc is not None or mot_sub(lhs):
        raise Unexpressible(
            "a rational bound of a localized cell or of a sheaf of sets or groups",
            "localized",
        )
    read = sheaf if level == "sheaf" else group
    bound = _bound(latex, ctx, read)
    ctx.loc = ("rationalization", 0)
    try:
        return _bound_statement(
            kind,
            tensored(lhs, level, ctx),
            tensored(bound, level, ctx),
            level,
            ctx,
        )
    finally:
        ctx.loc = None


@deal.post(lambda r: r and _balanced(r) and "?" not in r)
def bounds_statement(lhs: str, value: Value, level: str, ctx: Ctx) -> str:
    """An open value's bounds: `contains A` as an injection A → G, `surjects_onto A` as a surjection
    G → A, `nonzero` as `Nontrivial G` (SPEC §3.4), `order` as the number of elements (§2.3.2). An extension
    with one unknown end states the other (`known_end`); an extension inside that end is a group or sheaf that the
    statement binds, one inside another bound is refused. Without a bound the value is open and has no statement."""
    read = sheaf if level == "sheaf" else group
    parts = []
    end = known_end(value.term)
    if end:
        n = len(ctx.exts)
        bound = read(end[1], ctx)
        main = _bound_statement(end[0], lhs, bound, level, ctx)
        parts.append(_bind(ctx.exts[n:], main, level, ctx))
        del ctx.exts[n:]
    for k, latex in value.bounds:
        rational = RATIONAL_BOUND.fullmatch(latex)
        if k != "nonzero" and rational:
            parts.append(_rational_bound(k, lhs, rational[1], level, ctx))
            continue
        bound = "" if k == "nonzero" else _bound(latex, ctx, read)
        parts.append(_bound_statement(k, lhs, bound, level, ctx))
    if value.order:
        parts.append(_order_statement(lhs, value.order, level, ctx))
    if not parts:
        raise Unexpressible("the value is open", "open")
    parts = list(dict.fromkeys(parts))
    return " ∧ ".join(f"({x})" for x in parts) if len(parts) > 1 else parts[0]


def _unexpressible(t: T.Term) -> Unexpressible:
    """Why a term that is no group of a statement is none."""
    if isinstance(t, T.Unknown):
        return Unexpressible("the value is open", "open")
    if isinstance(t, T.PAdic):
        return Unexpressible(
            f"Z_{t.p} is a completed value, not an integral one", "completed"
        )
    return Unexpressible(f"not a term: {t!r}", "other")


def _extension(t: T.Ext, ctx: Ctx, read: Callable[[T.Term, Ctx], str]) -> str:
    """The variable that stands for an extension inside a value; `iso` binds it."""
    # The ends first: one that is an extension itself takes its name before this one does.
    sub, quot = read(t.sub, ctx), read(t.quot, ctx)
    x = f"X{len(ctx.exts) + 1}"
    ctx.exts.append((x, sub, quot))
    return x


@deal.post(_balanced)
def group(t: T.Term, ctx: Ctx) -> str:
    """The Lean type of the group the term denotes (sections level)."""
    match t:
        case T.Zero() | T.Pow(k=0):
            return "Unit"
        case T.Int():
            return _local_ring(ctx) if ctx.loc else "ℤ"
        case T.Rat():
            if ctx.loc and ctx.loc[0] == "rationalization":
                return "ℚ"
            raise Unexpressible("Q outside a rationalized item", "localized")
        case T.PAdic(p) if ctx.loc == ("completion", p) or ctx.complete == p:
            return f"ℤ_[{p}]"
        case T.Sym() if ctx.sphere and ctx.loc and t.id in ADICALLY_COMPLETED:
            return f"AdicCompletion (Ideal.span {{({ctx.loc[1]} : ℤ)}}) ({_symbol(t, ctx)})"
        case T.Sym() | T.Compl() if ctx.loc:
            raise Unexpressible(
                "a symbol or completion inside a localized value", "localized"
            )
        case T.Sym():
            return _symbol(t, ctx)
        case T.Sum(parts):
            return " × ".join(_paren(group(p, ctx)) for p in parts)
        case T.Pow(base, k):
            return " × ".join([_paren(group(base, ctx))] * k)
        case T.Quot(base, n):
            if ctx.loc:
                _local_order(n, ctx)
            if isinstance(base, T.Int):
                return f"ZMod {nexpr(ix_of(n, ctx), ctx)}"
            return f"ModN ({_killed(base, ctx)}) {nexpr(ix_of(n, ctx), ctx)}"
        case T.Ext():
            return _extension(t, ctx, group)
        case T.Compl(base):
            return _completion(base, ctx)
    raise _unexpressible(t)


def _killed(base: T.Term, ctx: Ctx) -> str:
    """The group `A` of a quotient `A/n`. In a value completed at p, n is a power of p (`_local_order`), so `A/n`
    is the same group before and after the completion, and a symbol `A` is read as it stands: `K^M_2/8` in a
    2-complete value is `K^M_2(k)/8`. A symbol that stands alone in a localized value stays unread, because
    there the data do not say whether the group or its localization is meant."""
    if isinstance(base, T.Sym) and ctx.loc and ctx.loc[0] == "completion":
        loc, ctx.loc = ctx.loc, None
        try:
            return group(base, ctx)
        finally:
            ctx.loc = loc
    return group(base, ctx)


def _completion(base: T.Term, ctx: Ctx) -> str:
    if ctx.ell is None:
        raise Unexpressible(
            "an ℓ-adic completion needs the base l_adic", "completed"
        )
    ring = f"ℤ_[{ctx.ell}]"
    if isinstance(base, T.Int):
        return ring
    return f"TensorProduct ℤ ({group(base, ctx)}) {ring}"


def _two_invertible(t: T.Sym, ctx: Ctx) -> None:
    """The symbols built on `KQ` have a rendering only over a base in which 2 is invertible."""
    if t.id in KQ_SYMBOLS and not ctx.half:
        raise Unexpressible(
            f"symbol {t.id} has no Lean rendering over a base in which 2 is not invertible",
            "symbol",
        )


def _symbol(t: T.Sym, ctx: Ctx) -> str:
    """The group a symbol denotes: the sections of a sheaf, a cell, or its own rendering."""
    if t.id in SHEAF_LEAN:
        sh = _sheaf_on_all_morphisms(t.id, ctx.fld)
        if ctx.fld not in NOT_A_FIELD:
            sh = SHEAF_SECTIONS_LEAN.get(t.id, sh)
        return f"({_fill(sh, t.idx, ctx)}).sections"
    if t.id in RING_GROUP_LEAN:
        return _fill(RING_GROUP_LEAN[t.id], t.idx, ctx)
    _two_invertible(t, ctx)
    sym = ctx.symbols.get(t.id) or {}
    if sym.get("role") == "cell":
        return _cell_symbol(sym, t, ctx, "sections")
    if not sym.get("lean"):
        raise Unexpressible(f"symbol {t.id} has no Lean rendering", "symbol")
    out = _fill(str(sym["lean"]), t.idx, ctx)
    return f"({out}).sections" if sym.get("role") == "sheaf" else out


def sheaf(t: T.Term, ctx: Ctx) -> str:
    """The Lean sheaf the term denotes (sheaf level)."""
    k = need_field(ctx, "a sheaf")
    match t:
        case T.Zero() | T.Pow(k=0):
            return f"ZeroSheaf {k}"
        case T.Int():
            return f"ZSheaf {k}"
        case T.Sym():
            return _symbol_sheaf(t, ctx)
        case T.Sum() | T.Pow():
            parts = t.parts if isinstance(t, T.Sum) else (t.base,) * t.k
            out = sheaf(parts[-1], ctx)
            for p in reversed(parts[:-1]):
                out = f"AbSheaf.sum ({sheaf(p, ctx)}) ({out})"
            return out
        case T.Quot(base, i):
            n = nexpr(ix_of(i, ctx), ctx)
            if isinstance(base, T.Int):
                return f"AbSheaf.const {k} (ZMod {n})"
            return f"AbSheaf.modN ({sheaf(base, ctx)}) {n}"
        case T.Ext():
            return _extension(t, ctx, sheaf)
        case T.Compl():
            raise Unexpressible("no ℓ-adic completion of a sheaf", "completed")
    raise _unexpressible(t)


def _symbol_sheaf(t: T.Sym, ctx: Ctx) -> str:
    if t.id == "W" and ctx.base == "char2_field":
        return _fill(W_CHAR_TWO, t.idx, ctx)
    if t.id in SHEAF_LEAN:
        if t.id in SHEAF_SECTIONS_LEAN and ctx.base == "char2_field":
            raise Unexpressible(
                f"the sheaf {t.id} on all morphisms is defined in Lean over perfect fields and where 2 is invertible",
                "symbol",
            )
        return _fill(_sheaf_on_all_morphisms(t.id, ctx.fld), t.idx, ctx)
    if t.id in GROUP_SYMBOL_SHEAF_LEAN:
        return _fill(GROUP_SYMBOL_SHEAF_LEAN[t.id], t.idx, ctx)
    if t.id == "Klow":
        # not a sheaf with a definition: a variable with the property the atlas's sheaf has (`IsKLow`)
        d = f"D{len(ctx.klows) + 1}"
        ctx.klows.append((d, _fill("#0", t.idx, ctx)))
        return d
    _two_invertible(t, ctx)
    sym = ctx.symbols.get(t.id) or {}
    if sym.get("role") == "cell":
        return _cell_symbol(sym, t, ctx, "sheaf")
    lean = sym.get("lean") or SYMBOL_SHEAF_LEAN.get(t.id)
    if sym.get("role") != "sheaf" or not lean:
        raise Unexpressible(
            f"symbol {t.id} is not a sheaf with a Lean rendering", "symbol"
        )
    return _fill(str(lean), t.idx, ctx)


def _paren(s: str) -> str:
    return f"({s})" if " × " in s else s


@deal.post(lambda r: r and _balanced(r))
def iso(lhs: str, value: Value, level: str, comm: bool, ctx: Ctx) -> str:
    """`lhs` is the value: an isomorphism, or an extension statement."""
    t = value.term
    if t is None:
        raise Unexpressible("the value is free text (W067)", "free_text")
    if ctx.tensor and ctx.loc:
        return _iso_tensor(lhs, t, level, ctx)
    if ctx.eta and not isinstance(t, T.Zero):
        # π_{0,0} of the completion at ℓ and η is not ℤ_ℓ: the values are not read in it yet
        raise Unexpressible(
            "a value completed at a prime and η has no reading yet", "localized"
        )
    c2 = C2_GROUP.fullmatch(lhs)
    if c2 and isinstance(t, T.Zero) and not ctx.exts:
        # an unstable C₂ cell is 0: one point, for a = b too, so without the group structure
        if ctx.c2_inst in ctx.insts:
            ctx.insts.remove(ctx.c2_inst)
        return f"Subsingleton ({c2[1]})"
    sub = mot_sub(lhs)
    if sub:
        return _iso_below_abelian(sub, lhs, t, value, level, ctx)
    if isinstance(t, T.Unknown) or known_end(t):
        return bounds_statement(lhs, value, level, ctx)
    if isinstance(t, T.Sym) and t.id == UNIT_COKERNEL and level == "sheaf":
        return f"IsUnitCokernelFour {need_field(ctx, 'a sheaf')} ({lhs})"
    if level == "sheaf":
        if isinstance(t, T.Ext):
            a, b = sheaf(t.sub, ctx), sheaf(t.quot, ctx)
            main = f"AbSheaf.IsExtension ({a}) ({lhs}) ({b})"
        else:
            main = f"AbSheaf.Iso ({lhs}) ({sheaf(t, ctx)})"
    else:
        if isinstance(t, T.Ext):
            a, b = group(t.sub, ctx), group(t.quot, ctx)
            ext = "IsExtension" if comm else "IsExtension'"
            main = f"{ext} ({a}) ({lhs}) ({b})"
        else:
            main = f"Nonempty ({lhs} ≃+ {group(t, ctx)})"
    return _bind(ctx.exts, main, level, ctx)


def _finite_p_group(t: T.Term, p: int) -> bool:
    """Whether the term is a finite sum of cyclic groups ℤ/p^k with concrete k, or 0."""
    match t:
        case T.Zero():
            return True
        case T.Quot(base, n):
            q = n if isinstance(n, int) else 0
            while q > 1 and q % p == 0:
                q //= p
            return isinstance(base, T.Int) and q == 1
        case T.Sum(parts):
            return all(_finite_p_group(x, p) for x in parts)
        case T.Pow(base, _):
            return _finite_p_group(base, p)
        case _:
            return False


def _iso_tensor(lhs: str, t: T.Term, level: str, ctx: Ctx) -> str:
    """`iso` for a cell tensored with the ring `A` of its item's localization (`Ctx.tensor`; `lhs` is `G ⊗ A`
    already): every group or sheaf of the value is read integrally and tensored with `A`, and 0 stays 0.
    `ℤ[1/e]` and `ℚ` are flat, so an extension stays one. A rationalized sheaf of groups (`lhs` untensored) has
    only the value 0, read as locally torsion (decision 36)."""
    if _locally_torsion_reading(lhs, level, ctx):
        if not isinstance(t, T.Zero):
            raise Unexpressible(
                "rationally, a sheaf of groups is read only as 0 (locally torsion, decision 36)",
                "localized",
            )
        return f"GrpSheaf.IsLocallyTorsion ({lhs})"
    if isinstance(t, T.Unknown) or known_end(t):
        raise Unexpressible(
            "the bounds of a localized value have no rendering yet", "localized"
        )
    read = sheaf if level == "sheaf" else group
    loc = ctx.loc
    if (
        loc is not None
        and loc[0] == "completion"
        and not _finite_p_group(t, loc[1])
    ):
        raise Unexpressible(
            f"completed at {loc[1]}: G ⊗ ℤ_{loc[1]} is stated only for a value that is a finite {loc[1]}-group",
            "localized",
        )

    def rational(x: T.Term) -> str | None:
        """A part that is rational by its name; ℚ ⊗ ℚ = ℚ stands as it is."""
        if level != "sections" or not loc or loc[0] != "rationalization":
            return None
        if isinstance(x, T.Rat):
            return "ℚ"
        if isinstance(x, T.Sym) and x.id in RATIONAL_SYMBOL_LEAN:
            if ctx.fld in NOT_A_FIELD:
                raise Unexpressible(
                    f"symbol {x.id} has a Lean rendering only over a field",
                    "symbol",
                )
            return tensored(
                _fill(RATIONAL_SYMBOL_LEAN[x.id], x.idx, ctx), level, ctx
            )
        return None

    def side(x: T.Term) -> str:
        r = rational(x)
        if r is not None:
            return r
        n = len(ctx.exts)
        ctx.loc = None
        try:
            g = read(x, ctx)
        finally:
            ctx.loc = loc
        if len(ctx.exts) != n:
            del ctx.exts[n:]
            return _localized_with_extension(x, side, level, ctx)
        if isinstance(x, T.Zero) or (isinstance(x, T.Pow) and x.k == 0):
            return g
        return tensored(g, level, ctx)

    if isinstance(t, T.Ext):
        ext = "AbSheaf.IsExtension" if level == "sheaf" else "IsExtension"
        main = f"{ext} ({side(t.sub)}) ({lhs}) ({side(t.quot)})"
    elif level == "sheaf":
        main = f"AbSheaf.Iso ({lhs}) ({side(t)})"
    else:
        main = f"Nonempty ({lhs} ≃+ {side(t)})"
    # only sheaves come here (`_localized_with_extension`)
    return _bind(ctx.exts, main, "sheaf", ctx)


def _localized_with_extension(
    x: T.Term, side: Callable[[T.Term], str], level: str, ctx: Ctx
) -> str:
    """A part of a localized value of sheaves that has an extension in it: the extension is a sheaf `X`, bound by
    the statement, between the localized ends (not the localization of an integral extension, which would say
    more); a sum is the sum of its localized parts."""
    if level == "sheaf" and isinstance(x, T.Ext):
        a, b = side(x.sub), side(x.quot)
        name = f"X{len(ctx.exts) + 1}"
        ctx.exts.append((name, a, b))
        return name
    if level == "sheaf" and isinstance(x, T.Sum):
        *init, last = (side(p) for p in x.parts)
        for p in reversed(init):
            last = f"AbSheaf.sum ({p}) ({last})"
        return last
    raise Unexpressible("an extension inside a localized value", "localized")


def _free_a1(sub: str, lhs: str, t: T.Sym, level: str, ctx: Ctx) -> str:
    """`iso` for a cell of groups whose value is `F^A1(1)`: there is a free strongly 𝔸¹-invariant sheaf of groups
    on 𝔾ₘ whose sheaf of groups is the cell. Other indices, which no value has,
    would use `FA1GmSmash` (`_free_a1_du`)."""
    if sub != "Grp" or level != "sheaf":
        raise Unexpressible(
            f"symbol {t.id} is a sheaf of groups, and the cell is not stated as one",
            "symbol",
        )
    if t.idx != (1,):
        raise Unexpressible(
            f"symbol {t.id} has a Lean rendering for the index 1 only", "symbol"
        )
    if ctx.loc is not None:
        raise Unexpressible(
            f"symbol {t.id} inside a localization: sheaves of groups have no localization in Lean",
            "localized",
        )
    k = need_field(ctx, "a sheaf")
    return f"∃ F : FA1Gm {k}, GrpSheaf.Iso ({lhs}) F.obj"


def _free_a1_du(sub: str, lhs: str, t: T.Sym, level: str, ctx: Ctx) -> str:
    """`iso` for a cell of groups whose value is `P_n`: the cell is a free strongly 𝔸¹-invariant sheaf of groups on
    𝔾ₘ^{∧ n}, its abelianization is 𝐊^MW_n, and its nilpotence class is 2 for even n and 3 for odd n."""
    if sub != "Grp" or level != "sheaf" or ctx.loc is not None:
        raise Unexpressible(
            f"symbol {t.id} is a sheaf of groups, and the cell is not stated as one",
            "symbol",
        )
    n, pi = ix_of(t.idx[0], ctx), f"({lhs})"
    kmw = _fill(SHEAF_LEAN["KMW"], t.idx, ctx)
    return (
        f"(∃ F : FA1GmSmash {need_field(ctx, 'a sheaf')} {nexpr(n, ctx)}, GrpSheaf.Iso {pi} F.obj) ∧ "
        f"GrpSheaf.HasAbelianization {pi} ({kmw}) ∧ "
        f"GrpSheaf.HasClass {pi} (if {zexpr(n)} % 2 = 0 then 2 else 3)"
    )


def _iso_below_abelian(
    sub: str, lhs: str, t: T.Term, value: Value, level: str, ctx: Ctx
) -> str:
    """`iso` for a motivic cell that is a sheaf of sets or of groups (`mot_sub`): the abelian value is compared as
    a set or a group, and nothing in it may be an extension."""
    what = "sets" if sub == "Set" else "groups"
    if isinstance(t, T.Sym) and t.id == FREE_A1:
        return _free_a1(sub, lhs, t, level, ctx)
    if isinstance(t, T.Sym) and t.id == FREE_A1_DU:
        return _free_a1_du(sub, lhs, t, level, ctx)
    if isinstance(t, T.Unknown):
        if level == "sheaf" and (sub == "Set" or not value.bounds):
            raise _unexpressible(t)
        if sub == "Set" and any(k != "nonzero" for k, _ in value.bounds):
            raise Unexpressible(
                f"a bound by a group on a sheaf of {what}", "index"
            )
        return bounds_statement(lhs, value, level, ctx)
    if isinstance(t, T.Ext):
        raise Unexpressible(f"an extension of a sheaf of {what}", "index")
    if level == "sheaf":
        main = f"{sub}Sheaf.Iso ({lhs}) (AbSheaf.to{sub} ({sheaf(t, ctx)}))"
    else:
        equiv = "≃" if sub == "Set" else "≃+"
        main = f"Nonempty ({lhs} {equiv} {group(t, ctx)})"
    if ctx.exts:
        raise Unexpressible(
            f"an extension inside the value of a sheaf of {what}", "index"
        )
    return main
