"""Lean 4 statements for every item and atlas (SPEC §5, §15.5), rendered from the typed domain.

Every entry, table cell, family, rule and map rule whose value is a term (and not open) becomes
one theorem in a marker block. The generator owns each block's docstring and statement; everything
after the `-- ATLAS-PROOF` line belongs to humans and is never rewritten.

Groups: `Z` is `ℤ`, `Z/n` is `ZMod n`, `+` is `×`, `0` is `Unit`, `A/n` is `ModN A n`, and an
extension `A . B` is `IsExtension A G B`, as an existential where it is not the whole value. The
ℓ-adic completion `(A)^_l` is `TensorProduct ℤ A ℤ_[ℓ]` and `Z_l` is `ℤ_[ℓ]`; ℓ is bound only by
the base `l_adic` (and by a map into it), so a completion over any other base has no statement. An
item of a classical atlas completed at p (rationalized) states its cell as `TensorProduct ℤ G ℤ_[p]`
(`TensorProduct ℤ G ℚ`), its value read in the same localization (SPEC §5.7); any other localized
item (motivic, C₂, η-periodic, étale; the characteristic inverted; a rule) has no statement, nor has
a map rule that holds only after a completion or rationalization (SPEC §13.19). An open value with
bounds states them (`contains A`: an injection A → G; `surjects_onto A`: a surjection G → A;
`nonzero`: `Nontrivial G`). At
sheaf level the same with `ZSheaf`, `AbSheaf.const`, `AbSheaf.sum`, ..., real definitions on the
Nisnevich site of smooth schemes since 2026-12-10 (`SmoothNisnevich.lean`). Cells: the motivic atlases use `UnstablePi` (`UnstablePiGrp` for a - b = 1, definitions since 2026-12-10 in `MotivicHomotopy.lean`; `UnstablePiSet` for
a = b, a definition since 2026-12-11 in `MotivicHomotopySet.lean`, compared with `AbSheaf.toGrp` and `AbSheaf.toSet` of the value) and `StablePi` (a definition since
2026-12-10 in `MotivicStable.lean`: the colimit along the P¹-suspension), the
classical unstable atlas mathlib's `π_ i (Sⁿ)` (`SpherePi`), the classical stable atlas TauCeti's
stable stems (`StableStem`), the unstable C₂ atlas `C2Pi` (`Equivariant.lean`: `Additive (C2Pi p q a b)`
with `[NeZero (a - b)]`, and `Subsingleton (C2Pi p q a b)` for the value 0, which holds for a = b too), the
stable C₂ atlas `C2StablePi` (`EquivariantStable.lean`, the colimit under the ρ-suspension), the others
their placeholders. The map `stab_classical` is the real stabilization `stabClassical`,
`fixed_points_c2_unstable` the real fixed-point map `c2FixedPoints`, `stab_c2` the real stabilization `c2Stab`
(`EquivariantStable.lean`), `fixed_points_c2_stable` the real fixed-point map `c2StableFixedPoints`
(`EquivariantFixedPoints.lean`), `stab_motivic` the real stabilization `motivicStab` (`MotivicStabilization.lean`, out of
the abelian level), `completion` the map `etaleCompletion` into the homotopy groups `EtalePi` of the Bousfield–Kan
completion (`BousfieldKan.lean`), `complex_unstable` and `real_unstable` the real realizations `motivicComplex`,
`motivicReal` and `motivicRealGrp` (`RealizationMaps.lean`); a map out of an unstable C₂ cell is a function, stated only as bijective, injective or
surjective; `complex_stable` and `c2_stable_realization` the real stable realizations `motivicComplexStable` and
`motivicC2Stable` (`StableRealization.lean`, `StableC2Realization.lean`). No map is a placeholder: a rule of a map
without a definition gets no statement.

Families and rules are quantified over integers; a slot over `ℕ` takes `Int.toNat e` with the
hypothesis `0 ≤ e`, and the `where` condition becomes a hypothesis over `ℤ`. Of the functions of the
expression language, `is_prime(n)` is `Nat.Prime (Int.toNat n)` and `adams_m(k)` is `adamsM k` (`Core.lean`,
a natural number, so a slot over `ℕ` takes it without hypothesis); the others have no rendering.
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import re
from collections.abc import Callable, Mapping
from dataclasses import dataclass, field
from functools import partial
from typing import Any

import deal

from . import terms as T
from .domain import (
    Domain,
    Entry,
    Family,
    MapRule,
    Rule,
    Table,
    TableCell,
    Template,
    Value,
)
from .kinds import KINDS, MAPS, transform
from .model import Atlas, levels_of

BEGIN = "-- ATLAS-STUB-BEGIN: "
PROOF = "-- ATLAS-PROOF (human-owned below this line)"
END = "-- ATLAS-STUB-END: "
SITE = "https://spheres.konradvoelkel.com"

# base id -> (field term or None, binders)
BASE_FIELD: dict[str, tuple[str | None, str]] = {
    "perfect_field": ("k", "(k : Type*) [Field k] [PerfectField k]"),
    "char0_field": ("k", "(k : Type*) [Field k] [CharZero k]"),
    "number_field": ("k", "(k : Type*) [Field k] [NumberField k]"),
    "F_q": ("k", "(k : Type*) [Field k] [Fintype k]"),
    "char2_field": ("k", "(k : Type*) [Field k] [CharP k 2]"),
    "alg_closed": ("k", "(k : Type*) [Field k] [IsAlgClosed k]"),
    "C": ("ℂ", ""),
    "R": ("ℝ", ""),
    "integral": (None, ""),
    "C2": (None, ""),
    "l_adic": (None, "(ℓ : ℕ) [Fact ℓ.Prime]"),
    # localized (completed at 2): the statement tensors the cell with ℤ_[2] (`localize`)
    "two_primary": (None, ""),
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
FACT_PRIMES = frozenset({2, 3, 5, 7, 11, 13, 17, 19})
REQUIRE = {
    "perfect": "[PerfectField k]",
    "infinite": "[Infinite k]",
    "char_ne_2": "(hchar : ringChar k ≠ 2)",
    "char_ne_3": "(hchar3 : ringChar k ≠ 3)",
    "char_0": "[CharZero k]",
    "nonreal": "(hnonreal : ¬ IsFormallyReal k)",
    "finite_cd_level_4": "(hcd : FiniteCdLevelFour k)",
    "char_pos": "(hcharp : ringChar k ≠ 0)",
    "contains_quad_closed": "(hqc : ContainsQuadClosedSubfield k)",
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


def _sheaf_on_all_morphisms(name: str, fld: str | None) -> str:
    """The Lean sheaf on all morphisms of smooth schemes over the base `fld`."""
    if fld is not None and fld in NOT_A_FIELD:
        return SHEAF_OVER_RING_LEAN.get(name, SHEAF_LEAN[name])
    return SHEAF_LEAN[name]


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
}
# kind -> Lean hypotheses (over ℤ index variables) for a cell of the kind
VALID: dict[str, Callable[[Mapping[str, str]], list[str]]] = {
    "motivic_unstable": lambda v: [
        f"{v['q']} ≤ {v['p']}",
        f"0 ≤ {v['q']}",
        f"1 ≤ {v['p']}",
        f"{v['b']} ≤ {v['a']}",
        f"0 ≤ {v['b']}",
    ],
    "c2_unstable": lambda v: [
        f"{v['q']} ≤ {v['p']}",
        f"0 ≤ {v['q']}",
        f"1 ≤ {v['p']}",
        f"{v['b']} ≤ {v['a']}",
        f"0 ≤ {v['b']}",
    ],
    "classical_unstable": lambda v: [f"1 ≤ {v['n']}", f"0 ≤ {v['i']}"],
    "etale": lambda v: [f"1 ≤ {v['n']}", f"0 ≤ {v['i']}"],
    "motivic_stable": lambda v: [],
    "c2_stable": lambda v: [],
    "classical_stable": lambda v: [],
    "eta_periodic": lambda v: [],
}
# kind -> coordinate name -> Lean ℤ expression over the index variables (SPEC §1.3)
COORDS: dict[str, Callable[[Mapping[str, str]], dict[str, str]]] = {
    "motivic_unstable": lambda v: {
        "s": f"({v['p']} - {v['q']})",
        "w": v["q"],
        "k": f"({v['a']} - {v['p']})",
        "t": f"({v['b']} - {v['q']})",
        "m": f"(({v['a']} - {v['p']}) - ({v['b']} - {v['q']}))",
    },
    "c2_unstable": lambda v: {
        "s": f"({v['p']} - {v['q']})",
        "w": v["q"],
        "k": f"({v['a']} - {v['p']})",
        "t": f"({v['b']} - {v['q']})",
        "m": f"(({v['a']} - {v['p']}) - ({v['b']} - {v['q']}))",
    },
    "motivic_stable": lambda v: {"m": f"({v['s']} - {v['w']})"},
    "c2_stable": lambda v: {"m": f"({v['s']} - {v['w']})"},
    "classical_unstable": lambda v: {"k": f"({v['i']} - {v['n']})"},
    "etale": lambda v: {"k": f"({v['i']} - {v['n']})"},
    "classical_stable": lambda v: {},
    "eta_periodic": lambda v: {},
}


class Unexpressible(Exception):
    """The item has no Lean statement (open value, free text, a base the placeholders do not know...).

    `category` is one of the keys of SKIP_CATEGORIES; the message says what exactly."""

    def __init__(self, msg: str, category: str = "other") -> None:
        super().__init__(msg)
        self.category = category


# why an item has no statement, by category (the site's /lean/ page groups the skipped items so)
SKIP_CATEGORIES: dict[str, str] = {
    "open": "the value is open",
    "free_text": "the value is free text, not a term (W067)",
    "localized": "the value or the map rule is localized: completed at a prime, rationalized or with the characteristic inverted (SPEC §13.11, §13.19)",
    "completed": "a completed value outside an ℓ-adic statement",
    "symbol": "a symbol of the value has no Lean rendering",
    "base": "the placeholders know no ring for the base",
    "qualifier": "the map rule's qualifier has no Lean rendering",
    "index": "an index outside the range where the group is defined",
    "level": "the atlas has no sheaves",
    "map": "the map's index transform has no Lean rendering",
    "name": "a name clashes with the base field",
    "expression": "a condition has no Lean rendering",
    "exponent": "an exponent bound has no Lean rendering yet",
    "direct_sum": "a direct-sum rule has no Lean rendering yet (the classical π_i are multiplicative placeholders)",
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
    env: Mapping[str, str] = field(default_factory=dict)  # param -> Lean ℤ
    hyps: list[str] = field(default_factory=list)
    insts: list[str] = field(default_factory=list)
    exts: list[tuple[str, str, str]] = field(default_factory=list)
    # the prime of an ℓ-adic base, if the statement binds one
    ell: str | None = None
    # the item's localization: ("completion", p) or ("rationalization", 0); values are read in it (`localize`)
    loc: tuple[str, int] | None = None
    # the `[NeZero (a - b)]` that an unstable C₂ cell added for its group structure (`cell`), dropped
    # again when the value is 0 and the statement is `Subsingleton` (`iso`)
    c2_inst: str | None = None
    # hypotheses of the statement over its ℤ variables beyond `hyps` (a family's or a rule's `where`), read
    # by `degree_floor` to choose the level of a motivic unstable cell
    facts: list[str] = field(default_factory=list)

    def hyp(self, h: str) -> None:
        stronger = re.sub(r"^0 ≤ ", "1 ≤ ", h)
        if h not in self.hyps and stronger not in self.hyps:
            self.hyps.append(h)

    def inst(self, i: str) -> None:
        if i not in self.insts:
            self.insts.append(i)


@dataclass(frozen=True)
class Block:
    key: str  # marker id: the declaration's name inside its namespace
    file: str  # repository-relative path
    namespace: str
    title: str  # what the file is about (its header)
    doc: str
    binders: str
    statement: str
    entry: str | None = None  # the entry id, for entries
    # the item the statement belongs to: its id, kind (entry, table, family, rule, map_rule) and
    # atlas (a map rule's source atlas); a table cell also names its cell
    item: str = ""
    item_kind: str = ""
    atlas: str = ""
    cell: Mapping[str, Mapping[str, int]] | None = field(
        default=None, compare=False, hash=False
    )


@dataclass(frozen=True)
class Skip:
    """An item, or a table cell, without a statement, and why."""

    key: str  # the item id, or `table.cell` for a table cell
    item: str
    item_kind: str
    atlas: str
    reason: str
    category: str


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


def lean_expr(src: object, names: Mapping[str, str]) -> str:
    """An expression of the closed language (expr.py) as Lean over ℤ; names are substituted."""
    if isinstance(src, bool):
        raise Unexpressible("a boolean is not an expression", "expression")
    if isinstance(src, int):
        return str(src) if src >= 0 else f"({src})"
    tree = ast.parse(str(src).strip(), mode="eval").body
    return _strip(_lean(tree, names))


def _strip(s: str) -> str:
    if s.startswith("(") and s.endswith(")"):
        depth = 0
        for i, c in enumerate(s):
            depth += {"(": 1, ")": -1}.get(c, 0)
            if depth == 0 and i < len(s) - 1:
                return s
        return s[1:-1]
    return s


def _lean(n: ast.AST, names: Mapping[str, str]) -> str:
    if isinstance(n, ast.Constant) and type(n.value) is int:
        return str(n.value) if n.value >= 0 else f"({n.value})"
    if isinstance(n, ast.Name):
        if n.id not in names:
            raise Unexpressible(f"unknown name {n.id}", "expression")
        return names[n.id]
    if isinstance(n, ast.BinOp) and type(n.op) in _OPS:
        return f"({_lean(n.left, names)} {_OPS[type(n.op)]} {_lean(n.right, names)})"
    if (
        isinstance(n, ast.Call)
        and isinstance(n.func, ast.Name)
        and n.func.id == "is_prime"
        and len(n.args) == 1
    ):
        return f"Nat.Prime (Int.toNat {_paren_arg(_lean(n.args[0], names))})"
    if (
        isinstance(n, ast.Call)
        and isinstance(n.func, ast.Name)
        and n.func.id == "adams_m"
        and len(n.args) == 1
    ):
        # `adamsM : ℤ → ℕ` (Core.lean), read over ℤ here; `nexpr` takes it as ℕ directly
        return f"(adamsM {_paren_arg(_strip(_lean(n.args[0], names)))} : ℤ)"
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name):
        raise Unexpressible(
            f"the function {n.func.id} has no Lean rendering", "expression"
        )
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


def _paren_arg(s: str) -> str:
    return s if re.fullmatch(r"[\w.']+|\(.*\)", s) else f"({s})"


def ix_of(i: T.Index, ctx: Ctx) -> Ix:
    """A term's index (integer or template source) as an index of the statement."""
    if isinstance(i, int):
        return i
    return Z(lean_expr(i, ctx.env))


def zexpr(i: Ix) -> str:
    if isinstance(i, int):
        return str(i) if i >= 0 else f"({i})"
    return i.e if re.fullmatch(r"[\w.]+", i.e) else f"({i.e})"


# a whole index that is `adams_m(…)`, as `lean_expr` renders it (the outer parentheses stripped)
ADAMS_M = re.compile(r"adamsM (.+) : ℤ")


def nexpr(i: Ix, ctx: Ctx) -> str:
    if isinstance(i, int):
        if i < 0:
            raise Unexpressible(f"negative index {i} in a slot over ℕ", "index")
        return str(i)
    nat = ADAMS_M.fullmatch(i.e)
    if nat:  # a natural number already: no `0 ≤` hypothesis, no `toNat`
        return f"(adamsM {nat[1]})"
    ctx.hyp(f"0 ≤ {i.e}")
    return (
        f"{zexpr(i)}.toNat"
        if re.fullmatch(r"\w+", i.e)
        else (f"(Int.toNat ({i.e}))")
    )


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
        f = eval(  # noqa: S307 -- arithmetic and comparisons over the names only (checked above)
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


def cell(
    kind: str, level: str, t: Mapping[str, Ix], s: Mapping[str, Ix], ctx: Ctx
) -> tuple[str, bool]:
    """The cell's sheaf (level sheaf) or group, and whether the group is commutative."""
    if kind == "motivic_unstable":
        # π_{a,b} is a sheaf of abelian groups for a - b ≥ 2, of groups for a - b = 1 and of (pointed) sets
        # for a = b (`Core.lean`); the placeholder of the level checks its degree condition by `omega`
        k = need_field(ctx, "the motivic atlas")
        deg = degree_floor(s["a"], s["b"], [*ctx.facts, *ctx.hyps])
        name, comm = (
            ("UnstablePi", True)
            if deg is None or deg >= 2
            else ("UnstablePiGrp", False)
            if deg == 1
            else ("UnstablePiSet", False)
        )
        sh = (
            f"{name} {k} (MotSphere {k} {nexpr(t['p'], ctx)} "
            f"{nexpr(t['q'], ctx)}) {nexpr(s['a'], ctx)} {nexpr(s['b'], ctx)}"
        )
        return (sh if level == "sheaf" else f"({sh}).sections"), comm
    if kind == "motivic_stable":
        k = need_field(ctx, "the motivic atlas")
        sh = f"StablePi {k} {zexpr(s['s'])} {zexpr(s['w'])}"
        return (sh if level == "sheaf" else f"({sh}).sections"), True
    if kind == "eta_periodic":
        k = need_field(ctx, "the η-periodic atlas")
        sh = f"EtaPeriodicPi {k} {zexpr(s['m'])}"
        return (sh if level == "sheaf" else f"({sh}).sections"), True
    if level == "sheaf":
        raise Unexpressible(f"no sheaves in the {kind} atlas", "level")
    if kind == "classical_unstable":
        i = s["i"]
        if isinstance(i, int) and i < 1:
            raise Unexpressible("π_0 is not a group", "index")
        n_, i_ = nexpr(t["n"], ctx), nexpr(i, ctx)
        if not isinstance(i, int):
            ctx.inst(f"[NeZero {i_}]")
        return f"Additive (SpherePi {n_} {i_})", isinstance(i, int) and i >= 2
    if kind == "classical_stable":
        return f"StableStem {zexpr(s['k'])}", True
    if kind == "c2_unstable":
        # π_{a-b}(Map_*(S^{bσ}, S^{p,q})^{C₂}) (`Equivariant.lean`): a group for a - b ≥ 1, abelian for
        # a - b ≥ 2, a pointed set for a = b
        a, b = s["a"], s["b"]
        if isinstance(a, int) and isinstance(b, int):
            if a - b < 1:
                raise Unexpressible(
                    "π^{C₂}_{a,a} is only a pointed set, not a group", "index"
                )
            return f"Additive ({c2_set(t, s, ctx)})", a - b >= 2
        inst = f"[NeZero ({nexpr(a, ctx)} - {nexpr(b, ctx)})]"
        ctx.inst(inst)
        ctx.c2_inst = inst
        return f"Additive ({c2_set(t, s, ctx)})", False
    if kind == "c2_stable":
        return f"C2StablePi {zexpr(s['s'])} {zexpr(s['w'])}", True
    if kind == "etale":
        # πᵢ of the Bousfield–Kan completion (BousfieldKan.lean): a group for i ≥ 1, abelian for i ≥ 2
        i = s["i"]
        if isinstance(i, int) and i < 1:
            raise Unexpressible("π_0 is not a group", "index")
        i_ = nexpr(i, ctx)
        if not isinstance(i, int):
            ctx.inst(f"[NeZero {i_}]")
        return f"EtalePi ℓ {nexpr(t['n'], ctx)} {i_}", isinstance(
            i, int
        ) and i >= 2
    raise Unexpressible(f"unknown kind {kind}", "other")


def c2_set(t: Mapping[str, Ix], s: Mapping[str, Ix], ctx: Ctx) -> str:
    """The unstable C₂ cell `π^{C₂}_{a,b}(S^{p,q})` as a type (`C2Pi`, `Equivariant.lean`), without its
    group structure: a vanishing statement and a map's function need none, and hold for a = b too."""
    return (
        f"C2Pi {nexpr(t['p'], ctx)} {nexpr(t['q'], ctx)} "
        f"{nexpr(s['a'], ctx)} {nexpr(s['b'], ctx)}"
    )


C2_GROUP = re.compile(r"Additive \((C2Pi .+)\)")


# ---- values --------------------------------------------------------------------------------


def _fill(pat: str, idx: tuple[T.Index, ...], ctx: Ctx) -> str:
    def slot(m: re.Match[str]) -> str:
        i = ix_of(idx[int(m.group(2))], ctx)
        return nexpr(i, ctx) if m.group(1) else zexpr(i)

    out = re.sub(r"(nat)?#(\d+)", slot, pat)
    if "{k}" in out:
        out = out.replace("{k}", need_field(ctx, "this symbol"))
    return out


def _cell_symbol(sym: Mapping[str, Any], t: T.Sym, ctx: Ctx, level: str) -> str:
    spec = sym["cell"]
    idx = t.idx

    def fill(d: Mapping[str, Any]) -> dict[str, Ix]:
        out: dict[str, Ix] = {}
        for name, v in (d or {}).items():
            m = re.fullmatch(r"#(\d+)", str(v))
            out[name] = ix_of(idx[int(m.group(1))], ctx) if m else int(v)
        return out

    kind = ctx.kinds[spec["atlas"]]
    if level == "sheaf" and kind not in (
        "motivic_unstable",
        "motivic_stable",
        "eta_periodic",
    ):
        g, _ = cell(
            kind,
            "sections",
            fill(spec.get("target")),
            fill(spec.get("source")),
            ctx,
        )
        return f"AbSheaf.const {need_field(ctx, 'a constant sheaf')} ({g})"
    g, _ = cell(
        kind, level, fill(spec.get("target")), fill(spec.get("source")), ctx
    )
    sub = mot_sub(g)
    if sub == "Set" or (sub and level == "sheaf"):
        raise Unexpressible(
            "a cell of sets or of groups inside an abelian value", "index"
        )
    return g


def _local_ring(ctx: Ctx) -> str:
    """ℤ_[p] for an item completed at p, ℚ for a rationalized one."""
    assert ctx.loc is not None
    kind, p = ctx.loc
    return f"ℤ_[{p}]" if kind == "completion" else "ℚ"


def _local_order(n: T.Index, ctx: Ctx) -> None:
    """A cyclic summand ℤ/n of a localized value: n a concrete power of p (completed at p); none
    after a rationalization. Anything else would not be the localized group the value names."""
    assert ctx.loc is not None
    kind, p = ctx.loc
    q = n if isinstance(n, int) else None
    while kind == "completion" and q is not None and q > 1 and q % p == 0:
        q //= p
    if q != 1:
        raise Unexpressible(
            f"Z/{n} in a value {'completed at ' + str(p) if kind == 'completion' else 'rationalized'}",
            "localized",
        )


def localization(
    dom: Domain, it: Entry | Table | Family | Rule
) -> tuple[str, int] | None:
    """The item's localization as `Ctx.loc`, or None for an integral item. Only the classical atlases
    state localized values (their groups are finitely generated, so the p-completion is G ⊗ ℤ_p);
    the others, an inverted characteristic and a prime without a `Fact` instance stay unstated."""
    loc = it.localization or dom.bases[it.base.id].localization
    if not loc:
        return None
    how = (
        f"completed at {loc['at']} and η"
        if loc["kind"] == "completion" and loc.get("eta")
        else f"completed at {loc['at']}"
        if loc["kind"] == "completion"
        else "rationalized"
        if loc["kind"] == "rationalization"
        else "characteristic inverted"
    )
    kind = dom.atlases[it.atlas].kind
    if loc.get("eta"):
        # the (ℓ,η)-completion is not G ⊗ ℤ_ℓ of an integral group (SPEC §13.29)
        raise Unexpressible(
            f"localized ({how}), not an integral value", "localized"
        )
    if kind not in REAL_KINDS or loc["kind"] not in (
        "completion",
        "rationalization",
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


def localize(
    lhs: str, comm: bool, kind: str, s: Mapping[str, Ix], ctx: Ctx
) -> str:
    """The cell of a localized item: `G ⊗ ℤ_[p]` (completed at p) or `G ⊗ ℚ` (rationalized).
    π_i with a variable i is commutative under the hypothesis `[Nontrivial (Fin i)]` (i ≥ 2)."""
    if ctx.loc is None:
        return lhs
    if not comm:
        i = s.get("i")
        if kind != "classical_unstable" or i is None or isinstance(i, int):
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
    (r"\^\{(\d+)\}", r"^\1"),
)


def bound_plain(latex: str) -> str:
    """A bound's LaTeX in the plain notation of values (`Z/8 + (Z/3)^2`)."""
    for rx, sub in BOUND_LATEX:
        latex = re.sub(rx, sub, latex)
    return latex


def _bound(latex: str, ctx: Ctx) -> str:
    """The group a bound names (LaTeX as in the data: `\\mathbb{Z}/8\\oplus(\\mathbb{Z}/3)^{2}`)."""
    plain = bound_plain(latex)
    try:
        t = T.parse(plain, ctx.voc)
    except T.TermError as ex:
        raise Unexpressible(f"the bound {latex} is not a term", "open") from ex
    n = len(ctx.exts)
    g = group(t, ctx)
    if len(ctx.exts) != n:
        raise Unexpressible("an extension in a bound", "open")
    return g


def bounds_statement(lhs: str, value: Value, ctx: Ctx) -> str:
    """An open value's bounds: `contains A` as an injection A → G, `surjects_onto A` as a surjection
    G → A, `nonzero` as `Nontrivial G` (SPEC §2.3.1). Without bounds the value is open and has no statement."""
    if not value.bounds:
        raise Unexpressible("the value is open", "open")
    parts = []
    for k, latex in value.bounds:
        if k == "nonzero":
            parts.append(f"Nontrivial ({lhs})")
            continue
        a = _bound(latex, ctx)
        parts.append(
            f"∃ f : {a} →+ {lhs}, Function.Injective f"
            if k == "contains"
            else f"∃ f : {lhs} →+ {a}, Function.Surjective f"
        )
    return " ∧ ".join(f"({x})" for x in parts) if len(parts) > 1 else parts[0]


def group(t: T.Term, ctx: Ctx) -> str:
    """The Lean type of the group the term denotes (sections level)."""
    if isinstance(t, T.Zero):
        return "Unit"
    if isinstance(t, T.Int):
        return _local_ring(ctx) if ctx.loc else "ℤ"
    if isinstance(t, T.Rat):
        if ctx.loc and ctx.loc[0] == "rationalization":
            return "ℚ"
        raise Unexpressible("Q outside a rationalized item", "localized")
    if isinstance(t, T.Unknown):
        raise Unexpressible("the value is open", "open")
    if isinstance(t, T.PAdic):
        if ctx.loc == ("completion", t.p):
            return f"ℤ_[{t.p}]"
        raise Unexpressible(
            f"Z_{t.p} is a completed value, not an integral one", "completed"
        )
    if ctx.loc and isinstance(t, T.Sym | T.Compl):
        raise Unexpressible(
            "a symbol or completion inside a localized value", "localized"
        )
    if isinstance(t, T.Sym):
        if t.id in SHEAF_LEAN:
            sh = _sheaf_on_all_morphisms(t.id, ctx.fld)
            if ctx.fld not in NOT_A_FIELD:
                sh = SHEAF_SECTIONS_LEAN.get(t.id, sh)
            return f"({_fill(sh, t.idx, ctx)}).sections"
        sym = ctx.symbols.get(t.id) or {}
        if sym.get("role") == "cell":
            return _cell_symbol(sym, t, ctx, "sections")
        if not sym.get("lean"):
            raise Unexpressible(
                f"symbol {t.id} has no Lean rendering", "symbol"
            )
        out = _fill(str(sym["lean"]), t.idx, ctx)
        return f"({out}).sections" if sym.get("role") == "sheaf" else out
    if isinstance(t, T.Sum):
        return " × ".join(_paren(group(p, ctx)) for p in t.parts)
    if isinstance(t, T.Pow):
        if t.k == 0:
            return "Unit"
        g = _paren(group(t.base, ctx))
        return " × ".join([g] * t.k)
    if isinstance(t, T.Quot):
        if ctx.loc:
            _local_order(t.n, ctx)
        if isinstance(t.base, T.Int):
            return f"ZMod {nexpr(ix_of(t.n, ctx), ctx)}"
        return f"ModN ({group(t.base, ctx)}) {nexpr(ix_of(t.n, ctx), ctx)}"
    if isinstance(t, T.Ext):
        x = f"X{len(ctx.exts) + 1}"
        ctx.exts.append((x, group(t.sub, ctx), group(t.quot, ctx)))
        return x
    if isinstance(t, T.Compl):
        if ctx.ell is None:
            raise Unexpressible(
                "an ℓ-adic completion needs the base l_adic", "completed"
            )
        zl = f"ℤ_[{ctx.ell}]"
        if isinstance(t.base, T.Int):
            return zl
        return f"TensorProduct ℤ ({group(t.base, ctx)}) {zl}"
    raise Unexpressible(f"not a term: {t!r}", "other")


def sheaf(t: T.Term, ctx: Ctx) -> str:
    """The Lean sheaf the term denotes (sheaf level)."""
    k = need_field(ctx, "a sheaf")
    if isinstance(t, T.Zero):
        return f"ZeroSheaf {k}"
    if isinstance(t, T.Int):
        return f"ZSheaf {k}"
    if isinstance(t, T.Unknown):
        raise Unexpressible("the value is open", "open")
    if isinstance(t, T.PAdic):
        raise Unexpressible(
            f"Z_{t.p} is a completed value, not an integral one", "completed"
        )
    if isinstance(t, T.Sym):
        if t.id in SHEAF_LEAN:
            return _fill(_sheaf_on_all_morphisms(t.id, ctx.fld), t.idx, ctx)
        sym = ctx.symbols.get(t.id) or {}
        if sym.get("role") == "cell":
            return _cell_symbol(sym, t, ctx, "sheaf")
        if sym.get("role") != "sheaf" or not sym.get("lean"):
            raise Unexpressible(
                f"symbol {t.id} is not a sheaf with a Lean rendering", "symbol"
            )
        return _fill(str(sym["lean"]), t.idx, ctx)
    if isinstance(t, T.Sum | T.Pow):
        parts = list(t.parts) if isinstance(t, T.Sum) else [t.base] * t.k
        if not parts:
            return f"ZeroSheaf {k}"
        out = sheaf(parts[-1], ctx)
        for p in reversed(parts[:-1]):
            out = f"AbSheaf.sum ({sheaf(p, ctx)}) ({out})"
        return out
    if isinstance(t, T.Quot):
        n = nexpr(ix_of(t.n, ctx), ctx)
        if isinstance(t.base, T.Int):
            return f"AbSheaf.const {k} (ZMod {n})"
        return f"AbSheaf.modN ({sheaf(t.base, ctx)}) {n}"
    if isinstance(t, T.Ext):
        x = f"X{len(ctx.exts) + 1}"
        ctx.exts.append((x, sheaf(t.sub, ctx), sheaf(t.quot, ctx)))
        return x
    if isinstance(t, T.Compl):
        raise Unexpressible("no ℓ-adic completion of a sheaf", "completed")
    raise Unexpressible(f"not a term: {t!r}", "other")


def _paren(s: str) -> str:
    return f"({s})" if " × " in s else s


def iso(lhs: str, value: Value, level: str, comm: bool, ctx: Ctx) -> str:
    """`lhs` is the value: an isomorphism, or an extension statement."""
    t = value.term
    if t is None:
        raise Unexpressible("the value is free text (W067)", "free_text")
    c2 = C2_GROUP.fullmatch(lhs)
    if c2 and isinstance(t, T.Zero) and not ctx.exts:
        # an unstable C₂ cell is 0: one point, for a = b too, so without the group structure
        if ctx.c2_inst in ctx.insts:
            ctx.insts.remove(ctx.c2_inst)
        return f"Subsingleton ({c2[1]})"
    sub = mot_sub(lhs)
    if sub:
        what = "sets" if sub == "Set" else "groups"
        if isinstance(t, T.Unknown):
            if level == "sheaf":
                sheaf(t, ctx)  # an open value: raises
            if sub == "Set" and any(k != "nonzero" for k, _ in value.bounds):
                raise Unexpressible(
                    f"a bound by a group on a sheaf of {what}", "index"
                )
            return bounds_statement(lhs, value, ctx)
        if isinstance(t, T.Ext):
            raise Unexpressible(f"an extension of a sheaf of {what}", "index")
        if level == "sheaf":
            main = f"{sub}Sheaf.Iso ({lhs}) (AbSheaf.to{sub} ({sheaf(t, ctx)}))"
        else:
            main = f"Nonempty ({lhs} {'≃' if sub == 'Set' else '≃+'} {group(t, ctx)})"
        if ctx.exts:
            raise Unexpressible(
                f"an extension inside the value of a sheaf of {what}", "index"
            )
        return main
    if isinstance(t, T.Unknown) and level != "sheaf":
        return bounds_statement(lhs, value, ctx)
    if level == "sheaf":
        k = need_field(ctx, "a sheaf")
        if isinstance(t, T.Ext):
            a, b = sheaf(t.sub, ctx), sheaf(t.quot, ctx)
            main = f"AbSheaf.IsExtension ({a}) ({lhs}) ({b})"
        else:
            main = f"AbSheaf.Iso ({lhs}) ({sheaf(t, ctx)})"
        binder = f" : AbSheaf {k}"
        cond = "AbSheaf.IsExtension ({a}) {x} ({b})"
    else:
        if isinstance(t, T.Ext):
            a, b = group(t.sub, ctx), group(t.quot, ctx)
            ext = "IsExtension" if comm else "IsExtension'"
            main = f"{ext} ({a}) ({lhs}) ({b})"
        else:
            main = f"Nonempty ({lhs} ≃+ {group(t, ctx)})"
        binder = " : Type) (_ : AddCommGroup {x}"
        cond = "IsExtension ({a}) {x} ({b})"
    if not ctx.exts:
        return main
    xs = " ".join(f"({x}{binder.format(x=x)})" for x, _, _ in ctx.exts)
    conds = " ∧ ".join(cond.format(a=a, x=x, b=b) for x, a, b in ctx.exts)
    return f"∃ {xs}, {conds} ∧ {main}"


# ---- items ---------------------------------------------------------------------------------


def _ctx(
    dom: Domain, base: str, symbols: Mapping[str, Mapping[str, Any]]
) -> tuple[Ctx, str]:
    if base not in BASE_FIELD:
        raise Unexpressible(
            f"the placeholders know no ring for the base {base}", "base"
        )
    fld, binder = BASE_FIELD[base]
    kinds = {a.id: a.kind for a in dom.atlases.values()}
    return Ctx(fld, dom.voc, symbols, kinds, ell=BASE_ELL.get(base)), binder


_LOWER = (
    (re.compile(r"^(-?\d+) ≤ ([\w.']+)$"), 1, 2, 0),
    (re.compile(r"^([\w.']+) ≥ (-?\d+)$"), 2, 1, 0),
    (re.compile(r"^(-?\d+) < ([\w.']+)$"), 1, 2, 1),
    (re.compile(r"^([\w.']+) > (-?\d+)$"), 2, 1, 1),
)


def _lower_bound(h: str) -> tuple[str, int] | None:
    """(x, c) for a hypothesis saying c ≤ x of a variable x and an integer c (all are ℤ)."""
    for rx, c, x, plus in _LOWER:
        m = rx.match(h)
        if m:
            return m.group(x), int(m.group(c)) + plus
    return None


def _dedupe_hyps(hyps: list[str]) -> list[str]:
    """Hypotheses without repeats: `n ≥ 1` and `1 ≤ n` are one, and of two lower bounds of a
    variable only the stronger stays (in the place and spelling of its first occurrence)."""
    best: dict[str, int] = {}
    for h in hyps:
        lb = _lower_bound(h)
        if lb:
            best[lb[0]] = max(best.get(lb[0], lb[1]), lb[1])
    out: list[str] = []
    done: set[str] = set()
    for h in hyps:
        lb = _lower_bound(h)
        if lb is None:
            if h not in out:
                out.append(h)
        elif lb[1] == best[lb[0]] and lb[0] not in done:
            done.add(lb[0])
            out.append(h)
    return out


def _binders(
    base_binder: str,
    requires: tuple[str, ...],
    params: str,
    ctx: Ctx,
    extra: list[str],
) -> str:
    out = [base_binder] if base_binder else []
    out += [
        REQUIRE[r]
        for r in requires
        if r in REQUIRE and REQUIRE[r] not in base_binder
    ]
    if params:
        out.append(params)
    hyps = _dedupe_hyps([*extra, *ctx.hyps])
    out += [f"(h{i} : {h})" if i else f"(h : {h})" for i, h in enumerate(hyps)]
    out += ctx.insts
    return " ".join(out)


def _doc_text(text: str) -> str:
    """Text from the data, made safe inside a Lean doc comment: Lean's block comments nest, so
    neither `/-` (opens a nested comment) nor `-/` (closes the doc comment) may stay intact."""
    return text.replace("-/", "- /").replace("/-", "/ -")


def _doc(
    kind: str,
    iid: str,
    title: str,
    status: str,
    level: str,
    base: str,
    value: str,
    url: str,
    extra: str = "",
) -> str:
    return (
        f"/-- Atlas {kind} `{iid}`: {_doc_text(title)}.\n"
        f"Status {status}; verification {level}; base {_doc_text(base)}."
        f"{_doc_text(extra)}\n"
        f"Value: {_doc_text(value)}. See {url} -/"
    )


def _value_text(value: Value, ctx: Ctx) -> str:
    """The value for the doc comment, with an open value's bounds and the item's localization."""
    out = value.plain
    if value.bounds:
        out += (
            " ("
            + "; ".join(
                f"{k.replace('_', ' ')} {bound_plain(x)}".strip()
                for k, x in value.bounds
            )
            + ")"
        )
    if ctx.loc:
        kind, p = ctx.loc
        out += (
            f"; completed at {p}: the cell is G ⊗ ℤ_[{p}]"
            if kind == "completion"
            else "; rationalized: the cell is G ⊗ ℚ"
        )
    return out


def _base_label(dom: Domain, bid: str, requires: tuple[str, ...]) -> str:
    lab = re.sub(r"\$", "", dom.bases[bid].label if bid in dom.bases else bid)
    return f"{lab} (requires: {', '.join(requires) or 'none'})"


def entry_file(e: Entry, kind: str) -> str:
    if e.lean.get("file"):
        return str(e.lean["file"])
    if kind == "motivic_unstable":
        return f"lean/AtlasOfSpheres/Unstable/S_{e.target['p']}_{e.target['q']}.lean"
    return f"lean/AtlasOfSpheres/{FOLDER[kind]}/Entries.lean"


def namespace(kind: str) -> str:
    return f"AtlasOfSpheres.{FOLDER[kind]}"


def entry_block(
    dom: Domain, e: Entry, symbols: Mapping[str, Mapping[str, Any]]
) -> Block:
    kind = dom.atlases[e.atlas].kind
    ctx, bb = _ctx(dom, e.base.id, symbols)
    ctx.loc = localization(dom, e)
    level = e.level or levels_of(kind)[0]
    given = str(e.lean.get("statement") or "").strip()
    if given:
        stmt = given
    else:
        lhs, comm = cell(kind, level, dict(e.target), dict(e.source), ctx)
        lhs = localize(lhs, comm, kind, dict(e.source), ctx)
        stmt = iso(lhs, e.value, level, comm or ctx.loc is not None, ctx)
    # the notions named by hand in the data; without them the sentence is left out (it said "none" above a statement
    # full of placeholders, UX review 2026-12-06)
    tg = ", ".join(e.lean.get("mathlib_targets") or [])
    path = dom.atlases[e.atlas].path
    base = _base_label(dom, e.base.id, e.base.requires)
    doc = (
        f"/-- Atlas `{e.id}`: {_doc_text(e.title)}.\n"
        f"Status {e.status}; verification {e.verification.level}; "
        f"base {_doc_text(base)}.\n"
        f"Value: {_doc_text(_value_text(e.value, ctx))}."
        + (f" Missing mathlib notions: {_doc_text(tg)}." if tg else "")
        + "\n"
        f"See {SITE}/{path}/e/{e.id}/ -/"
    )
    return Block(
        key=e.id,
        file=entry_file(e, kind),
        namespace=namespace(kind),
        title=f"`S^{{{e.target['p']},{e.target['q']}}}`"
        if kind == "motivic_unstable"
        else f"entries of the {kind} atlas",
        doc=doc,
        binders=_binders(bb, e.base.requires, "", ctx, []),
        statement=stmt,
        entry=e.id,
        item=e.id,
        item_kind="entry",
        atlas=e.atlas,
    )


def _cell_name(t: Mapping[str, int], s: Mapping[str, int]) -> str:
    return "_".join(
        f"{n}{v}" if v >= 0 else f"{n}m{-v}"
        for n, v in [*t.items(), *s.items()]
    )


def table_blocks(
    dom: Domain, tb: Table, symbols: Mapping[str, Mapping[str, Any]]
) -> list[Block | Skip]:
    kind = dom.atlases[tb.atlas].kind
    level = tb.level or levels_of(kind)[0]
    out: list[Block | Skip] = []
    for c in tb.cells:
        key = f"{tb.id}.{_cell_name(c.target, c.source)}"
        try:
            out.append(_table_cell(dom, tb, c, kind, level, key, symbols))
        except Unexpressible as ex:
            out.append(
                Skip(key, tb.id, "table", tb.atlas, str(ex), ex.category)
            )
    return out


def _table_cell(
    dom: Domain,
    tb: Table,
    c: TableCell,
    kind: str,
    level: str,
    key: str,
    symbols: Mapping[str, Mapping[str, Any]],
) -> Block:
    ctx, bb = _ctx(dom, tb.base.id, symbols)
    ctx.loc = localization(dom, tb)
    lhs, comm = cell(kind, level, dict(c.target), dict(c.source), ctx)
    lhs = localize(lhs, comm, kind, dict(c.source), ctx)
    stmt = iso(lhs, c.value, level, comm or ctx.loc is not None, ctx)
    path = dom.atlases[tb.atlas].path
    doc = _doc(
        "table cell",
        key,
        tb.title,
        tb.status,
        tb.verification.level,
        _base_label(dom, tb.base.id, tb.base.requires),
        _value_text(c.value, ctx),
        f"{SITE}/{path}/t/{tb.id}/",
    )
    return Block(
        key=key,
        file=f"lean/AtlasOfSpheres/{FOLDER[kind]}/Tables.lean",
        namespace=namespace(kind),
        title=f"tables of the {kind} atlas",
        doc=doc,
        binders=_binders(bb, tb.base.requires, "", ctx, []),
        statement=stmt,
        item=tb.id,
        item_kind="table",
        atlas=tb.atlas,
        cell={"target": dict(c.target), "source": dict(c.source)},
    )


def family_block(
    dom: Domain, f: Family, symbols: Mapping[str, Mapping[str, Any]]
) -> Block:
    kind = dom.atlases[f.atlas].kind
    level = f.level or levels_of(kind)[0]
    ctx, bb = _ctx(dom, f.base.id, symbols)
    if ctx.fld in f.params:
        raise Unexpressible(
            f"parameter {ctx.fld} clashes with the base field", "name"
        )
    ctx.env = {p: p for p in f.params}
    where = lean_expr(f.where, ctx.env)

    def idx(d: Mapping[str, int | str]) -> dict[str, Ix]:
        return {
            n: v if isinstance(v, int) else Z(lean_expr(v, ctx.env))
            for n, v in d.items()
        }

    ctx.loc = localization(dom, f)
    ctx.facts = [where]
    lhs, comm = cell(kind, level, idx(f.target), idx(f.source), ctx)
    lhs = localize(lhs, comm, kind, idx(f.source), ctx)
    stmt = iso(lhs, f.value, level, comm or ctx.loc is not None, ctx)
    path = dom.atlases[f.atlas].path
    doc = _doc(
        "family",
        f.id,
        f.title,
        f.status,
        f.verification.level,
        _base_label(dom, f.base.id, f.base.requires),
        _value_text(f.value, ctx),
        f"{SITE}/{path}/f/{f.id}/",
    )
    return Block(
        key=f.id,
        file=f"lean/AtlasOfSpheres/{FOLDER[kind]}/Families.lean",
        namespace=namespace(kind),
        title=f"families of the {kind} atlas",
        doc=doc,
        binders=_binders(
            bb, f.base.requires, f"({' '.join(f.params)} : ℤ)", ctx, [where]
        ),
        statement=stmt,
        item=f.id,
        item_kind="family",
        atlas=f.atlas,
    )


def exponent_statement(lhs: str, ex: Mapping[str, Any], ctx: Ctx) -> str:
    """SPEC §2.4.1: p^e kills the p-primary torsion of the cell, for the primes `prime` names
    (a prime, `odd` or `all`). An unnamed bound (`bound: unnamed`) has no rendering yet."""
    if ex.get("bound") == "unnamed" or "power" not in ex:
        raise Unexpressible(
            "an exponent bound that names no number has no rendering yet",
            "exponent",
        )
    e = ex["power"]
    e_ = (
        str(e)
        if isinstance(e, int)
        else f"Int.toNat {_paren_arg(lean_expr(e, ctx.env))}"
    )
    kills = f"∀ x : {lhs}, (∃ m : ℕ, p ^ m • x = 0) → p ^ {e_} • x = 0"
    prime = ex.get("prime", "all")
    if isinstance(prime, int):
        return kills.replace("p ^", f"{prime} ^")
    odd = " → p ≠ 2" if prime == "odd" else ""
    return f"∀ p : ℕ, p.Prime{odd} → {kills}"


def direct_sum_statement(
    kind: str,
    level: str,
    lhs: str,
    summands: tuple[tuple[Template, Template], ...],
    ctx: Ctx,
) -> str:
    """SPEC §2.4.2: the cell is the product of the summed cells."""

    def idx(d: Template) -> dict[str, Ix]:
        return {
            n: x if isinstance(x, int) else Z(lean_expr(x, ctx.env))
            for n, x in d.items()
        }

    parts = [cell(kind, level, idx(t), idx(s), ctx)[0] for t, s in summands]
    if not parts:
        raise Unexpressible("a direct sum without summands", "direct_sum")
    return f"Nonempty ({lhs} ≃+ {' × '.join(f'({x})' for x in parts)})"


def rule_block(
    dom: Domain, r: Rule, symbols: Mapping[str, Mapping[str, Any]]
) -> Block:
    kind = dom.atlases[r.atlas].kind
    K = KINDS[kind]
    level = r.level or levels_of(kind)[0]
    ctx, bb = _ctx(dom, r.base.id, symbols)
    path = dom.atlases[r.atlas].path
    if level == "sheaf" and r.kind in ("exponent", "direct_sum"):
        raise Unexpressible(
            f"an {r.kind} rule at sheaf level has no rendering yet", r.kind
        )
    if r.kind in ("exponent", "direct_sum"):
        names = [*K.target, *K.source]
        v = {n: n for n in names}
        ctx.env = {**v, **COORDS[kind](v)}
        for h in [lean_expr(r.where, ctx.env), *VALID[kind](v)]:
            ctx.hyp(h)
        hyps: list[str] = []
        lhs, _ = cell(
            kind,
            level,
            {n: Z(n) for n in K.target},
            {n: Z(n) for n in K.source},
            ctx,
        )
        stmt = (
            exponent_statement(lhs, r.exponent or {}, ctx)
            if r.kind == "exponent"
            else direct_sum_statement(kind, level, lhs, r.summands, ctx)
        )
    elif r.kind == "vanishing":
        names = [*K.target, *K.source]
        v = {n: n for n in names}
        ctx.env = {**v, **COORDS[kind](v)}
        for h in [lean_expr(r.where, ctx.env), *VALID[kind](v)]:
            ctx.hyp(h)
        hyps = []
        lhs, _ = cell(
            kind,
            level,
            {n: Z(n) for n in K.target},
            {n: Z(n) for n in K.source},
            ctx,
        )
        stmt = iso(lhs, Value("0", "0", T.Zero()), level, True, ctx)
    else:
        names = list(K.source)
        v = {n: n for n in names}
        ctx.env = v
        hyps = [lean_expr(r.where, v)]
        ctx.facts = hyps
        src = {n: Z(n) for n in names}
        (t1, t2) = r.between
        c1, _ = cell(kind, level, dict(t1), src, ctx)
        c2, _ = cell(kind, level, dict(t2), src, ctx)
        sub = mot_sub(c1)
        stmt = (
            f"{sub or 'Ab'}Sheaf.Iso ({c1}) ({c2})"
            if level == "sheaf"
            else f"Nonempty ({c1} {'≃' if sub == 'Set' else '≃+'} {c2})"
        )
    if ctx.fld in names:
        raise Unexpressible(
            f"index {ctx.fld} clashes with the base field", "name"
        )
    doc = _doc(
        f"{r.kind.replace('_', ' ')} rule",
        r.id,
        r.title,
        r.status,
        r.verification.level,
        _base_label(dom, r.base.id, r.base.requires),
        {
            "vanishing": "0",
            "exponent": "an exponent bound",
            "direct_sum": "a direct sum of cells",
        }.get(r.kind, "isomorphic cells"),
        f"{SITE}/{path}/r/{r.id}/",
    )
    return Block(
        key=r.id,
        file=f"lean/AtlasOfSpheres/{FOLDER[kind]}/Rules.lean",
        namespace=namespace(kind),
        title=f"rules of the {kind} atlas",
        doc=doc,
        binders=_binders(
            bb, r.base.requires, f"({' '.join(names)} : ℤ)", ctx, hyps
        ),
        statement=stmt,
        item=r.id,
        item_kind="rule",
        atlas=r.atlas,
    )


def affine(
    map_kind: str, fk: str, tk: str
) -> tuple[dict[str, str], dict[str, str]]:
    """The map's index transform (kinds.MAPS) as Lean ℤ expressions over the source indices.

    Every transform is affine, so evaluating it at 0 and at the unit vectors determines it;
    a further point checks that it really is affine."""
    FK = KINDS[fk]
    names = [*FK.target, *FK.source]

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
        out = " + ".join(terms).replace("+ -", "- ")
        return out

    tt = {o[2:]: expr(o) for o in zero if o.startswith("t.")}
    ss = {o[2:]: expr(o) for o in zero if o.startswith("s.")}
    return tt, ss


# the properties of a map that need no group structure on its source
C2_PROPERTIES = frozenset({"iso", "injective", "surjective"})

PROPERTY = {
    "iso": "Function.Bijective ({f})",
    "injective": "Function.Injective ({f})",
    "surjective": "Function.Surjective ({f})",
    "split_surjective": "∃ g : {b} →+ {a}, ({f}).comp g = AddMonoidHom.id _",
    "nonzero": "({f}) ≠ 0",
    # the image lies in n · B (SPEC §13.12)
    "image_in": "∀ x : {a}, ∃ y : {b}, ({f}) x = ({n} : ℤ) • y",
    # the map induces A ⊗ ℤ_ℓ ≅ B
    "completion": (
        "∃ e : TensorProduct ℤ ({a}) ℤ_[{ell}] ≃+ {b}, "
        "∀ x : {a}, e (TensorProduct.tmul ℤ x 1) = ({f}) x"
    ),
}


# the atlases whose cells are finitely generated real definitions (AtlasOfSpheres/TauCeti.lean), so that a
# completed or rationalized item can be stated as `G ⊗ ℤ_p`
REAL_KINDS = frozenset({"classical_unstable", "classical_stable"})
# the atlases whose cells are real definitions at all: those and the C₂ groups (Equivariant.lean,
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


def map_rule_block(
    dom: Domain,
    mr: MapRule,
    qualifier: str | None,
    symbols: Mapping[str, Mapping[str, Any]],
) -> Block:
    if qualifier:
        raise Unexpressible(
            f"qualifier {qualifier!r} has no Lean rendering", "qualifier"
        )
    m = dom.maps[mr.map]
    fk, tk = dom.atlases[m.from_].kind, dom.atlases[m.to].kind
    FK = KINDS[fk]
    ctx, bb = _ctx(dom, mr.base.id, symbols)
    names = [*FK.target, *FK.source]
    if ctx.fld in names:
        raise Unexpressible(
            f"index {ctx.fld} clashes with the base field", "name"
        )
    v = {n: n for n in names}
    ctx.env = {**v, **COORDS[fk](v)}
    for h in [lean_expr(mr.where, ctx.env), *VALID[fk](v)]:
        ctx.hyp(h)
    hyps: list[str] = []
    t = {n: Z(n) for n in FK.target}
    s = {n: Z(n) for n in FK.source}
    if fk == "c2_unstable":
        # a map out of an unstable C₂ cell is a function: the cell is a group only for a - b ≥ 1
        if mr.property not in C2_PROPERTIES:
            raise Unexpressible(
                f"property {mr.property} of a map out of a pointed set", "map"
            )
        a, comm = c2_set(t, s, ctx), False
    else:
        a, comm = cell(fk, "sections", t, s, ctx)
        if mot_sub(a) == "Set":
            raise Unexpressible(
                f"the map {m.id} out of a sheaf of sets has no Lean function yet",
                "map",
            )
    if MAPS.get((m.kind, fk), ("", None))[0] != tk:
        raise Unexpressible("the map's kinds do not match kinds.py", "map")
    tt, ss = affine(m.kind, fk, tk)
    # a map into an ℓ-adic atlas binds ℓ, after the source base's binders
    ell = BASE_ELL.get(m.to_base or "")
    if ell:
        bb = " ".join(x for x in (bb, BASE_FIELD[m.to_base or ""][1]) if x)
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
    to_ctx = ctx
    if BASE_FIELD.get(m.to_base or "", (ctx.fld, ""))[0] is None:
        to_ctx = Ctx(
            None,
            ctx.voc,
            symbols,
            ctx.kinds,
            hyps=ctx.hyps,
            insts=ctx.insts,
            ell=ell,
        )

    def conv(d: Mapping[str, str]) -> dict[str, Ix]:
        return {
            n: int(x) if re.fullmatch(r"-?\d+", x) else Z(x)
            for n, x in d.items()
        }

    if m.id == "fixed_points_c2_unstable":
        # the real map (Equivariant.lean); its target `π_{a-b}(S^{p-q})` is part of its type
        b, f = "", "c2FixedPoints " + a.removeprefix("C2Pi ")
    elif m.id == "stab_c2":
        # the real stabilization (EquivariantStable.lean), into `C2StablePi s w` with s = a - p, w = b - q;
        # its four index hypotheses follow from the statement's
        b, _ = cell(tk, "sections", conv(tt), conv(ss), to_ctx)
        f = (
            f"c2Stab {a.removeprefix('C2Pi ')} {b.removeprefix('C2StablePi ')}"
            " (by omega) (by omega) (by omega) (by omega)"
        )
    elif fk == "c2_unstable":
        # the source is only a pointed set for a = b, so a placeholder homomorphism does not fit
        raise Unexpressible(
            f"the map {m.id} out of an unstable C₂ cell has no Lean function yet",
            "map",
        )
    else:
        b, _ = cell(tk, "sections", conv(tt), conv(ss), to_ctx)
        f = map_term(m.id, a, b)
    n = lean_expr(mr.multiple, ctx.env) if mr.multiple is not None else ""
    stmt = PROPERTY[mr.property].format(f=f, a=a, b=b, ell=ell, n=n)
    doc = _doc(
        "map rule",
        mr.id,
        mr.title or f"{mr.property} along the map {m.id}",
        mr.status,
        mr.verification.level,
        _base_label(dom, mr.base.id, mr.base.requires),
        mr.property,
        f"{SITE}/maps/",
    )
    return Block(
        key=mr.id,
        file="lean/AtlasOfSpheres/Maps.lean",
        namespace="AtlasOfSpheres.Maps",
        title="map rules",
        doc=doc,
        binders=_binders(
            bb, mr.base.requires, f"({' '.join(names)} : ℤ)", ctx, hyps
        ),
        statement=stmt,
        item=mr.id,
        item_kind="map_rule",
        atlas=map_rule_atlas(dom, mr),
    )


def inventory(
    dom: Domain, plain: Mapping[str, Any]
) -> tuple[list[Block], list[Skip]]:
    """Every item's block, and the items (or table cells) without a statement, with the reason."""
    symbols = {
        s["id"]: s
        for s in (plain.get("vocabularies") or {}).get("symbols") or []
    }
    quals = {m["id"]: m.get("qualifier") for m in plain.get("map_rules") or []}
    out: list[Block] = []
    skipped: list[Skip] = []

    def take(
        item_kind: str, iid: str, atlas: str, make: Callable[[], Block]
    ) -> None:
        try:
            out.append(make())
        except Unexpressible as ex:
            skipped.append(
                Skip(iid, iid, item_kind, atlas, str(ex), ex.category)
            )

    def localized(it: Entry | Table | Family | Rule, item_kind: str) -> bool:
        """Skipped for its localization: outside the classical atlases (`localization`), or a rule."""
        try:
            loc = localization(dom, it)
            if loc and item_kind == "rule":
                raise Unexpressible(
                    "a localized rule has no rendering yet", "localized"
                )
        except Unexpressible as ex:
            skipped.append(
                Skip(it.id, it.id, item_kind, it.atlas, str(ex), ex.category)
            )
            return True
        return False

    for e in dom.entries.values():
        if not localized(e, "entry"):
            take("entry", e.id, e.atlas, partial(entry_block, dom, e, symbols))
    for tb in dom.tables.values():
        if localized(tb, "table"):
            continue
        for x in table_blocks(dom, tb, symbols):
            if isinstance(x, Skip):
                skipped.append(x)
            else:
                out.append(x)
    for f in dom.families.values():
        if not localized(f, "family"):
            take(
                "family", f.id, f.atlas, partial(family_block, dom, f, symbols)
            )
    for r in dom.rules.values():
        if not localized(r, "rule"):
            take("rule", r.id, r.atlas, partial(rule_block, dom, r, symbols))
    for mr in dom.map_rules.values():
        if mr.localization:
            loc = mr.localization
            how = (
                f"after completion at {loc['at']} and η"
                if loc["kind"] == "completion" and loc.get("eta")
                else f"after completion at {loc['at']}"
                if loc["kind"] == "completion"
                else "after rationalization"
            )
            skipped.append(
                Skip(
                    mr.id,
                    mr.id,
                    "map_rule",
                    map_rule_atlas(dom, mr),
                    f"holds {how}, not on the integral groups",
                    "localized",
                )
            )
            continue
        take(
            "map_rule",
            mr.id,
            map_rule_atlas(dom, mr),
            partial(map_rule_block, dom, mr, quals.get(mr.id), symbols),
        )
    return out, skipped


def blocks(
    dom: Domain, plain: Mapping[str, Any]
) -> tuple[list[Block], list[str]]:
    """Every item's block, and the items without a statement as `id: reason`."""
    out, skipped = inventory(dom, plain)
    return out, [f"{s.key}: {s.reason}" for s in skipped]


# ---- marker blocks -------------------------------------------------------------------------


def header_hash(head: str) -> str:
    """Hash of everything the generator owns in a block (docstring and statement)."""
    return hashlib.sha256(head.encode("utf-8")).hexdigest()[:16]


# one generated block in a file: the generator's own markers, not Lean syntax
MARKER_BLOCK = re.compile(
    re.escape(BEGIN)
    + r"(?P<id>[A-Za-z0-9_.]+)  sha256:(?P<hash>[0-9a-f]+)\n(?P<head>.*?)"
    + re.escape(PROOF)
    + r"\n(?P<proof>.*?)"
    + re.escape(END)
    + r"(?P=id)\n",
    re.S,
)


def proofs_in(text: str) -> dict[str, str]:
    """The human-owned proof of every generated block in a file's text, by block key."""
    return {
        m.group("id"): m.group("proof").rstrip("\n")
        for m in MARKER_BLOCK.finditer(text)
    }


def proof_of(block: str) -> str:
    """The human-owned region of a block: the lines between ATLAS-PROOF and the end marker."""
    tail = block.split(PROOF + "\n", 1)[1]
    return tail.rsplit("\n" + END, 1)[0]


@deal.ensure(
    lambda b, proof="  sorry", result="": proof_of(result) == proof.rstrip()
)
def render(b: Block, proof: str = "  sorry") -> str:
    """A generated block; the proof passed in comes back unchanged below ATLAS-PROOF."""
    bind = f" {b.binders}" if b.binders else ""
    head = f"{b.doc}\ntheorem {b.key}{bind} :\n    {b.statement} := by\n"
    return (
        f"{BEGIN}{b.key}  sha256:{header_hash(head)}\n{head}"
        f"{PROOF}\n{proof.rstrip()}\n"
        f"{END}{b.key}\n"
    )


def decl(b: Block) -> str:
    return f"{b.namespace}.{b.key}"


# ---- entries, for the validator and the bundle ----------------------------------------------


def map_term(map_id: str, a: str, b: str) -> str:
    """The homomorphism of the atlas map `map_id` from cell `a` to cell `b`, a real definition
    (`stabClassical` of `AtlasOfSpheres/TauCeti.lean`; `motivicStab` of
    `AtlasOfSpheres/Core.lean` out of the abelian level of a motivic sphere; `c2StableFixedPoints`
    of `AtlasOfSpheres/EquivariantFixedPoints.lean`; the completion
    and the realizations of `AtlasOfSpheres/Core.lean`). A rule of a map without one gets no statement."""
    if map_id == "stab_classical":
        src = re.fullmatch(r"Additive \(SpherePi (\S+) (\S+)\)", a)
        dst = re.fullmatch(r"StableStem (.+)", b)
        if src is None or dst is None:
            raise ValueError(
                f"stab_classical between unexpected cells: {a!r} → {b!r}"
            )
        return f"stabClassical {src[1]} {src[2]} ({dst[1].strip('()')})"
    if map_id == "stab_motivic":
        # the real stabilization (MotivicStabilization.lean) of the sheaves of abelian groups, into
        # `StablePi k s w` with s = a - p, w = b - q; its four hypotheses follow from the statement's.
        # The group level (a = b + 1) has no map into the abelian sheaf yet.
        src = re.fullmatch(
            r"\(UnstablePi (\S+) \(MotSphere \S+ (\S+) (\S+)\) (\S+) (\S+)\)\.sections",
            a,
        )
        dst = re.fullmatch(r"\(StablePi \S+ (.+)\)\.sections", b)
        if src is not None and dst is not None:
            return (
                f"motivicStab {' '.join(src.groups())} {dst[1]}"
                " (by omega) (by omega) (by omega) (by omega)"
            )
    if map_id == "fixed_points_c2_stable":
        # the real fixed-point map (EquivariantFixedPoints.lean), `C2StablePi s w →+ StableStem (s - w)`;
        # a target written otherwise is reached by the cast of stems
        arg = r"(\([^()]*\)|\S+)"
        src = re.fullmatch(rf"C2StablePi {arg} {arg}", a)
        dst = re.fullmatch(r"StableStem (.+)", b)
        if src is None or dst is None:
            raise ValueError(
                f"fixed_points_c2_stable between unexpected cells: {a!r} → {b!r}"
            )
        f = f"c2StableFixedPoints {src[1]} {src[2]}"
        if dst[1] == f"({src[1]} - {src[2]})":
            return f
        return f"(StableStem.castHom (k' := {dst[1]}) (by omega)).comp ({f})"
    if map_id == "completion":
        # the real map into the Bousfield–Kan completion (BousfieldKan.lean)
        src = re.fullmatch(r"Additive \(SpherePi (\S+) (\S+)\)", a)
        dst = re.fullmatch(r"EtalePi (\S+) (\S+) (\S+)", b)
        if src is None or dst is None or src.groups() != dst.groups()[1:]:
            raise ValueError(
                f"completion between unexpected cells: {a!r} → {b!r}"
            )
        return f"etaleCompletion {' '.join(dst.groups())}"
    if map_id in ("complex_unstable", "real_unstable"):
        # the real realizations (RealizationMaps.lean); their hypotheses follow from the statement's
        src = re.fullmatch(
            r"\(UnstablePi(Grp)? (ℂ|ℝ) \(MotSphere \S+ (\S+) (\S+)\) (\S+) (\S+)\)\.sections",
            a,
        )
        arg = r"(\(.+\)|\S+)"
        dst = re.fullmatch(rf"Additive \(SpherePi {arg} {arg}\)", b)
        if src is not None and dst is not None:
            cell = " ".join(src.groups()[2:])
            if map_id == "real_unstable" and src[2] == "ℝ":
                if src[1]:
                    return (
                        f"motivicRealGrp {cell} {dst[1]} {dst[2]}"
                        " (by omega) (by omega) (by omega) (by omega)"
                    )
                return (
                    f"motivicReal {cell} {dst[1]} {dst[2]}"
                    " (by omega) (by omega) (by omega)"
                )
            if (
                map_id == "complex_unstable"
                and src[2] == "ℂ"
                and not src[1]
                and (dst[1], dst[2]) == (src[3], src[5])
            ):
                return f"motivicComplex {cell} (by omega) (by omega)"
    if map_id in ("complex_stable", "c2_stable_realization"):
        # the real stable realizations (StableRealization.lean, StableC2Realization.lean)
        arg = r"(\([^()]*\)|\S+)"
        src = re.fullmatch(rf"\(StablePi (ℂ|ℝ) {arg} {arg}\)\.sections", a)
        if src is not None:
            field, s, w = src.groups()
            if (map_id, field, b) == ("complex_stable", "ℂ", f"StableStem {s}"):
                return f"motivicComplexStable {s} {w}"
            if (map_id, field, b) == (
                "c2_stable_realization",
                "ℝ",
                f"C2StablePi {s} {w}",
            ):
                return f"motivicC2Stable {s} {w}"
    raise Unexpressible(
        f"the map {map_id} has no Lean definition between these cells", "map"
    )


def lean_entries(A: Atlas) -> list[dict[str, Any]]:
    """Entries whose Lean status is tracked in the data (stub, partial, proved)."""
    return [
        e
        for e in A.entries.values()
        if (e.get("lean") or {}).get("status", "none") != "none"
    ]


def entry_blocks(dom: Domain, plain: Mapping[str, Any]) -> dict[str, Block]:
    bs, _ = blocks(dom, plain)
    return {b.entry: b for b in bs if b.entry}
