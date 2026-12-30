"""The values the engine derives, as data that Lean checks (SPEC §8.5, research/derivation-certificates.md).

    uv run python scripts/derivation_certificates.py            # compares the certificate in lean/ with the data
    uv run python scripts/derivation_certificates.py --write    # writes it
    uv run python scripts/derivation_certificates.py --counts   # which kinds of derivation there are, and how much rests on each

Two kinds have certificates. The isomorphism rule `classical_hopf_iso`, π_i(S²) ≅ π_i(S³) for i ≥ 3; and, for the
items of `BATCH`, the values of a family or of a vanishing rule over the classical spheres: one lemma for each
value, the statement of the item at its numbers. The program
reads the engine's candidates, not the rule: what it writes is what the atlas derived, and Lean finds out whether the rule
gives it. The check and its proof are in lean/AtlasOfSpheres/Theory/Derivations/IsomorphismRule.lean.

An open value ("?", perhaps with bounds) that is carried has no certificate: it says nothing that `Value` can hold."""

from __future__ import annotations

import argparse
import itertools
import re
import sys
import textwrap
from collections import Counter
from collections.abc import Callable, Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas import domain, lean
from atlas import terms as T
from atlas.candidates import Candidate, valueless
from atlas.engine import Engine
from atlas.expr import compile_expr
from atlas.kinds import INFTY
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parents[1]
ATLAS = ROOT / "data" / "atlas.yaml"
OUT = ROOT / "lean/AtlasOfSpheres/Derived/HopfIsomorphism.lean"
RULE = "classical_hopf_iso"
WIDTH = 100
VALUES = ROOT / "lean/AtlasOfSpheres/Derived/ClassicalValues.lean"
# the items whose values have a lemma, all proved in Lean: the families and the vanishing rule over the classical
# spheres that are (research/derivation-certificates.md §4)
BATCH = (
    "classical_degree",
    "classical_vanishing",
    "pi_i_s1_vanishing",
    "serre_stem_1",
    "serre_stem_2",
)


SHEAVES = ROOT / "lean/AtlasOfSpheres/Derived/MotivicVanishing.lean"
# the proved families of vanishing homotopy sheaves of motivic spheres, each with the statement it makes
# (`SheafForm` in Lean): research/derivation-certificates.md §4
SHEAF_BATCH = {
    "gm_discrete_vanishing": "group",
    "gm_higher_contractions": "set",
    "gm_smash_discrete_vanishing": "group",
    "gm_smash_higher_contractions": "set",
    "simplicial_circle_contracted": "group",
    "simplicial_circle_higher_vanishing": "abelian",
    "simplicial_sphere_contracted": "abelian",
}


# the tactic that the generated files share
AT_NUMBERS = """/-- Prove a claim from a statement of the atlas at given numbers: its hypotheses (the region, the
indices, and that the degree is not $`0`) are decided. -/
local macro "at_numbers" t:term : tactic =>
  `(tactic| (apply +allowSynthFailures $t:term <;> first | decide | exact ⟨by decide⟩))"""


# ---- the certificate ---------------------------------------------------------------------------


@dataclass(frozen=True)
class Claim:
    """π_i(S^n) is `value`, a term; `Claim` in Lean."""

    n: int
    i: int
    value: T.Term


@dataclass(frozen=True)
class Cited:
    """A claim that an item of the atlas makes: `proof` is the Lean term that proves it from the item's statement."""

    claim: Claim
    item: str
    proof: str


@dataclass(frozen=True)
class Step:
    premise: int  # the number of the cited claim
    conclusion: Claim


@dataclass(frozen=True)
class Certificate:
    first: int
    second: int
    least: int
    cited: tuple[Cited, ...]
    steps: tuple[Step, ...]


def certificate(E: Engine) -> Certificate:
    """What the engine derived by the rule: the claims it started from, each once, and a step for every value."""
    r = E.dom.rules[RULE]
    first, second = (x["n"] for x in r.between)
    cands = E.base_candidates()
    given = {
        (c.origin_id, c.target["n"], c.source["i"]): c
        for c in cands
        if c.atlas == r.atlas and c.origin in ("table", "family", "entry")
    }
    derived = sorted(
        (c for c in cands if c.origin_id == RULE and not valueless(c)),
        key=lambda c: (c.target["n"], c.source["i"], str(c.via)),
    )
    cited: dict[tuple[str, int, int], Cited] = {}
    pairs = []
    for c in derived:
        n, i = c.target["n"], c.source["i"]
        at = (str(c.via), first + second - n, i)
        if at not in cited:
            cited[at] = Cited(claim(E, given[at]), at[0], proof(E, given[at]))
        pairs.append((at, claim(E, c)))
    number = {at: k for k, at in enumerate(cited)}
    return Certificate(
        first,
        second,
        least(r.where),
        tuple(cited.values()),
        tuple(Step(number[at], c) for at, c in pairs),
    )


def least(where: str) -> int:
    """The least degree of a rule whose region is `i >= least`; any other region has no certificate yet."""
    holds = compile_expr(where, {"i"})
    region = [i for i in range(200) if holds({"i": i})]
    if not region or region != list(range(region[0], 200)):
        raise ValueError(f"the region {where!r} is not of the form i >= c")
    return region[0]


def claim(E: Engine, c: Candidate) -> Claim:
    if c.localization:
        raise ValueError(f"{c.origin_id}: a localized value")
    term = E.plain_term(c.plain)
    if term is None:
        raise ValueError(f"{c.origin_id}: {c.plain!r} is not a term")
    return Claim(c.target["n"], c.source["i"], term)


def proof(E: Engine, c: Candidate) -> str:
    """The Lean term that proves a cited claim from the statement of its item."""
    if c.origin == "table":
        name = f"{c.origin_id}.{lean.cell_name(c.target, c.source)}"
        return f"⟨inferInstance, {name}⟩"
    if c.origin in ("family", "rule_vanishing"):
        # a family's statement takes its parameters, a rule's the indices of the cell
        numbers = (
            parameters(E.dom.families[c.origin_id], c)
            if c.origin == "family"
            else (*c.target.values(), *c.source.values())
        )
        args = [f"({v})" if v < 0 else str(v) for v in numbers]
        return f"⟨inferInstance, by at_numbers {c.origin_id} {' '.join(args)}⟩"
    raise ValueError(f"{c.origin_id}: no citation for a value of {c.origin}")


def parameters(f: domain.Family, c: Candidate) -> tuple[int, ...]:
    """The parameters at which the family gives the candidate's cell: the first in the order the engine tries them."""
    names = set(f.params)
    where = compile_expr(f.where, names)
    cell = {**c.target, **c.source}
    indices = {
        k: compile_expr(v, names) for k, v in {**f.target, **f.source}.items()
    }
    box = range(-max(cell.values()), max(cell.values()) + 1)
    # a parameter that is itself an index of the cell is read off it; only the others are searched
    given = {
        v: cell[k] for k, v in {**f.target, **f.source}.items() if v in names
    }
    ranges = [[given[x]] if x in given else box for x in f.params]
    for values in itertools.product(*ranges):
        env = dict(zip(f.params, values, strict=True))
        if where(env) and all(fn(env) == cell[k] for k, fn in indices.items()):
            return values
    raise ValueError(f"{f.id}: no parameters for {cell}")


def values(E: Engine) -> tuple[Cited, ...]:
    """The values of the items of `BATCH`, each with the Lean term that proves it; by sphere and degree."""
    found = {
        (c.target["n"], c.source["i"]): Cited(
            claim(E, c), c.origin_id, proof(E, c)
        )
        for c in E.base_candidates()
        # π_0 is not a group: the statements exclude it
        if c.origin_id in BATCH and c.source["i"] and not valueless(c)
    }
    return tuple(found[at] for at in sorted(found))


@dataclass(frozen=True)
class Vanishing:
    """π_{b+d,b}(S^{p,q}) = 0; `SheafClaim` in Lean, and the Lean term that proves it from the family."""

    p: int
    q: int
    d: int
    b: int
    form: str
    item: str
    proof: str


def vanishing(E: Engine) -> tuple[Vanishing, ...]:
    """The vanishing sheaves of the families of `SHEAF_BATCH`, by sphere, weight and degree."""
    found: dict[tuple[int, int, int, int], Vanishing] = {}
    for c in E.base_candidates():
        if c.origin_id not in SHEAF_BATCH or valueless(c):
            continue
        if c.plain != "0" or c.level != "sheaf" or c.localization:
            raise ValueError(
                f"{c.origin_id}: {c.plain!r} is not a vanishing sheaf"
            )
        p, q = c.target["p"], c.target["q"]
        a, b = c.source["a"], c.source["b"]
        args = " ".join(
            str(v) if v >= 0 else f"({v})"
            for v in parameters(E.dom.families[c.origin_id], c)
        )
        term = f"⟨by decide, fun k _ _ ↦ by at_numbers {c.origin_id} k {args}⟩"
        found[p, q, b, a - b] = Vanishing(
            p, q, a - b, b, SHEAF_BATCH[c.origin_id], c.origin_id, term
        )
    return tuple(found[at] for at in sorted(found))


# ---- single cells over C_2 and of other groups ----------------------------------------------------


@dataclass(frozen=True)
class Lemma:
    """A generated lemma: its name, the claim it proves and the proof."""

    name: str
    claim: str
    proof: str
    item: str


@dataclass(frozen=True)
class Family:
    """A generated file of single cells: its items, what it imports, and how a candidate becomes a lemma."""

    path: Path
    items: tuple[str, ...]
    imports: tuple[str, ...]
    namespace: str
    opens: str
    title: str
    text: str
    lemma: Callable[[Engine, Candidate, str], Lemma]


def _numbers(E: Engine, c: Candidate) -> str:
    """The arguments of the item's Lean statement at the candidate's cell."""
    if c.origin == "family":
        numbers = parameters(E.dom.families[c.origin_id], c)
    else:
        numbers = (*c.target.values(), *c.source.values())
    return " ".join(str(v) if v >= 0 else f"({v})" for v in numbers)


def _zero(c: Candidate) -> None:
    if c.plain != "0":
        raise ValueError(f"{c.origin_id}: {c.plain!r} is not 0")


def _one_element(E: Engine, c: Candidate, at: str) -> Lemma:
    _zero(c)
    a, b = c.source["a"], c.source["b"]
    by = f"by at_numbers {c.origin_id} {at}"
    if "n" in c.target:
        group = {"c2_su": "SU", "c2_sp": "Sp"}[c.atlas]
        n = c.target["n"]
        return Lemma(
            f"{group.lower()}{n}_a{a}_b{b}",
            f"{group}OneElement {n} {a} {b}",
            f"⟨by decide, {by}⟩",
            c.origin_id,
        )
    p, q = c.target["p"], c.target["q"]
    return Lemma(
        f"s{p}_{q}_a{a}_b{b}",
        f"C2OneElement {p} {q} {a} {b}",
        f"⟨by decide, by decide, {by}⟩",
        c.origin_id,
    )


def _value(E: Engine, c: Candidate) -> str:
    term = E.plain_term(c.plain)
    if term is None:
        raise ValueError(f"{c.origin_id}: {c.plain!r} is not a term")
    v = lean_value(term)
    return f"({v})" if " " in v else v


def _nonzero(E: Engine, c: Candidate, at: str) -> Lemma:
    by = f"by at_numbers {c.origin_id} {at}"
    if c.atlas == "classical_so":
        n, i = c.target["n"], c.source["i"]
        claim = f"SOHasValue {n} {i} {_value(E, c)}"
        return Lemma(
            f"so{n}_i{i}", claim, f"⟨inferInstance, {by}⟩", c.origin_id
        )
    a, b = c.source["a"], c.source["b"]
    if "n" in c.target:
        group = {"c2_su": "SU", "c2_sp": "Sp"}[c.atlas]
        n = c.target["n"]
        return Lemma(
            f"{group.lower()}{n}_a{a}_b{b}",
            f"{group}HasValue {n} {a} {b} {_value(E, c)}",
            f"⟨by decide, inferInstance, {by}⟩",
            c.origin_id,
        )
    p, q = c.target["p"], c.target["q"]
    name = f"s{p}_{q}_a{a}_b{b}"
    symbol = re.fullmatch(r"pi_(\d+)\(S\^(\d+)\)", c.plain)
    if symbol:
        # the value is named: it must be π_a(S^p) of this very cell
        if (int(symbol[1]), int(symbol[2]), q, b) != (a, p, 0, 2):
            raise ValueError(f"{c.origin_id}: {c.plain!r} at {name}")
        return Lemma(
            name,
            f"C2IsSphereGroup {p} {a}",
            f"⟨by decide, inferInstance, inferInstance, {by}⟩",
            c.origin_id,
        )
    return Lemma(
        name,
        f"C2HasValue {p} {q} {a} {b} {_value(E, c)}",
        f"⟨by decide, by decide, inferInstance, {by}⟩",
        c.origin_id,
    )


def _zero_group(E: Engine, c: Candidate, at: str) -> Lemma:
    _zero(c)
    by = f"by at_numbers {c.origin_id} {at}"
    if c.atlas == "classical_so":
        n, i = c.target["n"], c.source["i"]
        return Lemma(
            f"so{n}_i{i}",
            f"SOZero {n} {i}",
            f"⟨inferInstance, {by}⟩",
            c.origin_id,
        )
    # the stems: integers, negative ones among them
    numbers = list(c.source.values())
    args = " ".join(str(v) if v >= 0 else f"({v})" for v in numbers)
    text = "_".join(
        f"{k}{v}" if v >= 0 else f"{k}m{-v}" for k, v in c.source.items()
    )
    if c.atlas == "c2_stable":
        return Lemma(f"c2_{text}", f"C2StableZero {args}", by, c.origin_id)
    return Lemma(f"stem_{text}", f"StableZero {args}", by, c.origin_id)


FAMILIES = (
    Family(
        ROOT / "lean/AtlasOfSpheres/Derived/OneElement.lean",
        (
            "c2_trivial_target_sign_row",
            "c2_unstable_sign_target_vanishing",
            "c2_unstable_vanishing",
            "c2sp_connected",
            "c2su_connected",
        ),
        (
            "C2SU.Families",
            "C2Sp.Families",
            "C2Unstable.Rules",
            "Theory.Derivations.OneElement",
        ),
        "OneElement",
        "C2Unstable C2SU C2Sp",
        "$`C_2`-equivariant homotopy sets with one element",
        "`s2_1_a2_b2` is $`\\pi^{C_2}_{2,2}(S^{2,1})`, `su3_a1_b1` is $`\\pi^{C_2}_{1,1}(\\operatorname{SU}(3))`",
        _one_element,
    ),
    Family(
        ROOT / "lean/AtlasOfSpheres/Derived/NonzeroValues.lean",
        (
            "c2_equivariant_degree",
            "c2_sign_suspended_self_maps",
            "c2_trivial_target_two_sign_row",
            "c2sp_pi1",
            "c2su_pi1",
            "so2_circle",
        ),
        (
            "C2SU.Families",
            "C2Sp.Families",
            "C2Unstable.Families",
            "ClassicalSO.Families",
            "Theory.Derivations.NonzeroValues",
        ),
        "NonzeroValues",
        "C2Unstable C2SU C2Sp ClassicalSO",
        "nonzero groups over $`C_2`, and of $`\\operatorname{SO}(2)`",
        "`s4_2_a4_b2` is $`\\pi^{C_2}_{4,2}(S^{4,2})`, `so2_i1` is $`\\pi_1(\\operatorname{SO}(2))`",
        _nonzero,
    ),
    Family(
        ROOT / "lean/AtlasOfSpheres/Derived/ZeroGroups.lean",
        (
            "c2_stable_negative_vanishing",
            "classical_stable_vanishing",
            "so2_circle_zero",
        ),
        (
            "C2Stable.Rules",
            "ClassicalSO.Rules",
            "ClassicalStable.Rules",
            "Theory.Derivations.ZeroGroups",
        ),
        "ZeroGroups",
        "C2Stable ClassicalSO ClassicalStable",
        "stems and groups of $`\\operatorname{SO}(2)` that are zero",
        "`c2_sm12_wm9` is $`\\pi^{C_2}_{-12,-9} = 0`, `so2_i2` is $`\\pi_2(\\operatorname{SO}(2)) = 0`",
        _zero_group,
    ),
)


def lemmas(E: Engine, f: Family) -> tuple[Lemma, ...]:
    """The lemmas of one generated file, one for each cell, by name."""
    found: dict[str, Lemma] = {}
    for c in E.base_candidates():
        if c.origin_id not in f.items or valueless(c):
            continue
        # n = INFTY is the stable group, which the statements do not speak of (Lean has no SU(∞) here)
        if c.target.get("n") == INFTY:
            continue
        if c.localization:
            raise ValueError(f"{c.origin_id}: a localized value")
        x = f.lemma(E, c, _numbers(E, c))
        if found.setdefault(x.name, x).claim != x.claim:
            raise ValueError(f"two claims named {x.name}")
    return tuple(found[k] for k in sorted(found, key=_natural))


def _natural(name: str) -> list[Any]:
    return [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", name)]


# ---- in Lean -----------------------------------------------------------------------------------


def lean_value(t: T.Term) -> str:
    """The term as a `Value`. Sums and powers become pairs nested to the right, as `lean_terms.group` writes the group."""
    match t:
        case T.Zero() | T.Pow(k=0):
            return ".zero"
        case T.Int():
            return ".int"
        case T.Quot(T.Int(), n) if isinstance(n, int):
            return f".mod {n}"
        case T.Sum(parts):
            return _nested([lean_value(p) for p in parts])
        case T.Pow(base, k) if isinstance(k, int):
            return _nested([lean_value(base)] * k)
    raise ValueError(f"{t} is not a finitely generated group written out")


def _nested(parts: list[str]) -> str:
    out = parts[-1]
    for p in reversed(parts[:-1]):
        out = f".sum {_arg(p)} {_arg(out)}"
    return out


def _arg(s: str) -> str:
    return f"({s})" if " " in s else s


def lean_claim(c: Claim) -> str:
    return f"{c.n}, {c.i}, {lean_value(c.value)}"


def _rows(rows: list[str]) -> str:
    lines = []
    for k, row in enumerate(rows):
        start = "  [" if k == 0 else "   "
        end = "]" if k == len(rows) - 1 else ","
        lines += textwrap.wrap(
            start + row + end,
            WIDTH,
            subsequent_indent="      ",
            drop_whitespace=True,
        )
    return "\n".join(lines)


HEAD = """import AtlasOfSpheres.ClassicalUnstable.Families
import AtlasOfSpheres.ClassicalUnstable.Rules
import AtlasOfSpheres.ClassicalUnstable.Tables
import AtlasOfSpheres.Theory.Derivations.IsomorphismRule

/-!
# Derived values: the homotopy groups of $`S^2` and $`S^3`

*Generated by `scripts/derivation_certificates.py` from what the engine derived; do not edit.*

The Hopf fibration gives $`\\pi_i(S^2) \\cong \\pi_i(S^3)` for $`i \\geq 3`: the rule
`classical_hopf_iso` of the atlas, which is proved. The atlas carries every cited value along it,
both ways. These are the {steps} values that it derived so, each from one of {cited} cited claims.

* `check_steps`: the certificate passes the check.
* `holds_of_cited`: *if the cited claims hold, all derived values hold.* It rests on no `sorry`.
* `holds_cited`: the cited claims are what the statements of the atlas say. Most of these have no
  proof yet, so this theorem rests on their `sorry`, and so does `holds`.
-/

namespace AtlasOfSpheres.Derivation.HopfIsomorphism

open ClassicalUnstable

/-- The rule $`\\pi_i(S^{first}) \\cong \\pi_i(S^{second})` for $`i \\geq {least}`. -/
def rule : IsoRule := ⟨{first}, {second}, {least}⟩

/-- The rule holds: it is the statement `classical_hopf_iso` of the atlas. -/
theorem holds_rule : rule.Holds :=
  fun i hi h ↦ @classical_hopf_iso i (Int.ofNat_le.2 h) hi

{at_numbers}
"""


VALUES_HEAD = """import AtlasOfSpheres.ClassicalUnstable.Families
import AtlasOfSpheres.ClassicalUnstable.Rules
import AtlasOfSpheres.Theory.Derivations.IsomorphismRule

/-!
# Derived values: homotopy groups of spheres from families and vanishing rules

*Generated by `scripts/derivation_certificates.py` from what the engine derived; do not edit.*

The atlas shows these {count} groups because a statement about a whole family of spheres or a whole
region says so. Each lemma is that statement at its numbers: `n3_i4` is $`\\pi_4(S^3)`. The
statements used are proved, so no lemma rests on a `sorry`:
{items}.
-/

namespace AtlasOfSpheres.Derivation.ClassicalValues

open ClassicalUnstable

{at_numbers}
"""


SHEAVES_HEAD = """import AtlasOfSpheres.Theory.Derivations.SheafVanishing
import AtlasOfSpheres.Unstable.Families

/-!
# Derived values: vanishing homotopy sheaves of motivic spheres

*Generated by `scripts/derivation_certificates.py` from what the engine derived; do not edit.*

The atlas shows these {count} values $`0` because a statement about a whole family of motivic
spheres says so. Each lemma is that statement at its numbers, over every perfect field:
`s2_2_d1_b0` is $`\\boldsymbol{\\pi}_{1,0}(S^{2,2}) = 0`. All statements used are proved, so
no lemma rests on a `sorry`:
{items}.
-/

namespace AtlasOfSpheres.Derivation.MotivicVanishing

open Unstable

universe u

{at_numbers}
"""


def render_vanishing(found: tuple[Vanishing, ...]) -> str:
    """The Lean file with one lemma for each vanishing sheaf."""
    head = SHEAVES_HEAD.replace("\\\\", "\\")
    for k, v in (
        ("count", str(len(found))),
        (
            "items",
            ",\n".join(f"`{x}`" for x in sorted({f.item for f in found})),
        ),
        ("at_numbers", AT_NUMBERS),
    ):
        head = head.replace(f"{{{k}}}", v)
    body = "".join(
        f"\nlemma s{x.p}_{x.q}_d{x.d}_b{x.b} : "
        f"SheafClaim.Holds.{{u}} ⟨{x.p}, {x.q}, {x.d}, {x.b}, .{x.form}⟩ :=\n  {x.proof}\n"
        for x in found
    )
    return f"{head}{body}\nend AtlasOfSpheres.Derivation.MotivicVanishing\n"


def _lemma(x: Lemma) -> str:
    head = f"\nlemma {x.name} : {x.claim} :="
    if x.proof.startswith("by "):
        return f"{head} by\n  {x.proof[3:]}\n"
    return f"{head}\n  {x.proof}\n"


def render_family(f: Family, found: tuple[Lemma, ...]) -> str:
    """The Lean file of one `Family`."""
    imports = "".join(f"import AtlasOfSpheres.{m}\n" for m in f.imports)
    items = ",\n".join(f"`{x}`" for x in sorted({x.item for x in found}))
    body = "".join(_lemma(x) for x in found)
    about = textwrap.fill(
        f"Each lemma is a statement of the atlas at its numbers, about {len(found)} cells on which the atlas shows what "
        f"that statement says: {f.text}. All statements used are proved, so no lemma rests on a `sorry`:",
        WIDTH,
        break_long_words=False,
        break_on_hyphens=False,
    )
    return f"""{imports}
/-!
# Derived values: {f.title}

*Generated by `scripts/derivation_certificates.py` from what the engine derived; do not edit.*

{about}
{items}.
-/

namespace AtlasOfSpheres.Derivation.{f.namespace}

open {f.opens}

{AT_NUMBERS}
{body}
end AtlasOfSpheres.Derivation.{f.namespace}
"""


def render_values(found: tuple[Cited, ...]) -> str:
    """The Lean file with one lemma for each value."""
    head = VALUES_HEAD.replace("\\\\", "\\")
    for k, v in (
        ("count", str(len(found))),
        (
            "items",
            ",\n".join(f"`{x}`" for x in sorted({f.item for f in found})),
        ),
        ("at_numbers", AT_NUMBERS),
    ):
        head = head.replace(f"{{{k}}}", v)
    body = "".join(
        f"\nlemma n{x.claim.n}_i{x.claim.i} : (⟨{lean_claim(x.claim)}⟩ : Claim).Holds :=\n"
        f"  {x.proof}\n"
        for x in found
    )
    return f"{head}{body}\nend AtlasOfSpheres.Derivation.ClassicalValues\n"


def render(c: Certificate) -> str:
    """The Lean file of a certificate."""
    head = HEAD.replace("\\\\", "\\")
    for k, v in (
        ("steps", len(c.steps)),
        ("cited", len(c.cited)),
        ("first", c.first),
        ("second", c.second),
        ("least", c.least),
        ("at_numbers", AT_NUMBERS),
    ):
        head = head.replace(f"{{{k}}}", str(v))
    cited = _rows([f"⟨{lean_claim(x.claim)}⟩" for x in c.cited])
    steps = _rows(
        [f"⟨{s.premise}, {lean_claim(s.conclusion)}⟩" for s in c.steps]
    )
    proofs = ",\n    ".join(x.proof for x in c.cited)
    return f"""{head}
/-- The cited claims: sphere, degree, group. -/
def cited : List Claim :=
{cited}

/-- The steps: the number of a cited claim, then the derived sphere, degree and group. -/
def steps : List Step :=
{steps}

/-- The certificate passes the check. -/
lemma check_steps : rule.check cited steps = true := by decide +kernel

/-- *If the cited claims hold, all derived values hold.* -/
theorem holds_of_cited (h : ∀ c ∈ cited, c.Holds) : ∀ s ∈ steps, s.conclusion.Holds :=
  IsoRule.holds_of_check holds_rule check_steps h

/-- The cited claims are statements of the atlas. This theorem adds no `sorry` to theirs. -/
theorem holds_cited : ∀ c ∈ cited, c.Holds := by
  simp only [cited, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨
    {proofs}⟩

/-- All derived values hold, by the statements of the atlas they are derived from. -/
theorem holds : ∀ s ∈ steps, s.conclusion.Holds :=
  holds_of_cited holds_cited

end AtlasOfSpheres.Derivation.HopfIsomorphism
"""


# ---- what there is to certify ------------------------------------------------------------------


def kind_of(E: Engine, c: Candidate) -> str:
    """The kind of derivation that ends in a candidate; `cited` for a value an entry or a table states."""
    if c.origin in ("entry", "table"):
        return "cited"
    if c.origin != "transport":
        return c.origin
    if c.origin_id in E.dom.sequences:
        return "exact_sequence"
    if c.origin_id in E.dom.rules:
        return "base_change"
    if (c.note or "").startswith("ℓ-completed"):
        return "completion"
    mr = E.dom.map_rules.get(c.origin_id)
    if mr and mr.localization:
        return "transport_localized"
    return "transport_sheaf" if c.level == "sheaf" else "transport"


def counts(
    E: Engine, stated: set[str], proved: set[str]
) -> list[dict[str, Any]]:
    """For every kind: its values (`values`); on how many cells one of them is shown, over some base (`cells`); for how
    many the last step is by an item, rule or map rule with a Lean statement (`stated`); how many are a group written
    out, not localized and not open (`integral`); and for how many of these the last step is proved in Lean (`proved`)."""
    cands = E.candidates()
    out: dict[str, Counter[str]] = {}
    cells: dict[str, set[Any]] = {}
    for c in cands:
        name = c.origin_id
        if c.origin == "table":
            name += "." + lean.cell_name(c.target, c.source)
        integral = not c.localization and "?" not in c.plain
        out.setdefault(kind_of(E, c), Counter()).update(
            values=1,
            stated=int(name in stated),
            integral=int(integral),
            proved=int(integral and name in proved),
        )
    for (atlas, key, _), slot in E.resolve(cands).items():
        for i in slot["pick"].values():
            k = kind_of(E, slot["cands"][i])
            cells.setdefault(k, set()).add((atlas, key))
    return [
        {"kind": k, "cells": len(cells.get(k, ())), **n}
        for k, n in sorted(out.items(), key=lambda x: -x[1]["values"])
    ]


def statements(dom: domain.Domain, plain: Mapping[str, Any]) -> set[str]:
    """The keys of all Lean statements: item ids, and `table.cell`."""
    return {b.key for b in lean.inventory(dom, plain)[0]}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument("--write", action="store_true", help="write the file")
    ap.add_argument("--counts", action="store_true", help="count the kinds")
    args = ap.parse_args(argv)
    plain = load_plain(ATLAS)
    dom = domain.build(plain)
    E = Engine(dom)
    if args.counts:
        proved = set((ROOT / "lean/proved.txt").read_text("utf-8").split())
        cols = ("values", "cells", "stated", "integral", "proved")
        print(f"{'kind':<20}" + "".join(f"{x:>10}" for x in cols))
        for r in counts(E, statements(dom, plain), proved):
            print(f"{r['kind']:<20}" + "".join(f"{r[x]:>10}" for x in cols))
        return 0
    stale = []
    for path, text in (
        (OUT, render(certificate(E))),
        (VALUES, render_values(values(E))),
        (SHEAVES, render_vanishing(vanishing(E))),
        *((f.path, render_family(f, lemmas(E, f))) for f in FAMILIES),
    ):
        if args.write:
            path.parent.mkdir(exist_ok=True)
            path.write_text(text, encoding="utf-8")
        elif not path.exists() or path.read_text(encoding="utf-8") != text:
            stale.append(str(path.relative_to(ROOT)))
    if stale:
        print(
            f"not what the data give: {', '.join(stale)}; run it with --write",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
