"""Findings with stable codes. Every code here has a mutation test in tests/test_codes.py."""

from __future__ import annotations

from collections.abc import Iterator
from dataclasses import dataclass
from typing import Any

# Where in the data a finding points: keys and list indices from the top.
Path = tuple[str | int, ...]

CODES: dict[str, str] = {
    "E001": "schema violation",
    "E002": "YAML could not be parsed",
    "E010": "unknown base",
    "E011": "unknown requirement",
    "E012": "unknown technique",
    "E013": "unknown technique category",
    "E014": "unknown reference",
    "E015": "unknown map",
    "E016": "unknown sheaf",
    "E017": "unknown entry id (in `conditional_on`: an entry or an effort, SPEC §13.27)",
    "E018": "unknown family, rule or table id",
    "E020": "duplicate id",
    "E021": "dependency cycle",
    "E022": "base specialization unknown or cyclic",
    "E023": "unknown atlas",
    "E024": "base not used by that atlas",
    "E025": "index names do not fit the atlas kind",
    "E026": "map between these atlas kinds is not defined",
    "E030": "indices outside the valid range of the atlas kind",
    "E031": "group_kind incompatible with a - b",
    "E032": "cell outside the display window",
    "E033": "level not available in this atlas",
    "E034": "localization misplaced (completion not at a prime, primes inverted not distinct primes in increasing order, on item and base, a base specializing another localization, or a base characteristic neither 0 nor a prime)",
    "E035": "p-adic integers Z_p in a value of an item not completed at p",
    "E036": "rationals Q in a value of an item not rationalized",
    "E037": "a rationalized value with a summand Z, Z/n or Z_p",
    "E038": "completion at η misplaced (eta on an atlas that is not motivic)",
    "W039": "completion at ℓ and η on a base where it is the ℓ-completion (Hu–Kriz–Ormsby): write the ℓ-completion",
    "E040": "status 'conditional' iff conditional_on is non-empty",
    "E041": "proved statement without a located citation",
    "E042": "value '?' only for open_unknown",
    "W043": "an announced value differs from another value on the same cell",
    "E044": "open_unknown entry claims an isomorphism",
    "E045": "checked verification needs by and date",
    "E046": "technique summary or note too long, quoting at length, or citing without a locator; an erratum quoting at length",
    "E047": "a value with primes inverted (SPEC §13.41) that has torsion of order divisible by one of them",
    "W049": "a value on a localized base differs from the integral value of its cell, localized (SPEC §13.41)",
    "E048": "erratum inconsistent: a disagreement with fewer than two sources, resolved without `by` or `basis`, or a resolved misprint not settled by its own source",
    "E050": "expression error",
    "E053": "symbol pattern invalid (slots #0, #1, ... in plain and LaTeX)",
    "E056": "a value with a free, p-adic or rational summand where an exponent rule with an unnamed bound says the groups are torsion",
    "E060": "two explicit values on the same cell",
    "E061": "explicit value or family contradicts a vanishing rule",
    "E062": "explicit value or family contradicts a family on zero-ness",
    "W063": "explicit value differs from the family value on the same cell",
    "E064": "base does not satisfy the requirements",
    "W052": "family or rule produces no cell in the display window",
    "W065": "cells joined by a proved isomorphism hold different values, a cell differs from the direct sum of its summands, or a base rule's value differs from the target base's own",
    "W066": "values cannot be compared (they differ only in named groups or extensions)",
    "W067": "value is not a term (kept as free text; no comparison, no Lean)",
    "W068": "localized value differs from the localized value of another item on the same cell",
    "E069": "value has a p-primary summand of larger order than an exponent rule allows",
    "E070": "Lean declaration name does not match the entry id",
    "E071": "Lean stub requested but the statement is not expressible",
    "E072": "Lean fields set while lean.status is none",
    "E080": "map not applicable at that base",
    "E081": "map rule or implication localization misplaced (an inversion, on a property that carries no value, or beside a qualifier)",
    "E083": "implication uses a map that does not start at the entry's atlas",
    "E084": "map rule property `completion` on a map that is not an ℓ-completion",
    "E085": "map rule contradicts its cells: nonzero where a group is 0 or the map is zero, an image in n·B of a map onto B, or a one-to-one or surjective map where the groups allow none",
    "E088": "a citation both `transcribed_from` and `second_hand`",
    "E089": "citation_checked resting on second-hand citations only",
    "E090": "an effort or formalization target names an unknown atlas item",
    "E091": "a citation of a reference marked `not_seen` that is not `second_hand`",
    "E094": "an open value bounded `nonzero` where a value or a vanishing rule says 0",
    "E093": "an item conditional on an effort not yet in mathlib or complete is not `unverified` (SPEC §13.27)",
    "E095": "base rule ill-formed (from_base on a rule of another kind or missing, neither a completion nor integral values that a source gives, not at sections level, or carrying a base to itself)",
    "E096": "exact sequence contradicted by its groups: rank, order, exponent or number of generators (SPEC §13.33)",
    "E097": "exact sequence ill-formed (its three groups over different bases, or a shift of an unknown parameter)",
    "E098": "the orders of an element table's basis of a cell do not give the cell's value (SPEC §13.39)",
    "E099": "an element's detecting class is not in its Ext table at the element's stem and filtration",
    "E100": "a relation names an element that no element table of its atlas has",
    "E101": "a relation's degrees do not add up, or a product's filtration is below that of its factors",
    "E102": "one element name for two cells of an atlas",
    "E103": "a stable stem whose 2-primary part is larger than the Ext table allows (SPEC §13.38)",
    "E104": "the order of a cell's p-primary torsion (`bounds.order`) ill-formed, or not allowed by a value or another bound of the cell (SPEC §2.3.2)",
    "E105": "a real form whose numbers do not fit: the dimensions of the group, of K and of the Euclidean factor, or the index in its name (SPEC §13.59)",
    "E106": "an element of a group that its table says it leaves out (`left_out`, SPEC §13.53)",
    "W086": "map rule `image_in` on a target that is known and is not ℤ",
    "W087": "the history of a problem is not in the order of time",
    "W092": "mathematics outside $…$ in a title (shows as raw TeX where titles are typeset)",
}


@dataclass(frozen=True)
class Finding:
    code: str
    message: str
    path: Path = ()

    @property
    def severity(self) -> str:
        return "warning" if self.code.startswith("W") else "error"


# What a check yields, in the order of the data.
Findings = Iterator[Finding]

ITEM_LISTS = ("entries", "tables", "families", "rules")


def items(d: dict[str, Any], key: str) -> Iterator[tuple[int, dict[str, Any]]]:
    """The mappings in the list `d[key]`, each with its index there (for a finding's path)."""
    for i, it in enumerate(d.get(key) or []):
        if isinstance(it, dict):
            yield i, it
