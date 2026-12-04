"""Findings with stable codes. Every code here has a failing fixture in tests/fixtures/bad/."""
from __future__ import annotations

from dataclasses import dataclass, field

CODES: dict[str, str] = {
    "E001": "schema violation",
    "E002": "YAML could not be parsed",
    "E010": "unknown base",
    "E011": "unknown requirement",
    "E012": "unknown technique",
    "E013": "unknown technique category",
    "E014": "unknown reference",
    "E015": "unknown realization",
    "E016": "unknown sheaf",
    "E017": "unknown entry id",
    "E018": "unknown family or rule id",
    "E019": "unknown external target",
    "E020": "duplicate id",
    "E021": "dependency cycle",
    "E022": "base specialization unknown or cyclic",
    "E030": "unstable index violation (need p >= q >= 0 and a >= b >= 0)",
    "E031": "group_kind incompatible with a - b",
    "E032": "entry outside the display window",
    "E040": "status 'conditional' iff conditional_on is non-empty",
    "E041": "proved statement without a located citation",
    "E042": "value '?' only for open_unknown",
    "E044": "open_unknown entry claims an isomorphism",
    "E045": "checked verification needs by and date",
    "E050": "expression error",
    "E060": "two entries on the same cell",
    "E061": "entry contradicts a vanishing rule",
    "E062": "entry contradicts a family on zero-ness",
    "W063": "entry value differs from the family value on the same cell",
    "E064": "base does not satisfy the requirements",
    "W052": "family or rule produces no cell in the display window",
    "E070": "Lean declaration name does not match the entry id",
    "E071": "Lean stub requested but the statement is not expressible",
    "E072": "Lean fields set while lean.status is none",
    "E080": "realization not applicable at that base",
    "E081": "implication target does not match the computed target",
}


@dataclass(frozen=True)
class Finding:
    code: str
    message: str
    path: tuple = field(default=())

    @property
    def severity(self) -> str:
        return "warning" if self.code.startswith("W") else "error"
