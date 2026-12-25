"""The bound the Ext tables put on the stable stems (SPEC §13.38): in a stem s > 0 the 2-primary part of a stable group has
at most 2^n elements, n the number of classes of the E_2 page there. Differentials only make it smaller, extensions do not
change the order. Convergence: to the 2-completed stems, classically as stated by
Guillou-Isaksen, arXiv 1501.02872v1, p. 1; over C Dugger-Isaksen, arXiv 0901.1632, Corollary 7.15."""

from __future__ import annotations

import csv
import gzip
import json
from functools import cache
from typing import Any

from . import terms as T
from .checks_cells import _explicit
from .checks_elements import EXT_DIR
from .compare import cell_resolver
from .expr import ExprError
from .findings import Finding, Findings, items
from .kinds import KINDS
from .model import Atlas

# Per kind of atlas: the base whose groups the table bounds, and the table.
TABLES = {
    "classical_stable": ("integral", "classical-2"),
    "motivic_stable": ("C", "motivic-c-2"),
}


@cache
def _table(name: str) -> dict[str, Any]:
    out: dict[str, Any] = json.loads(
        (EXT_DIR / f"{name}.json").read_text(encoding="utf-8")
    )
    return out


def classes_in(name: str, stem: int, weight: int | None = None) -> int | None:
    """How many classes the table `name` has in a stem (over C: in a stem and a weight, where a class of weight w0 lives
    in the weights w <= w0, and in w0 - k < w only if tau^k kills it). None where the table is not complete."""
    d = _table(name)
    if not 0 < stem <= d["complete_to_stem"]:
        return None
    rows = [r for r in d["rows"] if r[0] == stem]
    if weight is None:
        return len(rows)
    return sum(
        1
        for r in rows
        if weight <= r[2] and (r[3] is None or weight > r[2] - r[3])
    )


@cache
def _large() -> tuple[
    dict[int, int], int, dict[int, list[tuple[int, int | None]]]
]:
    """The large table: the classical classes left after d_2 by stem, from stem 91 on the bounds of `ext_bounds.py`; the last complete stem over C; over C the weights and
    the killing powers of tau by stem."""
    d = _table("large-2")
    text = gzip.decompress((EXT_DIR / d["table"]).read_bytes()).decode()
    over_c: dict[int, list[tuple[int, int | None]]] = {}
    for r in csv.DictReader(text.splitlines()):
        k = int(r["tau_torsion"]) if r["tau_torsion"] else None
        over_c.setdefault(int(r["stem"]), []).append((int(r["weight"]), k))
    return (
        {r[0]: r[2] for r in d["rows"]}
        | {r[0]: r[3] for r in _table("stem-bounds-2")["rows"]},
        d["complete_to_stem"]["C"],
        over_c,
    )


def large_bound(stem: int, weight: int | None = None) -> int | None:
    """The bound of the large table: classically the classes left after the known differentials, over C all classes in the weight."""
    e3, last, over_c = _large()
    if weight is None:
        return e3.get(stem)
    if not 0 < stem <= last:
        return None
    return sum(
        1
        for w, k in over_c.get(stem, [])
        if weight <= w and (k is None or weight > w - k)
    )


def two_length(nf: T.NF) -> int | None:
    """The length of the 2-primary part of a finite group; None for any other normal form."""
    if not nf.concrete or not nf.integral or nf.rank:
        return None
    return sum(q.bit_length() - 1 for q in nf.torsion if q & (q - 1) == 0)


def check_ext_bound(A: Atlas, d: dict[str, Any]) -> Findings:
    """E103: every value with a finite 2-primary part, integral or completed at 2, against the number of classes."""
    if not any(A.kind(a) in TABLES for a in A.atlases):
        return
    try:
        table = A.resolve(A.base_candidates())
    except (ExprError, KeyError):
        return  # reported by check_cells
    values = _explicit(A, d)
    for i, fam in items(d, "families"):
        try:
            values += [
                (c, ("families", i), fam) for c in A.family_candidates(fam)
            ]
        except (ExprError, KeyError):
            continue  # check_cells reports the expansion
    for c, P, it in values:
        kind = A.kind(c.atlas)
        if kind not in TABLES or c.term is None:
            continue
        base, _ = TABLES[kind]
        loc = A.localization(it)
        if base not in A.applicable_bases(it["base"], c.atlas) or not (
            not loc or (loc.get("kind") == "completion" and loc.get("at") == 2)
        ):
            continue
        at = KINDS[kind].coords(c.target, c.source)
        stem, weight = (at["k"], None) if "k" in at else (at["s"], at["w"])
        try:
            # a value over C is often written as a classical stem, pi^s_k: read as the group that cell holds
            size = two_length(
                T.normalize(c.term, A.voc, cell_resolver(A, table, base))
            )
        except (T.TermError, ExprError):
            continue  # check_terms reports it
        n = None if size is None else large_bound(stem, weight)
        if size is not None and n is not None and size > n:
            yield Finding(
                "E103",
                f"the 2-primary part has order 2^{size}, but the Ext table leaves {n} classes in stem {stem}"
                + ("" if weight is None else f", weight {weight}"),
                (*P, "value"),
            )
