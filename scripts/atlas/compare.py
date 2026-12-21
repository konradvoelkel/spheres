"""Comparing the values of two cells (SPEC §15.2, §13.11): as they stand, or after localizing."""

from __future__ import annotations

import re
from typing import Any

from . import terms as T
from .candidates import Candidate, Table, same_localization
from .coefficients import Char, characteristic, localize_nf
from .expr import ExprError
from .kinds import cell_key
from .model import Atlas


def cell_resolver(
    A: Atlas,
    table: Table,
    base: str,
    seen: list[tuple[T.Sym, dict[str, Any]]] | None = None,
) -> T.Resolver:
    """Resolve a cell symbol (`pi^s_k`, `stable pi_{a,b}`) to the value its cell holds, if known.

    A cell of an atlas over the same base is looked up over that base; an atlas without that
    base (the classical ones) over any of its bases. `seen`, if given, collects each symbol
    resolved with the value (`group_value`'s dict) it was resolved to."""

    def resolve(s: T.Sym) -> T.Term | None:
        sym = A.symbols.get(s.id) or {}
        cell = sym.get("cell")
        if not cell or cell.get("atlas") not in A.atlases:
            return None

        def fill(idx: dict[str, Any]) -> dict[str, int]:
            out: dict[str, int] = {}
            for k, v in idx.items():
                m = re.fullmatch(r"#(\d+)", str(v))
                if m:
                    i = int(m.group(1))
                    if i >= len(s.idx) or not isinstance(s.idx[i], int):
                        raise T.TermError(f"slot {v} of {s.id} is not a number")
                    out[k] = int(s.idx[i])
                else:
                    out[k] = int(v)
            return out

        aid = cell["atlas"]
        key = cell_key(
            fill(cell.get("target") or {}), fill(cell.get("source") or {})
        )
        bases = A.atlas_bases(aid)
        for b in [base] if base in bases else bases:
            gv = A.group_value(table, aid, key, b)
            if gv and not gv["cand"].localization:
                out = A.plain_term(str(gv["plain"]))
                if out is not None and seen is not None:
                    seen.append((s, gv))
                return out
        return None

    return resolve


def compare_values(
    A: Atlas,
    ta: T.Term | None,
    pa: str,
    tb: T.Term | None,
    pb: str,
    ra: T.Resolver | None = None,
    rb: T.Resolver | None = None,
) -> str:
    """'equal', 'different', 'incomparable' or 'open' (SPEC §15.2); free text compares as text."""
    if ta is None or tb is None:
        same = pa.replace(" ", "") == pb.replace(" ", "")
        return "equal" if same else "different"
    try:
        return T.compare(
            T.normalize(ta, A.voc, ra), T.normalize(tb, A.voc, rb or ra)
        )
    except T.TermError:
        return "incomparable"


def localized_differs(A: Atlas, ca: Candidate, cb: Candidate) -> bool:
    """W068: two candidates of one cell with different localizations differ after localizing.
    A completion is compared once; an inverted characteristic on every base the two share that
    fixes its characteristic (SPEC §13.15), so `Z/24` over a field of characteristic 2 differs
    from an inverted `Z/24`, and agrees with an inverted `Z/3`."""
    loc = ca.localization or cb.localization
    if not (
        loc
        and loc.get("kind") == "inversion"
        and loc.get("at") == "char"
        and not (ca.localization and cb.localization)
    ):
        return compare_localized(A, ca, cb) == "different"
    for b in sorted(set(ca.bases) & set(cb.bases)):
        ch = characteristic(A.bases.get(b) or {})
        if ch is None:
            continue
        how = compare_loc_terms(
            A,
            ca.term,
            ca.plain,
            ca.localization,
            cb.term,
            cb.plain,
            cb.localization,
            char=ch,
        )
        if how == "different":
            return True
    return False


def compare_localized(
    A: Atlas,
    ca: Candidate,
    cb: Candidate,
    ra: T.Resolver | None = None,
    rb: T.Resolver | None = None,
) -> str:
    """Two candidates of one cell, one of them (or both) localized (SPEC §13.11): the same
    localization compares directly; an integral value is completed at p before it is compared
    with a value completed at p. 'skip' where nothing can be said (different localizations, an
    inverted characteristic, free text, opaque summands)."""
    return compare_loc_terms(
        A,
        ca.term,
        ca.plain,
        ca.localization,
        cb.term,
        cb.plain,
        cb.localization,
        ra,
        rb,
    )


def compare_loc_terms(
    A: Atlas,
    ta: T.Term | None,
    pa: str,
    la: dict[str, Any] | None,
    tb: T.Term | None,
    pb: str,
    lb: dict[str, Any] | None,
    ra: T.Resolver | None = None,
    rb: T.Resolver | None = None,
    char: Char | None = None,
    at: dict[str, Any] | None = None,
) -> str:
    """As compare_localized; `char` is the characteristic of the base the two values meet on,
    for a value with the characteristic inverted (SPEC §13.15); without it that is skipped.
    With `at`, both values are first brought to that localization (a map rule that holds after
    completion, SPEC §13.19); without it, the integral one to the other's."""
    if at is None:
        if same_localization(la, lb):
            return compare_values(A, ta, pa, tb, pb, ra, rb)
        if la and lb:
            return "skip"
        to = la or lb
    else:
        to = at
        if same_localization(la, to) and same_localization(lb, to):
            return compare_values(A, ta, pa, tb, pb, ra, rb)
    if ta is None or tb is None:
        return "skip"
    try:
        a = localize_nf(T.normalize(ta, A.voc, ra), to, la, char)
        b = localize_nf(T.normalize(tb, A.voc, rb), to, lb, char)
    except (T.TermError, ExprError):
        return "skip"
    if a is None or b is None:
        return "skip"
    how = T.compare(a, b)
    return how if how in ("equal", "different", "open") else "skip"
