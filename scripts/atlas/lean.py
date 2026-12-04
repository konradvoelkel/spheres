"""Lean 4 stub rendering, shared by sync_lean_stubs.py and the browser bundle (SPEC §5).

Statements are stated against the opaque placeholders of lean/MotivicAtlas/Core.lean. The
generator owns the docstring and the statement of each marker block; everything after the
`-- ATLAS-PROOF` line belongs to humans and is never rewritten.
"""

from __future__ import annotations

import hashlib
import re
from typing import Any

from .model import Atlas

BEGIN = "-- ATLAS-STUB-BEGIN: "
PROOF = "-- ATLAS-PROOF (human-owned below this line)"
END = "-- ATLAS-STUB-END: "

# base id -> (field term, binders)
BASE_FIELD = {
    "perfect_field": ("k", "(k : Type*) [Field k] [PerfectField k]"),
    "char0_field": ("k", "(k : Type*) [Field k] [CharZero k]"),
    "number_field": ("k", "(k : Type*) [Field k] [NumberField k]"),
    "F_q": ("k", "(k : Type*) [Field k] [Fintype k]"),
    "C": ("ℂ", ""),
    "R": ("ℝ", ""),
}
REQUIRE = {
    "perfect": "[PerfectField k]",
    "infinite": "[Infinite k]",
    "char_ne_2": "(h2 : ringChar k ≠ 2)",
    "char_0": "[CharZero k]",
}
SHEAF_TERM = {
    "GW": "GW {k}",
    "W": "WittSheaf {k}",
    "Z": "ZSheaf {k}",
    "Gm": "GmSheaf {k}",
}


def default_file(e: dict) -> str:
    return f"lean/MotivicAtlas/Unstable/S_{e['target']['p']}_{e['target']['q']}.lean"


def lean_file(e: dict) -> str:
    return (e.get("lean") or {}).get("file") or default_file(e)


def decl_name(e: dict) -> str:
    return f"MotivicAtlas.Unstable.{e['id']}"


def binders(e: dict) -> tuple[str, str] | None:
    base = e["base"]["id"]
    if base not in BASE_FIELD:
        return None
    k, b = BASE_FIELD[base]
    extra = [
        REQUIRE[r]
        for r in e["base"].get("requires", []) or []
        if REQUIRE.get(r) and REQUIRE[r] not in b
    ]
    return k, " ".join(x for x in [b, *extra] if x)


def statement(e: dict, A: Atlas) -> str | None:
    lean = e.get("lean") or {}
    if (lean.get("statement") or "").strip():
        return lean["statement"].strip()
    if A.kind(e.get("atlas", "")) != "motivic_unstable":
        return None
    bk = binders(e)
    if bk is None:
        return None
    k = bk[0]
    p, q, a, b = (
        e["target"]["p"],
        e["target"]["q"],
        e["source"]["a"],
        e["source"]["b"],
    )
    pi = f"UnstablePi {k} (MotSphere {k} {p} {q}) {a} {b}"
    rv = A.render_value(e["value"])
    if rv["zero"]:
        rhs = f"ZeroSheaf {k}"
    elif rv["sheaf"] == "KMW":
        rhs = f"KMW {k} ({rv['n']})"
    elif rv["sheaf"] == "KM":
        rhs = f"KM {k} ({rv['n']})"
    elif rv["sheaf"] in SHEAF_TERM:
        rhs = SHEAF_TERM[rv["sheaf"]].format(k=k)
    else:
        return None
    if e["level"] == "sheaf":
        return f"AbSheaf.Iso ({pi}) ({rhs})"
    return f"Nonempty (({pi}).sections ≃+ ({rhs}).sections)"


def header_hash(head: str) -> str:
    """Hash of everything the generator owns in a block (docstring and statement)."""
    return hashlib.sha256(head.encode("utf-8")).hexdigest()[:16]


def docstring(e: dict, A: Atlas) -> str:
    base = A.bases.get(e["base"]["id"], {})
    req = ", ".join(e["base"].get("requires", []) or []) or "none"
    tg = (
        ", ".join((e.get("lean") or {}).get("mathlib_targets", []) or [])
        or "none"
    )
    val = A.render_value(e["value"])["plain"]
    lab = re.sub(r"\$", "", str(base.get("label", e["base"]["id"])))
    return (
        f"/-- Atlas `{e['id']}`: {e['title']}.\n"
        f"Status {e['status']}; verification {e['verification']['level']}; base {lab} (requires: {req}).\n"
        f"Value: {val}. Missing mathlib notions: {tg}.\n"
        f"See https://spheres.konradvoelkel.com/{A.atlases[e['atlas']]['path']}/e/{e['id']}/ -/"
    )


def render_block(e: dict, A: Atlas, proof: str = "  sorry") -> str | None:
    stmt = statement(e, A)
    if stmt is None:
        return None
    bk = binders(e)
    bind = f" {bk[1]}" if bk and bk[1] else ""
    head = f"{docstring(e, A)}\ntheorem {e['id']}{bind} :\n    {stmt} := by\n"
    return (
        f"{BEGIN}{e['id']}  sha256:{header_hash(head)}\n{head}"
        f"{PROOF}\n{proof.rstrip()}\n"
        f"{END}{e['id']}\n"
    )


def lean_entries(A: Atlas) -> list[dict[str, Any]]:
    return [
        e
        for e in A.entries.values()
        if (e.get("lean") or {}).get("status", "none") != "none"
    ]


def statement_supported(e: dict, A: Atlas) -> bool:
    """Generated statements exist for the motivic unstable atlas; other atlases need lean.statement."""
    return A.kind(e.get("atlas", "")) == "motivic_unstable" or bool(
        (e.get("lean") or {}).get("statement")
    )
