"""What the Lean track holds, for the site's /lean/ page and the item pages (SPEC §5.4).

Computed by the same code that writes the stubs (`lean.inventory`): every statement with its item,
file and the placeholders it needs, every item without a statement with the reason, the
placeholders of `Core.lean` ranked by the number of statements that need them, and the toolchain.

Which placeholders a statement needs is read off the statement that `lean.py` generated (the names
it mentions), closed under the placeholders' own signatures and their group instances, as Lean's
`#print axioms` would report them; where the audit (`build/lean-audit.json`) ran, its
classification is attached. `Core.lean` is hand-written: its axioms and their doc strings are the
one thing read from a Lean file, by a parser that knows only the shape `/-- doc -/ axiom Name …`
(a test checks that it sees every axiom). Proofs come from the generator's own marker blocks.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from . import lean as L
from .domain import Domain

_AXIOM = re.compile(
    r"/--\s*(?P<doc>(?:(?!-/).)*?)\s*-/\s*\naxiom\s+(?P<name>[\w']+(?:\.[\w']+)*)(?:\.\{[^}\n]*\})?(?P<sig>[^\n]*)",
    re.S,
)
_SECTION = re.compile(r"^/-!\s*##\s*(?P<title>.*?)\s*-/", re.M)


@dataclass(frozen=True)
class Placeholder:
    name: str  # without the namespace AtlasOfSpheres
    doc: str
    signature: str  # what follows the name on the axiom's line
    section: str  # the Core.lean section it is declared in


def core_placeholders(text: str) -> list[Placeholder]:
    """The axioms of Core.lean with their doc strings, in file order."""
    sections = [(m.start(), m.group("title")) for m in _SECTION.finditer(text)]
    out = []
    for m in _AXIOM.finditer(text):
        sec = "Motivic"
        for pos, title in sections:
            if pos < m.start():
                sec = title.replace("`", "")
        doc = re.sub(r"\s+", " ", m.group("doc")).removeprefix("Placeholder: ")
        out.append(
            Placeholder(m.group("name"), doc, m.group("sig").strip(), sec)
        )
    return out


def _mentions(text: str, names: set[str]) -> set[str]:
    """The placeholder names a piece of Lean text mentions: as a whole name, or a dotted
    `X.field` as a projection (`(F).sections`, `F.sections`)."""
    out = set()
    for n in names:
        if re.search(rf"(?<![\w.]){re.escape(n)}(?![\w'])", text):
            out.add(n)
            continue
        owner, _, fld = n.rpartition(".")
        if (
            owner in names
            and fld[:1].islower()
            and re.search(rf"(?<=[\w)])\.{re.escape(fld)}(?![\w'])", text)
        ):
            out.add(n)
    return out


def _result(sig: str) -> str:
    """The type after the last top-level ` : ` of a signature."""
    depth, cut = 0, -1
    for i, c in enumerate(sig):
        depth += {"(": 1, "[": 1, "{": 1, ")": -1, "]": -1, "}": -1}.get(c, 0)
        if depth == 0 and sig.startswith(" : ", i):
            cut = i + 3
    return sig[cut:] if cut >= 0 else sig


class Needs:
    """Which placeholders a statement needs, closed as `#print axioms` would close it."""

    def __init__(self, phs: list[Placeholder]) -> None:
        self.names = {p.name for p in phs}
        self.deps = {
            p.name: _mentions(p.signature, self.names) - {p.name} for p in phs
        }
        # an axiom that only provides a group structure is used wherever its group is
        self.instance_of: dict[str, set[str]] = {}
        for p in phs:
            res = _result(p.signature)
            if res.startswith("AddCommGroup"):
                self.instance_of[p.name] = _mentions(res, self.names) - {p.name}

    def __call__(self, text: str) -> list[str]:
        need = _mentions(text, self.names)
        while True:
            more = set().union(*(self.deps[n] for n in need)) if need else set()
            more |= {i for i, of in self.instance_of.items() if of & need}
            if more <= need:
                return sorted(need)
            need |= more


def toolchain(lean_dir: Path) -> dict[str, str]:
    tc = (lean_dir / "lean-toolchain").read_text(encoding="utf-8").strip()
    manifest = json.loads(
        (lean_dir / "lake-manifest.json").read_text(encoding="utf-8")
    )
    pk = {p["name"]: p for p in manifest["packages"]}
    ml, tauceti = pk["mathlib"], pk["TauCeti"]
    return {
        "lean": tc.rpartition(":")[2],
        "lean_toolchain": tc,
        # mathlib comes through TauCeti's manifest (SPEC §5.4): its rev there is a branch
        "mathlib": ml.get("inputRev") or "",
        "mathlib_commit": ml["rev"],
        "tauceti": tauceti.get("inputRev") or "",
        "tauceti_commit": tauceti["rev"],
    }


def proof_state(proof: str | None) -> str:
    """sorry | edited | missing: what the file holds below the block's ATLAS-PROOF line."""
    if proof is None:
        return "missing"
    return "sorry" if proof.strip() == "sorry" else "edited"


def report(
    dom: Domain,
    plain: dict[str, Any],
    lean_dir: Path,
    audit: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Everything the /lean/ page and the item pages show of the Lean track."""
    blocks, skipped = L.inventory(dom, plain)
    phs = core_placeholders(
        (lean_dir / "AtlasOfSpheres" / "Core.lean").read_text(encoding="utf-8")
    )
    needs = Needs(phs)
    proofs: dict[str, dict[str, str]] = {}
    audited = (audit or {}).get("entries") or {}
    statements = []
    for b in blocks:
        rel = b.file.removeprefix("lean/")
        if rel not in proofs:
            path = lean_dir / rel
            proofs[rel] = (
                L.proofs_in(path.read_text(encoding="utf-8"))
                if path.exists()
                else {}
            )
        bind = f" {b.binders}" if b.binders else ""
        head = f"theorem {b.key}{bind} :\n    {b.statement}"
        st: dict[str, Any] = {
            "key": b.key,
            "decl": L.decl(b),
            "file": b.file,
            "item": b.item,
            "kind": b.item_kind,
            "atlas": b.atlas,
            "needs": needs(f"{b.binders} {b.statement}"),
            "proof": proof_state(proofs[rel].get(b.key)),
            "audit": (audited.get(b.key) or {}).get("classification"),
            "head": head,
        }
        if b.cell is not None:
            st["cell"] = {k: dict(v) for k, v in b.cell.items()}
        else:
            st["doc"] = b.doc
        statements.append(st)
    skips = [
        {
            "key": s.key,
            "item": s.item,
            "kind": s.item_kind,
            "atlas": s.atlas,
            "reason": s.reason,
            "category": s.category,
        }
        for s in skipped
    ]

    def count(xs: list[dict[str, Any]], k: str) -> dict[str, int]:
        out: dict[str, int] = {}
        for x in xs:
            out[x[k]] = out.get(x[k], 0) + 1
        return dict(sorted(out.items(), key=lambda kv: (-kv[1], kv[0])))

    ph_rows: list[dict[str, Any]] = []
    for p in phs:
        users = [s for s in statements if p.name in s["needs"]]
        ph_rows.append(
            {
                "name": p.name,
                "decl": f"AtlasOfSpheres.{p.name}",
                "doc": p.doc,
                "section": p.section,
                # set for an axiom that only gives its group a group structure
                "instance_of": sorted(needs.instance_of.get(p.name, set())),
                "statements": len(users),
                "items": count(users, "item"),
            }
        )
    ph_rows.sort(key=lambda r: (-r["statements"], r["name"]))
    with_ph = sum(1 for s in statements if s["needs"])
    return {
        "toolchain": toolchain(lean_dir),
        "audited": bool(audited),
        "summary": {
            "statements": len(statements),
            "skipped": len(skips),
            "with_placeholders": with_ph,
            "mathlib_only": len(statements) - with_ph,
            "by_atlas": count(statements, "atlas"),
            "by_kind": count(statements, "kind"),
            "skipped_by_category": count(skips, "category"),
            "proof": count(statements, "proof"),
            "audit": count([s for s in statements if s["audit"]], "audit"),
            "files": len({s["file"] for s in statements}),
        },
        "categories": {
            c: L.SKIP_CATEGORIES[c]
            for c in sorted({s.category for s in skipped})
        },
        "placeholders": ph_rows,
        "statements": statements,
        "skipped": skips,
    }
