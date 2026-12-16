"""What the Lean track holds, for the site's /lean/ page and the item pages (SPEC §5.4).

Computed by the same code that writes the stubs (`lean.inventory`): every statement with its item,
file and the placeholders it needs, every item without a statement with the reason, the
placeholders of `Core.lean` ranked by the number of statements that need them, and the toolchain.

Which placeholders a statement needs is read off the statement that `lean.py` generated (the names
it mentions), closed under the placeholders' own signatures and their group instances, as Lean's
`#print axioms` would report them; where the audit (`build/lean-audit.json`) ran, its
classification is attached. `Core.lean` is non-generated: its axioms and their doc strings are the
one thing read from a Lean file for the placeholders, by a parser that knows only the shape
`/-- doc -/ axiom Name …` (a test checks that it sees every axiom). Proofs come from the generator's
own marker blocks. The classical definitions and the lemmas the proofs use are in the non-generated
adapter `TauCeti.lean`; its top-level declarations are cut out as text (`adapter_decls`), so that a
page can show what `SpherePi` is and what `exact spherePi_one_one` rests on.
"""

from __future__ import annotations

import json
import re
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from . import lean as L
from . import lean_terms as LT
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


ADAPTER = "AtlasOfSpheres/TauCeti.lean"
_MODS = r"(?:(?:noncomputable|private|protected)\s+)*"
_DECL = re.compile(
    rf"^{_MODS}(?P<kind>theorem|lemma|def|abbrev|instance)\b\s*(?P<name>[\w'.]+)?"
)
_STOP = re.compile(r"^(?:/-!|section\b|end\b|namespace\b|variable\b|open\b)")


def adapter_decls(text: str) -> dict[str, dict[str, Any]]:
    """The named top-level declarations of a non-generated Lean file, each with its doc string, as
    text, by name: {kind, line (1-based, of the doc or the keyword), text, code (without the doc)}.
    A declaration runs from its doc string or keyword to the next one, or to a section, `end`,
    `variable` or `open` line; instances without a name are left out."""
    chunks: list[list[tuple[int, str]]] = []
    cur: list[tuple[int, str]] | None = None
    has_decl = False
    for i, line in enumerate(text.splitlines(), 1):
        if _STOP.match(line):
            cur = None
            continue
        if line.startswith("/--") or (
            _DECL.match(line) and (cur is None or has_decl)
        ):
            cur = []
            chunks.append(cur)
            has_decl = False
        if cur is None:
            continue
        cur.append((i, line.rstrip()))
        if _DECL.match(line):
            has_decl = True
    out: dict[str, dict[str, Any]] = {}
    for ch in chunks:
        while ch and not ch[-1][1].strip():
            ch.pop()
        m = next((_DECL.match(t) for _, t in ch if _DECL.match(t)), None)
        if not m or not m.group("name"):
            continue
        body = "\n".join(t for _, t in ch)
        code = (
            body.split("-/", 1)[1].lstrip("\n")
            if body.startswith("/--")
            else body
        )
        out[m.group("name")] = {
            "kind": m.group("kind"),
            "line": ch[0][0],
            "text": body,
            "code": code,
        }
    return out


def _named(text: str, names: set[str]) -> set[str]:
    """The names a piece of Lean text mentions as whole names (`Sphere` not in `MotSphere`)."""
    return {
        n
        for n in names
        if re.search(rf"(?<![\w.']){re.escape(n)}(?![\w'])", text)
    }


class Uses:
    """The adapter's declarations a statement and its proof use, closed under their own code."""

    def __init__(self, decls: dict[str, dict[str, Any]]) -> None:
        self.line = {n: d["line"] for n, d in decls.items()}
        names = set(decls)
        self.deps = {
            n: _named(d["code"], names) - {n} for n, d in decls.items()
        }

    def __call__(self, text: str) -> list[str]:
        need = _named(text, set(self.deps))
        while True:
            more = set().union(*(self.deps[n] for n in need)) if need else set()
            if more <= need:
                return sorted(need, key=lambda n: self.line[n])
            need |= more


COMPANIONS = "AtlasOfSpheres/Companions.lean"
COMPANION_NS = "AtlasOfSpheres.Companions"
_COMPANION_OF = re.compile(
    r"^Companion of:\s*(?P<ids>[^\n]*?)\s*(?:-/)?\s*$", re.M
)


def companions(text: str) -> list[dict[str, Any]]:
    """The theorems of the non-generated `Companions.lean` (SPEC §5.6), in file order: each with the
    atlas items its doc string's `Companion of: id, id` line names, its text without that line,
    and the file's other declarations it uses (as text, closed under their own code)."""
    decls = adapter_decls(text)
    helpers = {
        n: d for n, d in decls.items() if not _COMPANION_OF.search(d["text"])
    }
    uses = Uses(helpers)
    out = []
    for name, d in sorted(decls.items(), key=lambda kv: kv[1]["line"]):
        m = _COMPANION_OF.search(d["text"])
        if not m or d["kind"] not in ("theorem", "lemma"):
            continue
        body = d["text"][: m.start()].rstrip() + (
            " -/"
            if d["text"][m.start() : m.end()].rstrip().endswith("-/")
            else ""
        )
        body += d["text"][m.end() :]
        out.append(
            {
                "name": name,
                "decl": f"{COMPANION_NS}.{name}",
                "line": d["line"],
                "items": [
                    i.strip() for i in m.group("ids").split(",") if i.strip()
                ],
                "text": body,
                "uses": [
                    {"name": n, "text": helpers[n]["text"]}
                    for n in uses(d["code"])
                ],
            }
        )
    return out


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
    adapter_path = lean_dir / ADAPTER
    adapter = (
        adapter_decls(adapter_path.read_text(encoding="utf-8"))
        if adapter_path.exists()
        else {}
    )
    uses = Uses(adapter)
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
        proof = proofs[rel].get(b.key)
        got = audited.get(b.key) or {}
        st: dict[str, Any] = {
            "key": b.key,
            "decl": L.decl(b),
            "file": b.file,
            "item": b.item,
            "kind": b.item_kind,
            "atlas": b.atlas,
            "needs": needs(f"{b.binders} {b.statement}"),
            "proof": proof_state(proof),
            "audit": got.get("classification"),
            "head": head,
            "uses": uses(f"{head}\n{proof or ''}"),
        }
        if proof_state(proof) == "edited":
            st["proof_text"] = proof
        if "axioms" in got:
            st["axioms"] = got["axioms"]
        if b.cell is not None:
            st["cell"] = {k: dict(v) for k, v in b.cell.items()}
        else:
            st["doc"] = b.doc
        statements.append(st)
    known = {b.item for b in blocks} | {s.item for s in skipped}
    comp_path = lean_dir / COMPANIONS
    comps = (
        companions(comp_path.read_text(encoding="utf-8"))
        if comp_path.exists()
        else []
    )
    audited_comps = (audit or {}).get("companions") or {}
    for c in comps:
        # an id that is not an item of this data is listed, not linked (test fixtures have fewer
        # items; tests/test_lean_report.py checks that the real data has none)
        c["unknown"] = [i for i in c["items"] if i not in known]
        c["items"] = [i for i in c["items"] if i in known]
        c["file"] = f"lean/{COMPANIONS}"
        got = audited_comps.get(c["name"]) or {}
        c["audit"] = got.get("classification")
        if "axioms" in got:
            c["axioms"] = got["axioms"]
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
            c: LT.SKIP_CATEGORIES[c]
            for c in sorted({s.category for s in skipped})
        },
        "placeholders": ph_rows,
        # the adapter's declarations that some statement uses, in file order
        "adapter": {
            "file": f"lean/{ADAPTER}",
            "decls": {
                n: {k: d[k] for k in ("kind", "line", "text")}
                for n, d in sorted(
                    adapter.items(), key=lambda kv: kv[1]["line"]
                )
                if any(n in s["uses"] for s in statements)
            },
        },
        "statements": statements,
        "skipped": skips,
        # placeholder-free statements of the values, on TauCeti's definitions (SPEC §5.6)
        "companions": comps,
    }
