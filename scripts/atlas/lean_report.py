"""What the Lean track holds, for the site's /lean/ page and the item pages (SPEC §8.9).

Computed by the same code that writes the stubs (`lean.inventory`): every statement with its item,
file and the placeholders it needs, every item without a statement with the reason (`skipped`; an
open value without a bound is listed apart, as `open`: there is nothing to state), the
placeholders of `Core.lean` ranked by the number of statements that need them, and the toolchain.

Which placeholders a statement needs is read off the statement that `lean.py` generated (the names
it mentions), closed under the placeholders' own signatures and their group instances, as Lean's
`#print axioms` would report them; where the audit (`build/lean-audit.json`) ran, its
classification is attached. `Core.lean` is non-generated: its axioms and their doc strings are the
one thing read from a Lean file for the placeholders, by a parser that knows only the shape
`/-- doc -/ axiom Name …` (a test checks that it sees every axiom). Proofs come from the generator's
own marker blocks. The classical definitions and the lemmas the proofs use are in the non-generated
files of `ADAPTERS`; their top-level declarations are cut out as text (`adapter_decls`), so that a
page can show what `SpherePi` is and what `exact spherePi_one_one` rests on.
"""

from __future__ import annotations

import json
import re
from collections import Counter
from collections.abc import Iterable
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


def notions_text(lean_dir: Path) -> str:
    """The text of the files with the notions of the statements: `Core.lean` and the interface file of each
    atlas (`Interface/`, since 2026-12-18). A placeholder would be an axiom in one of them."""
    top = lean_dir / "AtlasOfSpheres"
    files = [top / "Core.lean", *sorted((top / "Interface").glob("*.lean"))]
    return "\n".join(f.read_text(encoding="utf-8") for f in files)


def core_placeholders(text: str) -> list[Placeholder]:
    """The axioms of the notions' files (`notions_text`) with their doc strings, in file order."""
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


# the files whose definitions and lemmas the glossary on /lean/ shows, in its order; a file later in the list may
# use names of an earlier one
ADAPTERS = (
    "AtlasOfSpheres/TauCeti.lean",
    "AtlasOfSpheres/Theory/Classical/AdamsFiltration.lean",
)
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


def adapters(lean_dir: Path) -> dict[str, dict[str, Any]]:
    """The declarations of all files of `ADAPTERS`, in file order, each with its file (from the
    repository's root). A name declared in two of them would have one anchor for two things."""
    out: dict[str, dict[str, Any]] = {}
    for file in ADAPTERS:
        for name, d in adapter_decls(_read(lean_dir / file)).items():
            if name in out:
                raise ValueError(
                    f"{name} is declared in {out[name]['file']} and lean/{file}"
                )
            out[name] = {**d, "file": f"lean/{file}"}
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
        self.order = {n: i for i, n in enumerate(decls)}
        names = set(decls)
        self.deps = {
            n: _named(d["code"], names) - {n} for n, d in decls.items()
        }

    def __call__(self, text: str) -> list[str]:
        need = _named(text, set(self.deps))
        while True:
            more = set().union(*(self.deps[n] for n in need)) if need else set()
            if more <= need:
                return sorted(need, key=lambda n: self.order[n])
            need |= more


COMPANIONS = "AtlasOfSpheres/Companions.lean"
COMPANION_NS = "AtlasOfSpheres.Companions"
_COMPANION_OF = re.compile(
    r"^Companion of:\s*(?P<ids>[^\n]*?)\s*(?:-/)?\s*$", re.M
)


def companions(text: str) -> list[dict[str, Any]]:
    """The theorems of the non-generated `Companions.lean` (SPEC §8.7), in file order: each with the
    atlas items its doc string's line "Companion of: `id`, `id`" names, its text without that line,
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
                    i.strip(" `")
                    for i in m.group("ids").split(",")
                    if i.strip()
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
        # mathlib comes through TauCeti's manifest (SPEC §8.8): its rev there is a branch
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


# The keys of the proved statements, one per line, sorted (under `lean/`). A branch that proves a statement adds
# its line, and git merges the file by union (`.gitattributes`); `scripts/lean_bookkeeping.py` writes it.
PROVED = "proved.txt"


def read_proved(lean_dir: Path) -> list[str]:
    """The lines of `proved.txt`, as they stand (empty if there is no file)."""
    path = lean_dir / PROVED
    if not path.exists():
        return []
    return [
        ln.strip()
        for ln in path.read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]


# What `#print axioms` gives a proved declaration (sync_lean_stubs.STANDARD_AXIOMS, sorted as Lean prints them).
STANDARD_AXIOMS = ["Classical.choice", "Quot.sound", "propext"]


def _verdict(proved: bool) -> dict[str, Any]:
    if proved:
        return {
            "axioms": list(STANDARD_AXIOMS),
            "classification": "proved",
            "foreign": [],
        }
    return {
        "axioms": [*STANDARD_AXIOMS, "sorryAx"],
        "classification": "sorry",
        "foreign": [],
    }


def audit_from_proved(
    dom: Domain, plain: dict[str, Any], lean_dir: Path
) -> dict[str, Any]:
    """The audit as `lean/proved.txt` records it, in the shape of `build/lean-audit.json`.

    The site's marks "proved in Lean", its counts and the preview images drawn from them come from this, never from
    `build/lean-audit.json` directly: that file is untracked and written only after a Lean build, so a build without it,
    or with one older than the Lean files, drew another site (2026-12-19, Konrad: "for real"). `proved.txt` is tracked,
    and every Lean build checks it against `#print axioms` (`sync_lean_stubs.py --status-from-lean` fails on any
    difference), so it says the same as the audit. A proved declaration is listed with Lean's three standard axioms, an
    upper bound of what it uses; `/data/lean-audit.json` has the exact lists where the audit ran."""
    proved = set(read_proved(lean_dir))
    blocks, _ = L.inventory(dom, plain)
    return {
        "entries": {b.key: _verdict(b.key in proved) for b in blocks},
        "companions": {
            c["name"]: _verdict(True)
            for c in companions(_read(lean_dir / COMPANIONS))
        },
    }


def audit_disagreements(
    audit: dict[str, Any], recorded: dict[str, Any]
) -> list[str]:
    """Where a `#print axioms` audit and `audit_from_proved` classify a declaration differently (a stale audit)."""
    out = []
    for part in ("entries", "companions"):
        got, want = audit.get(part) or {}, recorded[part]
        for key in sorted(set(got) | set(want)):
            a = (got.get(key) or {}).get("classification")
            b = (want.get(key) or {}).get("classification")
            if a != b:
                out.append(f"{key}: audit {a!r}, lean/{PROVED} {b!r}")
    return out


def render_proved(keys: Iterable[str]) -> str:
    """The text of `proved.txt` for these keys: sorted, each once."""
    return "".join(f"{k}\n" for k in sorted(set(keys)))


def proved_keys(lean_dir: Path) -> set[str]:
    """The statements with a proof: the keys of the generated blocks whose proof below ATLAS-PROOF is not `sorry`,
    read from the text of the Lean files (not from a build; the audit says whether the proof is complete)."""
    return {
        key
        for path in sorted(lean_dir.glob("AtlasOfSpheres/**/*.lean"))
        for key, proof in L.proofs_in(path.read_text(encoding="utf-8")).items()
        if proof_state(proof) == "edited"
    }


def _read(path: Path) -> str:
    """A file's text, empty if there is none."""
    return path.read_text(encoding="utf-8") if path.exists() else ""


def _axioms(got: dict[str, Any]) -> dict[str, Any]:
    """The axioms of a declaration, where the audit ran."""
    return {"axioms": got["axioms"]} if "axioms" in got else {}


def _statements(
    blocks: list[L.Block],
    lean_dir: Path,
    needs: Needs,
    uses: Uses,
    audited: dict[str, Any],
) -> list[dict[str, Any]]:
    """One row per generated statement, with its proof as the file holds it."""
    proofs = {
        f: L.proofs_in(_read(lean_dir / f.removeprefix("lean/")))
        for f in {b.file for b in blocks}
    }
    rows = []
    for b in blocks:
        bind = f" {b.binders}" if b.binders else ""
        head = f"theorem {b.key}{bind} :\n    {b.statement}"
        proof = proofs[b.file].get(b.key)
        state = proof_state(proof)
        got = audited.get(b.key) or {}
        rows.append(
            {
                "key": b.key,
                "decl": L.decl(b),
                "file": b.file,
                "item": b.item,
                "kind": b.item_kind,
                "atlas": b.atlas,
                "needs": needs(f"{b.binders} {b.statement}"),
                "proof": state,
                "audit": got.get("classification"),
                "head": head,
                "uses": uses(f"{head}\n{proof or ''}"),
                **({"proof_text": proof} if state == "edited" else {}),
                **_axioms(got),
                **(
                    {"doc": b.doc}
                    if b.cell is None
                    else {"cell": {k: dict(v) for k, v in b.cell.items()}}
                ),
            }
        )
    return rows


def _companions(
    lean_dir: Path, known: set[str], audited: dict[str, Any]
) -> list[dict[str, Any]]:
    """The companions with what the audit says of them.

    An id that is not an item of this data is listed, not linked (test fixtures have fewer items;
    tests/test_lean_report.py checks that the real data has none)."""
    return [
        {
            **c,
            "unknown": [i for i in c["items"] if i not in known],
            "items": [i for i in c["items"] if i in known],
            "file": f"lean/{COMPANIONS}",
            "audit": got.get("classification"),
            **_axioms(got),
        }
        for c in companions(_read(lean_dir / COMPANIONS))
        for got in [audited.get(c["name"]) or {}]
    ]


def _skip_row(s: L.Skip) -> dict[str, Any]:
    """An item without a statement, as the pages show it."""
    return {
        "key": s.key,
        "item": s.item,
        "kind": s.item_kind,
        "atlas": s.atlas,
        "reason": s.reason,
        "category": s.category,
    }


def _count(rows: Iterable[dict[str, Any]], key: str) -> dict[str, int]:
    """How many rows have each value of `key`, the most frequent first."""
    n = Counter(r[key] for r in rows)
    return dict(sorted(n.items(), key=lambda kv: (-kv[1], kv[0])))


def _placeholders(
    phs: list[Placeholder], needs: Needs, statements: list[dict[str, Any]]
) -> list[dict[str, Any]]:
    """The placeholders with the statements that need them, the most needed first."""
    rows = []
    for p in phs:
        users = [s for s in statements if p.name in s["needs"]]
        rows.append(
            {
                "name": p.name,
                "decl": f"AtlasOfSpheres.{p.name}",
                "doc": p.doc,
                "section": p.section,
                # set for an axiom that only gives its group a group structure
                "instance_of": sorted(needs.instance_of.get(p.name, set())),
                "statements": len(users),
                "items": _count(users, "item"),
            }
        )
    return sorted(rows, key=lambda r: (-r["statements"], r["name"]))


def report(
    dom: Domain,
    plain: dict[str, Any],
    lean_dir: Path,
    audit: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Everything the /lean/ page and the item pages show of the Lean track."""
    audit = audit or {}
    audited = audit.get("entries") or {}
    blocks, skipped = L.inventory(dom, plain)
    phs = core_placeholders(notions_text(lean_dir))
    needs = Needs(phs)
    adapter = adapters(lean_dir)
    statements = _statements(blocks, lean_dir, needs, Uses(adapter), audited)
    used = {name for s in statements for name in s["uses"]}
    skips = [_skip_row(s) for s in L.missing(skipped)]
    open_rows = [_skip_row(s) for s in L.open_values(skipped)]
    with_ph = sum(1 for s in statements if s["needs"])
    return {
        "toolchain": toolchain(lean_dir),
        "audited": bool(audited),
        "summary": {
            "statements": len(statements),
            # items whose statement is missing; the open values are counted apart
            "skipped": len(skips),
            "open": len(open_rows),
            "with_placeholders": with_ph,
            "mathlib_only": len(statements) - with_ph,
            "by_atlas": _count(statements, "atlas"),
            "by_kind": _count(statements, "kind"),
            "skipped_by_category": _count(skips, "category"),
            "proof": _count(statements, "proof"),
            "audit": _count((s for s in statements if s["audit"]), "audit"),
            "files": len({s["file"] for s in statements}),
        },
        "categories": {
            c: LT.SKIP_CATEGORIES[c]
            for c in sorted({s["category"] for s in skips})
        },
        "placeholders": _placeholders(phs, needs, statements),
        # the adapter's declarations that some statement uses, in file order
        "adapter": {
            "files": list(
                dict.fromkeys(
                    d["file"] for n, d in adapter.items() if n in used
                )
            ),
            "decls": {
                n: {k: d[k] for k in ("kind", "file", "line", "text")}
                for n, d in adapter.items()
                if n in used
            },
        },
        "statements": statements,
        "skipped": skips,
        # open values without a bound: nothing to state, so not among the skipped
        "open": open_rows,
        # placeholder-free statements of the values, on TauCeti's definitions (SPEC §8.7)
        "companions": _companions(
            lean_dir,
            {b.item for b in blocks} | {s.item for s in skipped},
            audit.get("companions") or {},
        ),
    }
