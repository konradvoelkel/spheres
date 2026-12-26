#!/usr/bin/env python3
"""The argument of a proved statement of the atlas, as one HTML page made from the Lean code.

    uv run python scripts/argument_page.py serre_stem_1 --out build/argument-serre_stem_1.html
    uv run python scripts/argument_page.py --list            # the proved statements
    uv run python scripts/argument_page.py NAME --json F     # from an export that exists

`lean/ArgumentExport.lean` reads the built Lean library: from the statement it follows the constants of the proof term
through our declarations and stops at mathlib and TauCeti. This program lays the result out for a reader: the statement,
an outline of the proof from the top, then every step in an order of dependency (file by file, in the order of the
files, so that a definition stands where its author introduced it), each step with its sentence (the docstring), its
formula (the statement as Lean prints it), the steps it rests on, the theorems of mathlib and TauCeti it cites, and
the file and line. The grain is the declaration; what happens inside one proof is not narrated.

No sentence on the page is written here: a step without a docstring has none, and the page says so. `lean/STYLE.md`
has the rules that make the page readable.

Formulas written `$…$` in docstrings are rendered by KaTeX when the page is built, as on the site
(`scripts/argument_math.mjs`); the page carries KaTeX's stylesheet and the fonts it needs inside itself, so it stays one
file. Without node the formulas stay as their source.
"""

from __future__ import annotations

import argparse
import base64
import html
import json
import re
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas import lean as L
from atlas import lean_report

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
EXPORTER = "ArgumentExport.lean"
SOURCE_URL = (
    "https://github.com/konradvoelkel/spheres/blob/{rev}/{file}#L{line}"
)
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
OURS = "AtlasOfSpheres."

# ---- the export -------------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Decl:
    """One of our declarations on the way of a proof, as the exporter wrote it."""

    name: str
    display: str
    kind: str
    doc: str | None
    statement: str
    value: str | None
    fields: tuple[tuple[str, str, str | None], ...]
    module: str
    file: str
    first_line: int | None
    line: int | None
    last_line: int | None
    uses_statement: tuple[str, ...]
    uses_body: tuple[str, ...]
    leaves_statement: tuple[str, ...]
    leaves_body: tuple[str, ...]

    @property
    def uses(self) -> tuple[str, ...]:
        return (*self.uses_statement, *self.uses_body)

    @property
    def short(self) -> str:
        """The name without the namespace of the atlas."""
        return self.display.removeprefix(OURS)


@dataclass(frozen=True)
class Leaf:
    """A declaration of another library that one of ours uses."""

    name: str
    kind: str
    library: str
    module: str
    doc: str | None


@dataclass(frozen=True)
class Module:
    """One of our files: its path and its module docstrings with their lines."""

    name: str
    file: str
    docs: tuple[tuple[int, str], ...]


@dataclass(frozen=True)
class Root:
    """A statement that was asked for: its declaration and the axioms it depends on."""

    name: str
    declaration: str
    axioms: tuple[str, ...]


@dataclass(frozen=True)
class Export:
    lean: str
    roots: tuple[Root, ...]
    declarations: dict[str, Decl]
    leaves: dict[str, Leaf]
    modules: dict[str, Module]


def _decl(j: dict[str, Any]) -> Decl:
    return Decl(
        name=j["name"],
        display=j["display"],
        kind=j["kind"],
        doc=j["doc"],
        statement=j["statement"],
        value=j["value"],
        fields=tuple((f["name"], f["type"], f["doc"]) for f in j["fields"]),
        module=j["module"],
        file=j["file"],
        first_line=j["firstLine"],
        line=j["line"],
        last_line=j["lastLine"],
        uses_statement=tuple(j["usesInStatement"]),
        uses_body=tuple(j["usesInBody"]),
        leaves_statement=tuple(j["leavesInStatement"]),
        leaves_body=tuple(j["leavesInBody"]),
    )


def parse(j: dict[str, Any]) -> Export:
    """The export of `lean/ArgumentExport.lean` (schema 1)."""
    if j.get("schema") != 1:
        raise ValueError(f"unknown schema of the export: {j.get('schema')!r}")
    return Export(
        lean=j["lean"],
        roots=tuple(
            Root(r["name"], r["declaration"], tuple(r["axioms"]))
            for r in j["roots"]
        ),
        declarations={n: _decl(d) for n, d in j["declarations"].items()},
        leaves={
            n: Leaf(n, x["kind"], x["library"], x["module"], x["doc"])
            for n, x in j["leaves"].items()
        },
        modules={
            n: Module(
                n, m["file"], tuple((d["line"], d["doc"]) for d in m["docs"])
            )
            for n, m in j["modules"].items()
        },
    )


def load(path: Path) -> Export:
    return parse(json.loads(path.read_text(encoding="utf-8")))


# ---- the statements of the atlas, and running the exporter ------------------------------------------------------

_NAMESPACE = re.compile(r"^namespace (\S+)", re.M)


@dataclass(frozen=True)
class Statement:
    """A generated statement: its key, its Lean name, and whether the file holds a proof of it."""

    key: str
    name: str
    proved: bool


def statements(lean_dir: Path = LEAN) -> list[Statement]:
    """The generated statements, read from the marker blocks of the Lean files."""
    out = []
    for path in sorted((lean_dir / "AtlasOfSpheres").rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        ns = _NAMESPACE.search(text)
        if ns is None or L.BEGIN not in text:
            continue
        for key, proof in L.proofs_in(text).items():
            out.append(
                Statement(
                    key,
                    f"{ns.group(1)}.{key}",
                    lean_report.proof_state(proof) == "edited",
                )
            )
    return out


def resolve(what: str, known: Sequence[Statement]) -> str:
    """The Lean name for a key of the atlas, or the name itself."""
    hits = [s.name for s in known if what in (s.key, s.name)]
    if len(hits) > 1:
        raise ValueError(f"{what} is the key of several statements: {hits}")
    return hits[0] if hits else what


def run_exporter(
    names: Iterable[str], out: Path, lean_dir: Path = LEAN
) -> None:
    """Run the Lean program on the built library (`lake build` must have run)."""
    with tempfile.NamedTemporaryFile(
        "w", suffix=".txt", delete=False, encoding="utf-8"
    ) as f:
        f.write("".join(f"{n}\n" for n in names))
    try:
        r = subprocess.run(
            [
                "lake",
                "env",
                "lean",
                "--run",
                EXPORTER,
                "--out",
                str(out.resolve()),
                "--roots",
                f.name,
            ],
            cwd=lean_dir,
            capture_output=True,
            text=True,
            check=False,
        )
    finally:
        Path(f.name).unlink()
    if r.returncode != 0:
        raise RuntimeError(f"the exporter failed:\n{r.stdout}{r.stderr}")


# ---- the order of the steps -------------------------------------------------------------------------------------


def closure(ex: Export, root: str) -> set[str]:
    """The declarations the root rests on, with itself."""
    seen: set[str] = set()
    todo = [root]
    while todo:
        n = todo.pop()
        if n in seen or n not in ex.declarations:
            continue
        seen.add(n)
        todo.extend(ex.declarations[n].uses)
    return seen


def _position(d: Decl) -> tuple[int, str]:
    return (d.first_line or 0, d.name)


def module_order(ex: Export, names: set[str], root: str) -> list[str]:
    """The files of the argument, each after the files it uses; the root's file is last. A file's own
    dependencies come in the order in which its declarations first need them."""
    by_module: dict[str, list[Decl]] = {}
    for n in names:
        d = ex.declarations[n]
        by_module.setdefault(d.module, []).append(d)
    for ds in by_module.values():
        ds.sort(key=_position)
    order: list[str] = []
    open_: set[str] = set()

    def visit(m: str) -> None:
        if m in order or m in open_:
            return
        open_.add(m)
        for d in by_module[m]:
            for u in sorted(
                (ex.declarations[u] for u in d.uses if u in names),
                key=lambda x: (x.module, *_position(x)),
            ):
                if u.module != m:
                    visit(u.module)
        order.append(m)

    visit(ex.declarations[root].module)
    return order


def steps(ex: Export, root: str) -> list[Decl]:
    """The steps in an order of dependency: file by file (`module_order`), inside a file as written.
    Checked: no step uses a later one."""
    names = closure(ex, root)
    rank = {m: i for i, m in enumerate(module_order(ex, names, root))}
    out = sorted(
        (ex.declarations[n] for n in names),
        key=lambda d: (rank[d.module], *_position(d)),
    )
    index = {d.name: i for i, d in enumerate(out)}
    for d in out:
        late = [u for u in d.uses if index[u] > index[d.name]]
        if late:  # a mutual block, or a file that Lean reads in another order
            raise ValueError(f"{d.name} uses the later step(s) {late}")
    return out


# ---- sentences --------------------------------------------------------------------------------------------------

Sources = Callable[[str], Sequence[str] | None]
_KEYWORD = re.compile(
    r"\b(theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)\b"
)
_LABEL = {
    "theorem": "Theorem",
    "lemma": "Lemma",
    "def": "Definition",
    "abbrev": "Definition",
    "instance": "Instance",
    "structure": "Structure",
    "class": "Class",
    "inductive": "Inductive type",
    "opaque": "Definition",
    "definition": "Definition",
    "abbreviation": "Definition",
    "axiom": "Axiom",
}


def read_sources(root: Path = ROOT) -> Sources:
    """The lines of a file of the repository, or `None`."""
    cache: dict[str, Sequence[str] | None] = {}

    def lines(file: str) -> Sequence[str] | None:
        if file not in cache:
            p = root / file
            cache[file] = (
                p.read_text(encoding="utf-8").split("\n")
                if p.exists()
                else None
            )
        return cache[file]

    return lines


def label(d: Decl, sources: Sources) -> str:
    """Theorem, Lemma, Definition, …: the keyword the author chose, read from the file; else the kind."""
    lines = sources(d.file)
    if lines is not None and d.line is not None and d.line <= len(lines):
        m = _KEYWORD.search(lines[d.line - 1])
        if m is not None:
            return _LABEL[m.group(1)]
    return _LABEL.get(d.kind, d.kind.capitalize())


_SENTENCE_END = re.compile(r"(?<=[.!?])\s+(?=[A-Z`$*(])")


def first_sentence(doc: str | None, limit: int = 260) -> str:
    """The first sentence of a docstring, for the outline and the cited theorems."""
    if not doc:
        return ""
    para = " ".join(doc.strip().split("\n\n")[0].split())
    # a sentence does not end inside `code` or $math$
    masked = re.sub(r"`[^`]*`|\$[^$]*\$", lambda m: "x" * len(m.group(0)), para)
    m = _SENTENCE_END.search(masked)
    head = para[: m.start()] if m else para
    if len(head) > limit:
        head = head[:limit].rsplit(" ", 1)[0] + " …"
    return head


_ATLAS_DOC = re.compile(
    r"^Atlas (?P<what>[\w ]+?) `(?P<key>[^`]+)`(?::\s*(?P<label>.*?))?\n"
    r"(?P<rest>.*)$",
    re.S,
)
_URL = re.compile(r"https?://[^\s<>)]+[^\s<>).,;]")


@dataclass(frozen=True)
class AtlasDoc:
    """The docstring the generator writes on a statement, taken apart."""

    what: str
    key: str
    label: str
    url: str | None


def atlas_doc(doc: str | None) -> AtlasDoc | None:
    m = _ATLAS_DOC.match(doc or "")
    if m is None:
        return None
    url = _URL.search(m.group("rest"))
    return AtlasDoc(
        m.group("what"),
        m.group("key"),
        (m.group("label") or "").strip(),
        url.group(0) if url else None,
    )


# ---- docstrings as HTML -----------------------------------------------------------------------------------------

_INLINE = re.compile(
    r"(?P<escape>\\[!-/:-@\[-`{-~])|(?P<display>\$\$.+?\$\$)|(?P<math>\$[^$\n]+?\$)|(?P<code>`[^`\n]+`)"
    r"|(?P<bold>\*\*[^*\n]+?\*\*)|(?P<em>(?<!\w)\*[^*\s][^*\n]*\*)|(?P<link>\[[^\]\n]+\]\([^)\s]+\))|(?P<url>https?://[^\s<>)]+[^\s<>).,;])",
    re.S,
)
# a Lean name in backticks stays in the code font; anything else in backticks is mathematics in Unicode
_IDENTIFIER = re.compile(r"[A-Za-z_][\w.'!?₀-₉]*(\.\{[^}]*\})?")
_BULLET = re.compile(r"^\s*[*-] ")
_HEADING = re.compile(r"^(#{1,6}) (.*)$")
_MATH_TOKEN = "\x00M{}\x00"


@dataclass
class Markup:
    """Docstrings, in the Markdown that Lean makes of Verso, to HTML. Formulas are collected and rendered in one go
    (`finish`); a name in backticks that is a step of the page becomes a link to it."""

    anchors: dict[str, str] = field(default_factory=dict)
    formulas: list[tuple[str, bool]] = field(default_factory=list)

    def _math(self, tex: str, display: bool) -> str:
        self.formulas.append((tex, display))
        return _MATH_TOKEN.format(len(self.formulas) - 1)

    def inline(self, text: str) -> str:
        out = []
        at = 0
        for m in _INLINE.finditer(text):
            out.append(html.escape(text[at : m.start()], quote=False))
            at = m.end()
            s = m.group(0)
            if m.lastgroup == "escape":
                out.append(html.escape(s[1], quote=False))
            elif m.lastgroup == "display":
                out.append(self._math(s[2:-2].strip(), True))
            elif m.lastgroup == "math":
                out.append(self._math(s[1:-1], False))
            elif m.lastgroup == "code":
                cls = "" if _IDENTIFIER.fullmatch(s[1:-1]) else ' class="m"'
                code = f"<code{cls}>{html.escape(s[1:-1], quote=False)}</code>"
                anchor = self.anchors.get(s[1:-1])
                out.append(
                    f'<a href="#{anchor}">{code}</a>' if anchor else code
                )
            elif m.lastgroup == "bold":
                out.append(f"<strong>{self.inline(s[2:-2])}</strong>")
            elif m.lastgroup == "em":
                out.append(f"<em>{self.inline(s[1:-1])}</em>")
            elif m.lastgroup == "link":
                txt, url = s[1:-1].split("](", 1)
                out.append(
                    f'<a href="{html.escape(url)}">{self.inline(txt)}</a>'
                )
            else:
                out.append(f'<a href="{html.escape(s)}">{html.escape(s)}</a>')
        out.append(html.escape(text[at:], quote=False))
        return "".join(out)

    def block(self, text: str, shift: int = 2) -> str:
        """Paragraphs, bullet lists, code blocks and headings (a heading `#` becomes `<h{1 + shift}>`)."""
        out = []
        for para in re.split(r"\n\s*\n", text.strip()):
            lines = para.split("\n")
            if len(lines) > 1 and lines[0] == lines[-1] == "```":
                code = html.escape("\n".join(lines[1:-1]), quote=False)
                out.append(f"<pre>{code}</pre>")
                continue
            h = _HEADING.match(lines[0])
            if h is not None:
                level = min(6, len(h.group(1)) + shift)
                out.append(f"<h{level}>{self.inline(h.group(2))}</h{level}>")
                lines = lines[1:]
                if not lines:
                    continue
            if _BULLET.match(lines[0]):
                items: list[str] = []
                for ln in lines:
                    if _BULLET.match(ln):
                        items.append(_BULLET.sub("", ln, count=1))
                    else:
                        items[-1] += " " + ln.strip()
                lis = "".join(f"<li>{self.inline(i)}</li>" for i in items)
                out.append(f"<ul>{lis}</ul>")
            else:
                joined = " ".join(ln.strip() for ln in lines)
                out.append(f"<p>{self.inline(joined)}</p>")
        return "\n".join(out)

    def finish(self, page: str, render: MathRenderer) -> str:
        rendered = render(self.formulas) if self.formulas else []
        for i, r in enumerate(rendered):
            page = page.replace(_MATH_TOKEN.format(i), r)
        return page


MathRenderer = Callable[[Sequence[tuple[str, bool]]], list[str]]


def plain_math(formulas: Sequence[tuple[str, bool]]) -> list[str]:
    """Formulas as their source: when node or KaTeX is not there."""
    return [
        f'<code class="tex">{html.escape(tex, quote=False)}</code>'
        for tex, _ in formulas
    ]


def katex_math(formulas: Sequence[tuple[str, bool]]) -> list[str]:
    """Formulas by KaTeX, as on the site (`scripts/argument_math.mjs`, with the macros of the site)."""
    r = subprocess.run(
        ["node", str(ROOT / "scripts" / "argument_math.mjs")],
        input=json.dumps([{"tex": t, "display": d} for t, d in formulas]),
        capture_output=True,
        text=True,
        check=True,
        cwd=ROOT,
    )
    out: list[str] = json.loads(r.stdout)
    return out


def default_math() -> MathRenderer:
    """KaTeX if node and the package are there, else the source."""
    has_katex = (KATEX / "katex.min.css").exists()
    return katex_math if shutil.which("node") and has_katex else plain_math


KATEX = ROOT / "node_modules" / "katex" / "dist"
_FONT_FACE = re.compile(r"@font-face\{[^}]*\}")
_FAMILY = re.compile(r"font-family:\s*\"?(KaTeX_\w+)")
_CLASS_RULE = re.compile(
    r"([^{}]+)\{[^{}]*font-family:\s*\"?(KaTeX_\w+)[^{}]*\}"
)
_WOFF2 = re.compile(r"url\(fonts/([\w-]+\.woff2)\) format\(\"woff2\"\)")
# in every formula: upright text and italic letters
_ALWAYS = frozenset({"KaTeX_Main", "KaTeX_Math"})


def katex_css(page: str, dist: Path = KATEX) -> str:
    """KaTeX's stylesheet for a page that stands alone: the fonts as data inside it, and only the families
    that the classes of the page ask for. Empty if the page has no formula of KaTeX's."""
    if 'class="katex' not in page:
        return ""
    css = (dist / "katex.min.css").read_text(encoding="utf-8")
    used = set(
        re.findall(r"[\w-]+", " ".join(re.findall(r'class="([^"]*)"', page)))
    )
    families = set(_ALWAYS)
    for m in _CLASS_RULE.finditer(_FONT_FACE.sub("", css)):
        asked = set(re.findall(r"\.([\w-]+)", m.group(1))) - {"katex"}
        if asked & used:
            families.add(m.group(2))

    def face(m: re.Match[str]) -> str:
        family = _FAMILY.search(m.group(0))
        font = _WOFF2.search(m.group(0))
        if family is None or font is None or family.group(1) not in families:
            return ""
        data = base64.b64encode((dist / "fonts" / font.group(1)).read_bytes())
        src = f'src:url(data:font/woff2;base64,{data.decode("ascii")}) format("woff2")'
        return re.sub(r"src:[^}]*", src, m.group(0)).replace(
            "font-display:block", "font-display:swap"
        )

    return "/* KaTeX (MIT licence), https://katex.org */\n" + _FONT_FACE.sub(
        face, css
    )


# ---- the page ---------------------------------------------------------------------------------------------------

CSS = """
:root { --ink:#16191d; --bg:#fff; --soft:#5b6470; --line:#d9dee4; --box:#f5f7f9; --link:#0b5cad; --mark:#8a5a00; }
@media (prefers-color-scheme: dark) {
  :root { --ink:#e8ecef; --bg:#111417; --soft:#9aa5b1; --line:#2c333a; --box:#1a1f24; --link:#7db8f5; --mark:#e0b060; }
}
html { background:var(--bg); color:var(--ink); }
body { font:16px/1.55 "Noto Sans", system-ui, sans-serif; max-width:52rem; margin:0 auto; padding:1.5rem 1rem 4rem; }
h1 { font-size:1.6rem; line-height:1.25; margin:.2rem 0 .6rem; }
h2 { font-size:1.25rem; margin:2.4rem 0 .6rem; padding-top:.8rem; border-top:1px solid var(--line); }
h3 { font-size:1.05rem; margin:1.6rem 0 .4rem; }
h4, h5, h6 { font-size:1rem; margin:1.2rem 0 .3rem; color:var(--soft); }
a { color:var(--link); text-decoration:none; } a:hover { text-decoration:underline; }
code, pre { font-family:"JuliaMono","DejaVu Sans Mono","Noto Sans Mono",ui-monospace,Menlo,Consolas,monospace; font-size:.88em; }
pre { background:var(--box); border:1px solid var(--line); border-radius:6px; padding:.6rem .8rem; overflow-x:auto;
  line-height:1.4; margin:.4rem 0; white-space:pre; }
.kicker, .meta, .where, .none, .count { color:var(--soft); font-size:.88rem; }
.step { margin:1.1rem 0 1.5rem; scroll-margin-top:1rem; }
.step > header { display:flex; gap:.6rem; align-items:baseline; flex-wrap:wrap; }
.step .no { font-weight:700; } .step .kind { font-weight:700; }
.step .name { font-size:.88rem; } .step .where { margin-left:auto; }
.step .sentence p { margin:.3rem 0; } .step .sentence ul { margin:.3rem 0; }
.step.minor .sentence, .none { font-style:italic; }
.step.tech { margin:.35rem 0; } .step.tech > summary { font-size:1rem; color:var(--ink); }
.step.tech > summary .kind { font-weight:400; color:var(--soft); } .step.tech .where { margin-left:0; }
.step:target { outline:2px solid var(--mark); outline-offset:6px; border-radius:4px; }
.from { font-size:.92rem; margin:.3rem 0 0; } .from ul { margin:.2rem 0 .2rem 1.1rem; padding:0; }
.from li { margin:.1rem 0; }
details { margin:.3rem 0; } summary { cursor:pointer; color:var(--soft); font-size:.9rem; }
.outline ul { list-style:none; padding-left:1.2rem; border-left:1px solid var(--line); margin:.2rem 0; }
.outline > ul { padding-left:0; border-left:0; } .outline li { margin:.25rem 0; }
.lib { font-size:.8rem; color:var(--soft); }
.file > summary { font-size:1rem; color:var(--ink); }
.about { border-left:3px solid var(--line); padding:.1rem 0 .1rem .8rem; margin:.5rem 0 1rem; }
code.m { font-family:"Noto Sans Math","STIX Two Math","Cambria Math","Noto Sans","DejaVu Sans",sans-serif; font-size:1em; }
.katex { font-size:1.1em; }
footer { margin-top:3rem; padding-top:.8rem; border-top:1px solid var(--line); color:var(--soft); font-size:.85rem; }
"""

_NAMED_LIBRARIES = ("TauCeti", "mathlib")
# what the source calls a step that the page folds (`lean/STYLE.md`: a `theorem` is a step of the argument, a `lemma`
# a fact about the encoding)
TECHNICAL = ("Lemma", "Instance")


def _level(doc: str) -> int:
    """The level of the heading a module docstring begins with (7 if it has none)."""
    m = _HEADING.match(doc.strip().split("\n")[0])
    return len(m.group(1)) if m else 7


def _title(text: str) -> str:
    """The title of a file: the first heading of its module docstring."""
    m = re.search(r"^# (.+)$", text, re.M)
    return m.group(1).strip() if m else ""


def _suffix_anchors(ds: Sequence[Decl]) -> dict[str, str]:
    """For a name written in a docstring (`spherePi_succ`, `LoopCup.singularCup_self_eq_zero`) the anchor of the step
    it means, where only one step has that name or ending."""
    seen: dict[str, str | None] = {}
    for i, d in enumerate(ds):
        parts = d.display.split(".")
        for k in range(len(parts)):
            key = ".".join(parts[k:])
            seen[key] = None if key in seen else f"s{i + 1}"
    return {k: v for k, v in seen.items() if v is not None}


def cited(ex: Export, d: Decl) -> tuple[list[Leaf], dict[str, int]]:
    """Of the leaves of a proof: the theorems of TauCeti and mathlib that are named on the page (those with a
    docstring; tactics' own lemmas and aliases left out), and how many other lemmas each library contributes."""
    named: list[Leaf] = []
    rest: dict[str, int] = {}
    for n in d.leaves_body:
        leaf = ex.leaves[n]
        if leaf.kind != "theorem":
            continue
        if (
            leaf.library in _NAMED_LIBRARIES
            and leaf.doc
            and not leaf.module.startswith("Mathlib.Tactic")
            and not leaf.doc.lstrip().startswith("**Alias**")
        ):
            named.append(leaf)
        else:
            rest[leaf.library] = rest.get(leaf.library, 0) + 1
    named.sort(key=lambda x: (_NAMED_LIBRARIES.index(x.library), x.name))
    return named, rest


@dataclass
class Page:
    """Everything the page of one root needs."""

    ex: Export
    root: Root
    sources: Sources
    rev: str
    source_url: str = SOURCE_URL
    ds: list[Decl] = field(init=False)
    no: dict[str, int] = field(init=False)
    mk: Markup = field(init=False)
    labels: dict[str, str] = field(init=False)

    def __post_init__(self) -> None:
        self.ds = steps(self.ex, self.root.declaration)
        self.no = {d.name: i + 1 for i, d in enumerate(self.ds)}
        self.mk = Markup(_suffix_anchors(self.ds))
        self.labels = {d.name: label(d, self.sources) for d in self.ds}

    # -- small parts

    def ref(self, name: str) -> str:
        d = self.ex.declarations[name]
        return (
            f'<a href="#s{self.no[name]}">{self.no[name]}</a>'
            f" <code>{html.escape(d.short)}</code>"
        )

    def where(self, d: Decl) -> str:
        text = f"{Path(d.file).name}:{d.line}" if d.line else Path(d.file).name
        url = self.source_url.format(
            rev=self.rev, file=d.file, line=d.line or 1
        )
        return f'<a class="where" href="{html.escape(url)}">{html.escape(text)}</a>'

    def formula(self, d: Decl) -> str:
        s = d.statement
        if s.startswith(d.display):
            s = d.short.rsplit(".", 1)[-1] + s[len(d.display) :]
        if d.value is not None and d.kind != "theorem":
            s += " :=\n  " + d.value.replace("\n", "\n  ")
        out = f"<pre>{html.escape(s, quote=False)}</pre>"
        if d.fields:
            rows = "".join(
                f"<li><code>{html.escape(n)} : {html.escape(t, quote=False)}</code>"
                + (f" {self.mk.inline(first_sentence(doc))}" if doc else "")
                + "</li>"
                for n, t, doc in d.fields
            )
            out += f'<ul class="fields">{rows}</ul>'
        return out

    def is_theorem(self, d: Decl) -> bool:
        return d.kind == "theorem"

    def is_technical(self, d: Decl) -> bool:
        """A step that the page folds: a `lemma` or an `instance` of the source."""
        return (
            self.labels[d.name] in TECHNICAL and d.name != self.root.declaration
        )

    def rests_on(self, name: str) -> tuple[list[str], list[str]]:
        """The steps of the argument that the proof of a step uses, also by way of technical lemmas, and those
        lemmas."""
        main: set[str] = set()
        tech: set[str] = set()
        stack = [name]
        while stack:
            for u in self.ex.declarations[stack.pop()].uses_body:
                d = self.ex.declarations[u]
                if not self.is_theorem(d):
                    continue
                if not self.is_technical(d):
                    main.add(u)
                elif u not in tech:
                    tech.add(u)
                    stack.append(u)
        main.discard(name)

        def key(u: str) -> int:
            return self.no[u]

        return sorted(main, key=key), sorted(tech, key=key)

    # -- the parts of the page

    def head(self) -> str:
        d = self.ex.declarations[self.root.declaration]
        ad = atlas_doc(d.doc)
        title = (
            ad.label if ad and ad.label else first_sentence(d.doc) or d.short
        )
        kicker = "The argument, generated from the Lean code"
        link = (
            f' · <a href="{html.escape(ad.url)}">{html.escape(ad.key)} in the atlas</a>'
            if ad and ad.url
            else ""
        )
        files = len({x.module for x in self.ds})
        named = {
            leaf.name: leaf
            for x in self.ds
            if self.is_theorem(x)
            for leaf in cited(self.ex, x)[0]
        }
        by_lib = {
            lib: sum(1 for v in named.values() if v.library == lib)
            for lib in _NAMED_LIBRARIES
        }
        foreign = sorted(set(self.root.axioms) - STANDARD_AXIOMS)
        if "sorryAx" in foreign:
            checked = "<strong>Not proved:</strong> the proof contains <code>sorry</code>."
        elif foreign:
            checked = (
                "<strong>Not proved outright:</strong> it depends on the axioms "
                + ", ".join(f"<code>{html.escape(a)}</code>" for a in foreign)
                + "."
            )
        else:
            checked = (
                "Checked by Lean's kernel; it depends on no axiom beyond the three of Lean's logic "
                "(<code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code>)."
            )
        n_tech = sum(1 for x in self.ds if self.is_technical(x))
        n_thm = sum(
            1
            for x in self.ds
            if self.is_theorem(x) and not self.is_technical(x)
        )
        n_def = len(self.ds) - n_thm - n_tech
        return f"""<p class="kicker">{kicker}{link}</p>
<h1>{self.mk.inline(title)}</h1>
{self.formula(d)}
<p class="meta">{checked} The proof passes through {len(self.ds)} declarations of the atlas
in {files} files: {n_thm} theorems, which are the steps of the argument, {n_def} definitions, and {n_tech} technical
lemmas and instances, which are folded. It cites by name {by_lib["TauCeti"]} theorems of TauCeti
and {by_lib["mathlib"]} of mathlib.</p>
<details class="howto"><summary>How to read this page</summary>
<p>Every sentence below is the docstring of a Lean declaration, and every formula is the statement that Lean checked,
printed by Lean. Nothing was written for this page. Lean checked the formulas, and the lines "Proof from" and "By" are
read from the proof itself; the sentences are the words of the author of the proof, and where a sentence names a step
that the proof does not use, the line below it shows that. A step is one
declaration; what happens inside its proof is not told, only what it rests on: earlier steps (by number), and the
theorems of <a href="https://github.com/leanprover-community/mathlib4">mathlib</a> and
<a href="https://github.com/TauCetiProject/TauCeti">TauCeti</a> that it cites. Of those, the ones with a sentence
of their own are named; small lemmas of algebra and logic are counted. A step without a sentence has no docstring
yet. A folded step is one that the Lean file calls a <code>lemma</code> or an <code>instance</code>: a fact about the
encoding (coordinates, base points, compatibilities) that a reader of the mathematics takes for granted.</p></details>"""

    def outline(self) -> str:
        """The proof from the top: each theorem with the lemmas its proof uses, a lemma unfolded where it first
        occurs."""
        shown: set[str] = set()

        def node(name: str, depth: int) -> str:
            d = self.ex.declarations[name]
            sentence = first_sentence(d.doc)
            ad = atlas_doc(d.doc)
            if ad is not None:
                sentence = ad.label
            text = (
                self.mk.inline(sentence)
                if sentence
                else f"<code>{html.escape(d.short)}</code>"
            )
            head = f'<a href="#s{self.no[name]}">{self.no[name]}</a> {text}'
            if name in shown:
                return f'<li>{head} <span class="count">(above)</span></li>'
            shown.add(name)
            kids, tech = self.rests_on(name)
            if tech:
                links = ", ".join(
                    f'<a href="#s{self.no[u]}">{self.no[u]}</a>' for u in tech
                )
                head += f' <span class="count">· technical: {links}</span>'
            if not kids:
                return f"<li>{head}</li>"
            inner = "".join(node(k, depth + 1) for k in kids)
            if depth < 3:
                return f"<li>{head}<ul>{inner}</ul></li>"
            return (
                f"<li>{head}<details{' open' if depth < 5 else ''}><summary>rests on {len(kids)} "
                f"step{'s' if len(kids) > 1 else ''}</summary><ul>{inner}</ul></details></li>"
            )

        return (
            '<h2 id="outline">The proof from the top</h2>\n'
            '<p class="meta">Each line is a step; indented below it are the steps its proof uses. '
            "The numbers lead to the steps; the technical lemmas of a step are named by number only.</p>\n"
            f'<div class="outline"><ul>{node(self.root.declaration, 0)}</ul></div>'
        )

    def step(self, d: Decl) -> str:
        no = self.no[d.name]
        lab = self.labels[d.name]
        is_root = d.name == self.root.declaration
        ad = atlas_doc(d.doc)
        if is_root and ad is not None:
            lab = "The statement of the atlas"
            sentence = f"<p>{self.mk.inline(ad.label)}</p>"
        elif d.doc:
            sentence = self.mk.block(d.doc, shift=3)
        else:
            sentence = '<p class="none">No sentence: this declaration has no docstring.</p>'
        body = sorted(d.uses_body, key=lambda u: self.no[u])
        lemmas = [
            self.ref(u)
            for u in body
            if self.is_theorem(self.ex.declarations[u])
        ]
        defs = [
            self.ref(u)
            for u in body
            if not self.is_theorem(self.ex.declarations[u])
        ]
        notions = [
            self.ref(u)
            for u in sorted(d.uses_statement, key=lambda u: self.no[u])
        ]
        named, rest = cited(self.ex, d) if self.is_theorem(d) else ([], {})
        lines = []
        if self.is_theorem(d):
            if lemmas:
                lines.append(f"<p>Proof from {', '.join(lemmas)}.</p>")
            if notions or defs:
                parts = []
                if notions:
                    parts.append(f"Stated with {', '.join(notions)}")
                if defs:
                    parts.append(f"the proof also uses {', '.join(defs)}")
                text = "; ".join(parts)
                lines.append(
                    f'<p class="count">{text[0].upper()}{text[1:]}.</p>'
                )
        elif notions or lemmas or defs:
            lines.append(
                f'<p class="count">Built from {", ".join(notions + defs + lemmas)}.</p>'
            )
        if named:
            items = "".join(
                f"<li><code>{html.escape(x.name)}</code> "
                f'<span class="lib">({x.library})</span> '
                f"{self.mk.inline(first_sentence(x.doc))}</li>"
                for x in named
            )
            lines.append(f"<p>By</p><ul>{items}</ul>")
        if rest:
            counts = ", ".join(
                f"{n} of {'Lean’s core' if lib == 'Lean' else lib}"
                for lib, n in sorted(rest.items(), key=lambda kv: -kv[1])
            )
            lines.append(
                f'<p class="count">Further lemmas without a sentence: {counts}.</p>'
            )
        cls = "step" + ("" if d.doc else " minor")
        if self.is_technical(d):
            first = first_sentence(d.doc)
            short = (
                self.mk.inline(first)
                if first
                else '<span class="none">no sentence</span>'
            )
            more = sentence if d.doc and d.doc.strip() != first else ""
            return f"""<details class="{cls} tech" id="s{no}">
<summary><span class="no">{no}</span> <span class="kind">{html.escape(lab)}</span>
<code class="name">{html.escape(d.short)}</code> <span class="short">{short}</span></summary>
<div class="sentence">{more}</div>
{self.formula(d)}
<div class="from">{"".join(lines)}<p class="count">{self.where(d)}</p></div>
</details>"""
        return f"""<section class="{cls}" id="s{no}">
<header><span class="no">{no}</span> <span class="kind">{html.escape(lab)}</span>
<code class="name">{html.escape(d.short)}</code> {self.where(d)}</header>
<div class="sentence">{sentence}</div>
{self.formula(d)}
<div class="from">{"".join(lines)}</div>
</section>"""

    def files(self) -> str:
        """The steps, file by file; the headings inside a file are those of its module docstrings."""
        out = ['<h2 id="steps">The steps</h2>']
        by_module: dict[str, list[Decl]] = {}
        for d in self.ds:
            by_module.setdefault(d.module, []).append(d)
        for m, ds in by_module.items():
            mod = self.ex.modules.get(m)
            docs = list(mod.docs) if mod else []
            title = _title(docs[0][1]) if docs else ""
            name = Path(ds[0].file).name
            out.append(
                f'<h3 id="f-{html.escape(m)}">{self.mk.inline(title) if title else html.escape(name)} '
                f'<span class="count">· {html.escape(name)}, steps {self.no[ds[0].name]}'
                f"–{self.no[ds[-1].name]}</span></h3>"
            )
            if docs:
                body = re.sub(
                    r"^# .+$", "", docs[0][1], count=1, flags=re.M
                ).strip()
                if body:
                    out.append(
                        '<details class="about"><summary>About this file</summary>'
                        f"{self.mk.block(body, shift=3)}</details>"
                    )
            later = docs[1:]
            for d in ds:
                pending = []
                while (
                    later
                    and d.first_line is not None
                    and later[0][0] < d.first_line
                ):
                    pending.append(later.pop(0)[1])
                # a heading that no step follows before the next heading of its level is left out
                for i, doc in enumerate(pending):
                    if all(_level(doc) < _level(x) for x in pending[i + 1 :]):
                        out.append(self.mk.block(doc, shift=1))
                out.append(self.step(d))
        return "\n".join(out)

    def leaves(self) -> str:
        """Everything cited from outside, by library, folded."""
        used: dict[str, Leaf] = {}
        for d in self.ds:
            for n in (*d.leaves_statement, *d.leaves_body):
                used[n] = self.ex.leaves[n]
        out = ['<h2 id="cited">Everything used from other libraries</h2>']
        libs = sorted(
            {x.library for x in used.values()},
            key=lambda lib: (
                _NAMED_LIBRARIES.index(lib) if lib in _NAMED_LIBRARIES else 9,
                lib,
            ),
        )
        for lib in libs:
            mine = sorted(
                (x for x in used.values() if x.library == lib),
                key=lambda x: x.name,
            )
            thms = [x for x in mine if x.kind == "theorem"]
            others = [x for x in mine if x.kind != "theorem"]
            items = " ".join(
                f'<code title="{html.escape(first_sentence(x.doc))}">{html.escape(x.name)}</code>'
                for x in thms
            )
            defs = " ".join(
                f"<code>{html.escape(x.name)}</code>" for x in others
            )
            out.append(
                f"<details><summary>{'Lean’s core' if lib == 'Lean' else lib}: {len(thms)} theorems, "
                f"{len(others)} definitions and instances</summary>"
                f"<p>{items}</p><p>{defs}</p></details>"
            )
        return "\n".join(out)

    def html(self, math: MathRenderer) -> str:
        d = self.ex.declarations[self.root.declaration]
        ad = atlas_doc(d.doc)
        title = (ad.key if ad else d.short) + ": the argument"
        body = "\n".join(
            [self.head(), self.outline(), self.files(), self.leaves()]
        )
        page = f"""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="robots" content="noindex">
<title>{html.escape(title)}</title>
<style>{CSS}</style>\x00KATEX\x00</head>
<body>
{body}
<footer>Generated by <code>scripts/argument_page.py</code> from <code>{html.escape(self.root.name)}</code>
at <code>{html.escape(self.rev)}</code>, Lean {html.escape(self.ex.lean)}. Atlas of Spheres.</footer>
</body></html>
"""
        done = self.mk.finish(page, math)
        css = katex_css(done)
        return done.replace(
            "\x00KATEX\x00", f"<style>{css}</style>" if css else ""
        )


def page(
    ex: Export,
    root: str,
    *,
    sources: Sources,
    rev: str,
    math: MathRenderer = plain_math,
    source_url: str = SOURCE_URL,
) -> str:
    """The page of one root of an export."""
    r = next((r for r in ex.roots if root in (r.name, r.declaration)), None)
    if r is None:
        raise KeyError(f"{root} is not a root of the export")
    return Page(ex, r, sources, rev, source_url).html(math)


# ---- command line -----------------------------------------------------------------------------------------------


def _rev() -> str:
    r = subprocess.run(
        ["git", "rev-parse", "--short", "HEAD"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    return r.stdout.strip() or "main"


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    ap.add_argument(
        "statement", nargs="?", help="a key of the atlas or a Lean name"
    )
    ap.add_argument(
        "--list", action="store_true", help="list the proved statements"
    )
    ap.add_argument(
        "--json", type=Path, help="an export to read (else the exporter runs)"
    )
    ap.add_argument("--keep-json", type=Path, help="where to keep the export")
    ap.add_argument(
        "--out", type=Path, help="the page (default: build/argument-KEY.html)"
    )
    ap.add_argument(
        "--rev", help="the commit the links point to (default: HEAD)"
    )
    ap.add_argument(
        "--math",
        choices=["katex", "plain"],
        help="default: katex if node has it",
    )
    args = ap.parse_args(argv)
    known = statements()
    if args.list:
        for s in known:
            if s.proved:
                print(s.name)
        return 0
    if not args.statement:
        ap.error("a statement is needed")
    name = resolve(args.statement, known)
    if args.json:
        ex = load(args.json)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            out = args.keep_json or Path(tmp) / "argument.json"
            run_exporter([name], out)
            ex = load(out)
    math = {"katex": katex_math, "plain": plain_math, None: default_math()}[
        args.math
    ]
    text = page(
        ex, name, sources=read_sources(), rev=args.rev or _rev(), math=math
    )
    target = (
        args.out or ROOT / "build" / f"argument-{name.rsplit('.', 1)[-1]}.html"
    )
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(text, encoding="utf-8")
    print(f"{target}: {len(text.encode()) // 1024} kB")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
