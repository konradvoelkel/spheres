#!/usr/bin/env python3
"""The paper with the proofs (`paper/`): its dependency graph, checked, and everything in it that is generated.

    uv run python scripts/paper.py check     # exit 1 if the graph, the text and the atlas do not fit together
    uv run python scripts/paper.py counts    # how many facts have a complete proof, a sketch, a citation, nothing
    uv run python scripts/paper.py sync      # write `uses` of the hand-written nodes from the references in the text
    uv run python scripts/paper.py build     # write paper/generated/ (never edited, not in git)

The graph is `paper/graph/NN-name.yaml`, one file per chapter, in the order of the chapters; `paper/README.md`
says what the fields mean. The text is `paper/chapters/name.tex`. A statement whose text comes from the atlas
(`text: atlas`) is generated from `data/atlas.yaml`, with its sources, so that nothing is typed twice.
"""

from __future__ import annotations

import argparse
import re
import sys
from collections import Counter
from collections.abc import Iterator, Mapping
from dataclasses import dataclass, field
from functools import cached_property
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

import yaml
from paper_tex import text

ROOT = Path(__file__).resolve().parent.parent
SECTIONS = (
    "rules",
    "map_rules",
    "sequences",
    "families",
    "tables",
    "element_tables",
    "relations",
    "entries",
)
STATES = {
    "complete": "complete proof",
    "sketch": "proof sketch",
    "cited": "cited without proof",
    "computed": "computed by our programs, unrefereed",
    "missing": "proof missing",
}
ORIGINS = {
    "background": "background",
    "literature": "known from the literature",
    "atlas": "concluded by the atlas, unrefereed",
}
KINDS = ("definition", "theorem", "proposition", "lemma", "corollary", "input")
FIELDS = {
    "label",
    "kind",
    "title",
    "atlas",
    "notes",
    "sources",
    "uses",
    "state",
    "origin",
    "lean",
    "text",
    "hypotheses",
    "gap",
}

type Item = Mapping[str, Any]


@dataclass
class Node:
    """One statement of the paper."""

    label: str
    kind: str
    title: str
    chapter: str
    state: str
    origin: str
    atlas: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    sources: list[list[str]] = field(default_factory=list)
    uses: list[str] = field(default_factory=list)
    lean: list[str] = field(default_factory=list)
    hypotheses: str = ""
    gap: str = ""
    text: str = "tex"


@dataclass
class Chapter:
    """One file of the graph and the text that belongs to it."""

    name: str
    title: str
    part: str
    reason: str
    nodes: list[Node]


@dataclass
class Written:
    """What the text of one node refers to and which kind of argument follows it."""

    refs: set[str]
    argument: str


NODE = re.compile(r"\\begin\{node\}\{([^}]+)\}(.*?)\\end\{node\}", re.S)
ARGUMENT = re.compile(
    r"\s*\\begin\{(nodeproof|nodesketch|nodecomputation)\}(.*?)\\end\{\1\}",
    re.S,
)
REFERENCE = re.compile(r"\\nref\{([^}]+)\}")
MENTION = re.compile(r"\\(?:nref|later)\{([^}]+)\}")
CITE = re.compile(r"\\src\{([^}]+)\}")
ORDER = re.compile(r"\\begin\{node\}\{([^}]+)\}|\\generated\{([^}]+)\}")
ARGUMENT_OF = {
    "complete": "nodeproof",
    "sketch": "nodesketch",
    "computed": "nodecomputation",
    "cited": "",
    "missing": "",
}


class Paper:
    """The graph, the text and the atlas, read once."""

    def __init__(self, root: Path = ROOT) -> None:
        self.root = root
        self.dir = root / "paper"

    @cached_property
    def atlas(self) -> dict[str, Any]:
        raw = (self.root / "data/atlas.yaml").read_text(encoding="utf-8")
        data: dict[str, Any] = yaml.load(raw, Loader=yaml.CSafeLoader)
        return data

    @cached_property
    def items(self) -> dict[str, tuple[str, Item]]:
        return {
            x["id"]: (section, x)
            for section in SECTIONS
            for x in self.atlas.get(section, [])
        }

    @cached_property
    def scope(self) -> dict[str, tuple[str, Item]]:
        """The facts with a proof in the literature or by the atlas."""
        return {i: (s, x) for i, (s, x) in self.items.items() if proved(x)}

    @cached_property
    def references(self) -> dict[str, Item]:
        known = {r["id"]: r for r in self.atlas["references"]}
        extra = self.dir / "references.yaml"
        if extra.exists():
            more = yaml.safe_load(extra.read_text(encoding="utf-8")) or []
            known |= {r["id"]: r for r in more}
        return known

    @cached_property
    def chapters(self) -> list[Chapter]:
        return [
            read_chapter(p)
            for p in sorted((self.dir / "graph").glob("[0-9]*.yaml"))
        ]

    @cached_property
    def note_scope(self) -> dict[str, str]:
        path = self.dir / "graph/notes.yaml"
        found: dict[str, str] = yaml.safe_load(path.read_text(encoding="utf-8"))
        return found

    @cached_property
    def nodes(self) -> dict[str, Node]:
        return {n.label: n for c in self.chapters for n in c.nodes}

    def tex(self, chapter: Chapter) -> str:
        path = self.dir / "chapters" / f"{chapter.name}.tex"
        if not path.exists():
            return ""
        return re.sub(r"(?<!\\)%.*", "", path.read_text(encoding="utf-8"))

    def written(self, chapter: Chapter) -> dict[str, Written]:
        found: dict[str, Written] = {}
        tex = self.tex(chapter)
        for m in NODE.finditer(tex):
            body, argument = m.group(2), ""
            if a := ARGUMENT.match(tex, m.end()):
                argument = a.group(1)
                body += a.group(2)
            found[m.group(1)] = Written(
                set(REFERENCE.findall(body)) - {m.group(1)}, argument
            )
        return found


def proved(item: Item) -> bool:
    return bool(item.get("status", "proved") == "proved")


def read_chapter(path: Path) -> Chapter:
    raw = yaml.safe_load(path.read_text(encoding="utf-8"))
    name = path.stem.split("-", 1)[1]
    nodes = []
    for n in raw["nodes"]:
        if unknown := set(n) - FIELDS:
            raise ValueError(f"{path.name}: {n['label']}: {unknown}")
        nodes.append(Node(chapter=name, **n))
    return Chapter(name, raw["title"], raw["part"], raw["reason"], nodes)


def problems(paper: Paper) -> Iterator[str]:
    """Everything that does not fit together, one line each."""
    labels = Counter(n.label for c in paper.chapters for n in c.nodes)
    yield from (f"label {x} is used twice" for x, k in labels.items() if k > 1)
    yield from order_problems(paper)
    for c in paper.chapters:
        for n in c.nodes:
            yield from node_problems(paper, n)
        yield from text_problems(paper, c)
    yield from coverage_problems(paper)


def order_problems(paper: Paper) -> Iterator[str]:
    """A statement uses only earlier ones; so the graph has no cycle."""
    seen: set[str] = set()
    for n in paper.nodes.values():
        for u in n.uses:
            if u not in paper.nodes:
                yield f"{n.label} uses {u}, which does not exist"
            elif u not in seen:
                yield f"{n.label} uses {u}, which comes later"
        seen.add(n.label)


def node_problems(paper: Paper, n: Node) -> Iterator[str]:
    if n.kind not in KINDS:
        yield f"{n.label}: unknown kind {n.kind}"
    if n.state not in STATES or n.origin not in ORIGINS:
        yield f"{n.label}: unknown state or origin"
    yield from (
        f"{n.label}: source {ref} is no reference"
        for ref, _ in n.sources
        if ref not in paper.references
    )
    yield from (
        f"{n.label}: {i} is no proved item of the atlas"
        for i in n.atlas
        if i not in paper.scope
    )
    yield from (
        f"{n.label}: unknown note claim {i}"
        for i in n.notes
        if i not in paper.note_scope
    )
    if n.text == "atlas" and (
        not n.atlas or n.state not in ("cited", "missing")
    ):
        yield f"{n.label}: a generated statement has an atlas id and no proof"
    if n.kind == "definition":
        return
    known = n.sources or n.atlas or (n.state == "sketch" and n.gap)
    if n.state in ("cited", "sketch") and not known:
        yield f"{n.label}: {n.state} without a source"
    if n.state == "missing" and not n.gap:
        yield f"{n.label}: missing, but `gap` does not say what"


def text_problems(paper: Paper, c: Chapter) -> Iterator[str]:
    tex = paper.tex(c)
    if not tex:
        if any(n.text == "tex" for n in c.nodes):
            yield f"chapter {c.name} has no text"
        return
    order = [a or b for a, b in ORDER.findall(tex)]
    wanted = [n.label for n in c.nodes]
    if order != wanted:
        odd = next(
            (a for a, b in zip(order, wanted, strict=False) if a != b),
            "the end",
        )
        yield f"chapter {c.name}: text and graph differ in order at {odd}"
    yield from (
        f"chapter {c.name}: \\src{{{r}}} is no reference"
        for r in CITE.findall(tex)
        if r not in paper.references
    )
    yield from (
        f"chapter {c.name}: reference to {r}, which does not exist"
        for r in MENTION.findall(tex)
        if r not in paper.nodes
    )
    written = paper.written(c)
    for n in c.nodes:
        if n.text == "atlas":
            continue
        w = written.get(n.label)
        if w is None:
            yield f"{n.label} has no text"
            continue
        if w.refs != set(n.uses):
            yield f"{n.label}: `uses` differs from the text by {sorted(w.refs ^ set(n.uses))}"
        if n.kind != "definition" and w.argument != ARGUMENT_OF[n.state]:
            yield f"{n.label}: state {n.state}, but the text has {w.argument or 'no argument'}"


def coverage_problems(paper: Paper) -> Iterator[str]:
    count = Counter(i for n in paper.nodes.values() for i in n.atlas)
    yield from (f"{i} is covered twice" for i, k in count.items() if k > 1)
    yield from (
        f"{i} is covered by no node" for i in paper.scope if i not in count
    )
    claims = {i for n in paper.nodes.values() for i in n.notes}
    yield from (
        f"note claim {i} is covered by no node"
        for i in paper.note_scope
        if i not in claims
    )


def closure(paper: Paper) -> dict[str, set[str]]:
    """For each node the statements without a complete proof here that it rests on."""
    found: dict[str, set[str]] = {}
    for n in paper.nodes.values():
        below = set().union(*(found.get(u, set()) for u in n.uses))
        if n.state != "complete" and n.kind != "definition":
            below.add(n.label)
        found[n.label] = below
    return found


def count_lines(paper: Paper) -> Iterator[str]:
    nodes = [n for n in paper.nodes.values() if n.kind != "definition"]
    defs = len(paper.nodes) - len(nodes)
    yield f"{len(paper.chapters)} chapters, {len(nodes)} statements, {defs} definitions"
    yield f"{sum(len(n.uses) for n in paper.nodes.values())} dependencies"
    states = Counter(n.state for n in nodes)
    yield "statements: " + ", ".join(f"{s} {states[s]}" for s in STATES)
    rests = closure(paper)
    alone = [n for n in nodes if not rests[n.label]]
    yield f"complete, resting on complete proofs only: {len(alone)}"
    yield f"facts of the atlas in scope: {len(paper.scope)}"
    facts = Counter(n.state for n in nodes for _ in n.atlas)
    yield "  " + ", ".join(f"{s} {facts[s]}" for s in STATES)
    for section in SECTIONS:
        here = Counter(
            n.state
            for n in nodes
            for i in n.atlas
            if i in paper.scope and paper.scope[i][0] == section
        )
        parts = ", ".join(f"{s} {here[s]}" for s in STATES if here[s])
        yield f"  {section}: {parts}"
    own = Counter(
        n.state for n in nodes for i in n.atlas if concluded(paper, i)
    )
    yield "  concluded by the atlas: " + ", ".join(
        f"{s} {own[s]}" for s in STATES if own[s]
    )
    claims = Counter(n.state for n in nodes for _ in n.notes)
    yield (
        f"claims of the research notes: {len(paper.note_scope)}: "
        + ", ".join(f"{s} {claims[s]}" for s in STATES if claims[s])
    )


def concluded(paper: Paper, item: str) -> bool:
    return item in paper.scope and bool(paper.scope[item][1].get("conclusion"))


def sync(paper: Paper) -> None:
    """Write `uses` from the text; everything else in the graph stays."""
    from ruamel.yaml import YAML
    from ruamel.yaml.comments import CommentedSeq

    rt = YAML()
    rt.width = 110
    rt.indent(mapping=2, sequence=4, offset=2)
    for path in sorted((paper.dir / "graph").glob("[0-9]*.yaml")):
        chapter = read_chapter(path)
        written = paper.written(chapter)
        raw = rt.load(path.read_text(encoding="utf-8"))
        position = {x: k for k, x in enumerate(paper.nodes)}
        for n in raw["nodes"]:
            if (w := written.get(n["label"])) is None:
                continue
            uses = CommentedSeq(
                sorted(w.refs, key=lambda x: position.get(x, 0))
            )
            uses.fa.set_flow_style()
            if uses:
                n["uses"] = uses
            else:
                n.pop("uses", None)
        with path.open("w", encoding="utf-8") as f:
            rt.dump(raw, f)


def statement(paper: Paper, n: Node) -> str:
    """The text of a generated node: the atlas's statement and its hypotheses."""
    parts = []
    for i in n.atlas:
        _, x = paper.scope[i]
        body = text(x.get("statement") or x["title"], paper.nodes, paper.items)
        parts.append(body + condition(x))
    if len(parts) == 1:
        return parts[0]
    rows = "\n".join(rf"\item {p}" for p in parts)
    return f"\\begin{{itemize}}\n{rows}\n\\end{{itemize}}"


def condition(x: Item) -> str:
    """The exact range, in the notation of the data."""
    if not x.get("where"):
        return ""
    return rf"\par\noindent\emph{{Range:}} \range{{{code(str(x['where']))}}}"


def code(s: str) -> str:
    return re.sub(r"([%&#_$])", r"\\\1", s).replace("^", r"\^{}")


def sources(paper: Paper, n: Node) -> list[tuple[str, str]]:
    found = [(str(r), str(loc or "")) for r, loc in n.sources]
    for i in n.atlas:
        for c in paper.scope[i][1].get("citations", []):
            pair = (c["ref"], str(c.get("locator") or "not read"))
            if pair not in found:
                found.append(pair)
    return found


def info(paper: Paper, n: Node) -> str:
    """The line under a statement: state, origin, Lean, atlas, sources."""
    bits = [STATES[n.state]] if n.kind != "definition" else ["definition"]
    if n.kind != "definition":
        bits.append(ORIGINS[n.origin])
    if n.lean:
        names = ", ".join(rf"\leanname{{{code(x)}}}" for x in n.lean)
        bits.append(f"proved in Lean: {names}")
    line = "; ".join(bits) + "."
    if n.hypotheses:
        line += f" Base and conventions: {text(n.hypotheses, {}, {})}."
    if n.gap:
        line += f" Missing: {text(n.gap, {}, {})}."
    if n.atlas:
        ids = ", ".join(rf"\atlasid{{{code(x)}}}" for x in n.atlas[:12])
        more = len(n.atlas) - 12
        line += (
            f" Atlas: {ids}" + (f" and {more} more" if more > 0 else "") + "."
        )
    if len(n.atlas) <= 12 and (src := sources(paper, n)):
        cites = "; ".join(
            rf"\cite{{{r}}}" + (f", {text(loc, {}, {})}" if loc else "")
            for r, loc in src
        )
        line += f" Sources: {cites}."
    return line


def build(paper: Paper) -> None:
    import paper_appendix

    out = paper.dir / "generated"
    out.mkdir(exist_ok=True)
    rows, bodies = [], []
    for n in paper.nodes.values():
        rows.append(
            rf"\declarenode{{{n.label}}}{{{n.kind.capitalize()}}}"
            rf"{{{text(n.title, {}, {})}}}{{{info(paper, n)}}}"
        )
        if n.text == "atlas":
            bodies.append(
                rf"\declaretext{{{n.label}}}{{{statement(paper, n)}}}"
            )
    write(out / "nodes.tex", rows)
    write(out / "statements.tex", bodies)
    write(out / "chapters.tex", chapter_lines(paper))
    write(
        out / "counts.tex",
        [text(x, {}, {}) + r"\par" for x in count_lines(paper)],
    )
    paper_appendix.build(paper, out)


def chapter_lines(paper: Paper) -> list[str]:
    lines, part = [], ""
    for c in paper.chapters:
        if c.part != part:
            part = c.part
            lines.append(rf"\part{{{text(part, {}, {})}}}")
        lines.append(rf"\chapter{{{text(c.title, {}, {})}}}")
        lines.append(rf"\chapterreason{{{text(c.reason, {}, {})}}}")
        if paper.tex(c):
            lines.append(rf"\input{{chapters/{c.name}}}")
        else:
            lines.extend(rf"\generated{{{n.label}}}" for n in c.nodes)
    return lines


def write(path: Path, lines: list[str]) -> None:
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    parser.add_argument("what", choices=["check", "counts", "sync", "build"])
    what = parser.parse_args().what
    paper = Paper()
    if what == "check":
        found = list(problems(paper))
        print("\n".join(found) or f"{len(paper.nodes)} nodes, no problem")
        return bool(found)
    if what == "counts":
        print("\n".join(count_lines(paper)))
    elif what == "sync":
        sync(paper)
    else:
        build(paper)
    return 0


if __name__ == "__main__":
    sys.exit(main())
