"""The generated appendices of the paper: tables, index, open statements, bibliography (`scripts/paper.py`)."""

from __future__ import annotations

import re
from collections.abc import Iterator, Mapping
from pathlib import Path
from typing import TYPE_CHECKING, Any

from paper_tex import text

if TYPE_CHECKING:
    from paper import Paper

type Item = Mapping[str, Any]


def build(paper: Paper, out: Path) -> None:
    write(out / "tables.tex", tables(paper))
    write(out / "index.tex", index(paper))
    write(out / "open.tex", open_statements(paper))
    write(out / "bibliography.tex", bibliography(paper))


def write(path: Path, lines: Iterator[str]) -> None:
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def tables(paper: Paper) -> Iterator[str]:
    """Every value of the tables, in the order of the data."""
    for section in ("tables", "element_tables"):
        for x in paper.atlas[section]:
            if x["id"] not in paper.scope:
                continue
            yield rf"\tablehead{{{esc(x['id'])}}}{{{text(x['title'], {}, {})}}}"
            rows = x.get("cells") or x.get("elements")
            yield ";\n".join(cell(r) for r in rows) + r".\par"
    yield r"\tablehead{relations}{Products and brackets in the stable stems}"
    yield (
        ";\n".join(
            text(x["title"], {}, {})
            for x in paper.atlas["relations"]
            if x["id"] in paper.scope
        )
        + r".\par"
    )


def cell(row: Item) -> str:
    at = {**row.get("target", {}), **row.get("source", {})}
    where = ", ".join(f"{k}={v}" for k, v in at.items())
    if "name" in row:
        return rf"$({where})$ ${row['name']}$ of order {row.get('order', '?')}"
    value = row.get("value") or {}
    latex = value.get("latex") if isinstance(value, Mapping) else None
    if latex is None and isinstance(value, Mapping):
        latex = r"\text{" + esc(str(value.get("plain", value))) + "}"
    return rf"$({where})\colon {latex}$"


def esc(s: str) -> str:
    return re.sub(r"([%&#_$])", r"\\\1", s).replace("^", r"\^{}")


def index(paper: Paper) -> Iterator[str]:
    where = {i: n for n in paper.nodes.values() for i in n.atlas}
    for i in sorted(paper.scope):
        n = where.get(i)
        target = rf"\nref{{{n.label}}} ({n.state})" if n else "not covered"
        yield rf"\atlasid{{{esc(i)}}}: {target}\par"


def open_statements(paper: Paper) -> Iterator[str]:
    """What the atlas holds as open, conjectured or only announced, never with a proof."""
    for i, (_, x) in paper.items.items():
        if i in paper.scope:
            continue
        cites = "; ".join(
            rf"\cite{{{c['ref']}}}" for c in x.get("citations", [])
        )
        body = text(x.get("statement") or x["title"], {}, paper.items)
        body = body.replace(
            r",\,", r",\,\allowbreak "
        )  # long lists in formulas
        yield rf"\openitem{{{esc(i)}}}{{{esc(x['status'])}}}{{{body}}}{{{cites}}}"


def bibliography(paper: Paper) -> Iterator[str]:
    """Every reference that a source or the text of the paper names."""
    used = set(re.findall(r"\\cite\{([^}]+)\}", all_text(paper)))
    used |= set(re.findall(r"\\src\{([^}]+)\}", all_text(paper)))
    yield r"\begin{thebibliography}{99}"
    for r in sorted(paper.references.values(), key=sort_key):
        if r["id"] not in used:
            continue
        bits = [", ".join(r["authors"]), text(r["title"], {}, {})]
        venue = r.get("venue") or ("preprint" if r.get("arxiv") else "")
        if venue:
            volume = f" {r['volume']}" if r.get("volume") else ""
            pages = f", {r['pages']}" if r.get("pages") else ""
            bits.append(text(f"{venue}{volume} ({r['year']}){pages}", {}, {}))
        else:
            bits.append(str(r["year"]))
        for key, base in (
            ("doi", "https://doi.org/"),
            ("arxiv", "https://arxiv.org/abs/"),
        ):
            if r.get(key):
                bits.append(rf"\url{{{base}{r[key]}}}")
        label = text(short(r), {}, {})
        yield rf"\bibitem[{label}]{{{r['id']}}} {'. '.join(bits)}."
    yield r"\end{thebibliography}"


def short(r: Item) -> str:
    names = [a.split()[-1] for a in r["authors"]]
    who = names[0] if len(names) == 1 else "".join(n[0] for n in names[:5])
    return f"{who} {r['year']}"


def sort_key(r: Item) -> tuple[str, int, str]:
    return (r["authors"][0].split()[-1], int(r["year"]), r["id"])


def all_text(paper: Paper) -> str:
    folder = paper.dir
    files = [*folder.glob("chapters/*.tex"), *folder.glob("generated/*.tex")]
    return "\n".join(
        p.read_text(encoding="utf-8")
        for p in files
        if p.name != "bibliography.tex"
    )
