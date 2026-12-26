#!/usr/bin/env python3
"""A local folder with one PDF (or DjVu) per work cited in data/atlas.yaml, an index of it, and a list of the papers
on this machine that the atlas does not use.

    uv run python scripts/literature/pdf_library.py FOLDER            # dry run: what would change
    uv run python scripts/literature/pdf_library.py FOLDER --write    # copy new files, write the index and the list

The files are copyrighted and the index names local paths: the folder stays outside every git checkout (the program
refuses one inside) and is never published. Files are only ever copied into it; the places they come from are read,
never changed. What the folder holds:

    settings.yaml    by hand: `sources` (folders searched for papers, best copy first), `campaign` (the literature
                     campaign's papers.jsonl, optional), `not_literature` (patterns of paths that are not papers)
    choices.yaml     by hand, after looking at the first page: reference -> `{sha256: …, version: v1, note: …}`, or
                     `{none: personal | web | fetch, note: …}` for a work without a file; `also: {SHA-256: which}` adds
                     a second version that was read
    judgements.yaml  by hand: SHA-256 (first 16 digits) -> `{group, rank, title, why}` for papers the atlas does not use
    INDEX.md, index.json        the cited works, with and without a file
    NOT-IN-ATLAS.md, not-in-atlas.json   the other papers: looked at by the campaign, never looked at, off topic
    scan.json        what is known of every file found, so that a later run reads only new ones

A reference with an arXiv number finds its file by itself (the number, and title or authors on the first page); every
other one needs a line in choices.yaml, and the program prints the files that could be it.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import shutil
import sys
from collections import defaultdict
from collections.abc import Iterator
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from ruamel.yaml import YAML

from literature.names import norm_arxiv, title_key
from literature.shelf import (
    Scan,
    arxiv_of,
    file_name,
    match_arxiv,
    opens_with,
    scan,
    sha256,
    squeeze,
    suggestions,
    version_read,
)

ROOT = Path(__file__).resolve().parents[2]
ATLAS = ROOT / "data" / "atlas.yaml"

# What a paper on the atlas's subjects says on its first pages, with a weight.
TOPIC = {
    r"homotopy (groups?|sheaves) of (the )?(motivic )?(n-?)?spheres?|groups? of spheres": 6,
    r"stable stems?|\d+-stems?\b|stable homotopy groups?|stable homotopy of spheres": 5,
    r"motivic (stable )?(homotopy|sphere)|(sphere|motivic) spectrum|motivic adams": 4,
    r"a ?1 ?-?(homotopy|connected|connectivity)|punctured affine|milnor-?\s?witt|chow-?\s?witt": 4,
    r"hopf invariant|hopf maps?|hopf construction|kervaire invariant|toda brackets?": 4,
    r"j-?\s?homomorphism|image of j\b|ehp|iterated suspension|freudenthal|whitehead product": 4,
    r"adams(-?\s?novikov)? spectral sequence|unstable adams|steenrod algebra": 3,
    r"homotopy groups? of (the )?(compact |classical |simple |exceptional )?(lie|rotation|orthogonal|unitary|symplectic|classical)": 5,
    r"stiefel manifolds?|bott periodicity|classical groups|vector fields on spheres": 3,
    r"equivariant (stable )?(homotopy|stems?|sphere)|g-spectra|ro\(g\)": 3,
    r"etale (homotopy|realization|cobordism)|real realization|complex realization": 4,
    r"chromatic|morava|topological modular forms|\btmf\b|v ?1-periodic|goodwillie": 2,
    r"unstable homotopy|homotopy groups|loop spaces?|suspension|framed (manifold|cobordism|correspond)": 2,
    r"motivic cohomology|algebraic cobordism|slice filtration|hermitian k-theory|witt groups?": 2,
}
ON_TOPIC = 5
# The end of a name this program gives: the reference, and which other version it is.
KEYED = re.compile(r"\[\w+(, [^\]]+)?\]\.\w+$")


def load(path: Path) -> Any:
    if not path.exists():
        return {}
    return YAML(typ="safe").load(path.read_text(encoding="utf-8")) or {}


def cited_by(atlas: dict[str, Any], keys: set[str]) -> dict[str, list[str]]:
    """Reference -> the items that cite it (`section/id`), from every field that holds a reference's id."""

    def strings(x: Any) -> Iterator[str]:
        if isinstance(x, str):
            yield x
        elif isinstance(x, dict):
            for v in x.values():
                yield from strings(v)
        elif isinstance(x, list):
            for v in x:
                yield from strings(v)

    out: dict[str, set[str]] = defaultdict(set)
    for section, items in atlas.items():
        if section == "references" or not isinstance(items, list | dict):
            continue
        rows = items if isinstance(items, list) else list(items.values())
        for n, item in enumerate(rows):
            name = item.get("id", n) if isinstance(item, dict) else n
            for s in strings(item):
                for key in {s} & keys or set(re.findall(r"`(\w+)`", s)) & keys:
                    out[key].add(f"{section}/{name}")
    return {k: sorted(v) for k, v in out.items()}


def choose(
    refs: list[dict[str, Any]], files: Scan, choices: dict[str, Any]
) -> tuple[dict[str, str], dict[str, list[str]]]:
    """Reference -> SHA-256 of its file, and for the others the files that could be it."""
    chosen: dict[str, str] = {}
    open_: dict[str, list[str]] = {}
    for ref in refs:
        key, choice = ref["id"], choices.get(ref["id"]) or {}
        if want := str(choice.get("sha256") or ""):
            if sha := find_sha(files, want):
                chosen[key] = sha
            else:
                open_[key] = []
        elif choice.get("none"):
            continue
        elif sha := match_arxiv(ref, files):
            chosen[key] = sha
        else:
            open_[key] = suggestions(ref, files)
    return chosen, open_


def find_sha(files: Scan, start: str) -> str | None:
    """The one file whose SHA-256 begins so (12 digits at least), or None if it is not here."""
    hits = [s for s in files if s.startswith(start)]
    if len(start) < 12 or len(hits) > 1:
        raise SystemExit(f"pdf_library: SHA-256 {start} is ambiguous")
    return hits[0] if hits else None


def other_version(
    ref: dict[str, Any], files: Scan, start: str, label: str
) -> dict[str, Any]:
    """A second file of a work that was read too: the preprint beside the printed paper, a correction."""
    sha = find_sha(files, start)
    if not sha:
        raise SystemExit(f"pdf_library: {ref['id']}: {start} is not here")
    f = files[sha]
    return {
        "file": file_name(ref, f".{f['kind']}", label),
        "sha256": sha,
        "pages": f["pages"],
        "copied_from": next(iter(f["paths"])),
        "what": label,
    }


def index_rows(
    refs: list[dict[str, Any]],
    files: Scan,
    chosen: dict[str, str],
    choices: dict[str, Any],
    cites: dict[str, list[str]],
) -> list[dict[str, Any]]:
    rows = []
    for ref in refs:
        key, choice = ref["id"], choices.get(ref["id"]) or {}
        row: dict[str, Any] = {
            "key": key,
            "authors": ref["authors"],
            "year": ref["year"],
            "title": ref["title"],
            "arxiv": norm_arxiv(ref.get("arxiv")) or None,
            "doi": ref.get("doi"),
            "url": ref.get("url"),
            "not_seen": bool(ref.get("not_seen")),
            "cited_by": cites.get(key, []),
            "note": choice.get("note"),
        }
        if sha := chosen.get(key):
            f = files[sha]
            paths = list(f["paths"])
            version = choice.get("version") or arxiv_of(f)[1]
            read = version_read(ref)
            row |= {
                "file": file_name(ref, f".{f['kind']}"),
                "sha256": sha,
                "pages": f["pages"],
                "copied_from": paths[0],
                "other_copies": paths[1:],
                "version": f"arXiv {version}" if version else None,
                "version_in_atlas_note": f"arXiv {read}" if read else None,
                "also": [
                    other_version(ref, files, start, label)
                    for start, label in (choice.get("also") or {}).items()
                ],
            }
        else:
            row |= {"file": None, "why_none": choice.get("none") or "fetch"}
        rows.append(row)
    return rows


def copy_files(
    folder: Path, rows: list[dict[str, Any]], write: bool
) -> list[str]:
    """Bring the folder's files in line with the index; one line for each change. A file that is replaced or no
    longer wanted is moved to `superseded/`, never deleted."""
    wanted = {f["file"]: f for r in rows if r["file"] for f in (r, *r["also"])}
    here = {
        path.name: sha256(path)
        for path in sorted(folder.iterdir())
        if path.is_file() and KEYED.search(path.name)
    }
    said = []
    spare = {
        sha: name
        for name, sha in here.items()
        if name not in wanted or wanted[name]["sha256"] != sha
    }
    for sha, name in list(spare.items()):
        new = next((n for n in wanted if wanted[n]["sha256"] == sha), None)
        if new and new not in here:
            del spare[sha]
            here[new] = sha
            said.append(f"renamed: {name} -> {new}")
            if write:
                (folder / name).rename(folder / new)
        else:
            said.append(f"superseded: {name}")
            if write:
                (folder / "superseded").mkdir(exist_ok=True)
                (folder / name).rename(
                    folder / "superseded" / f"{sha[:12]} {name}"
                )
    for name, f in wanted.items():
        if here.get(name) == f["sha256"]:
            continue
        said.append(f"new: {name}")
        if write:
            part = folder / (name + ".part")
            shutil.copyfile(f["copied_from"], part)
            if sha256(part) != f["sha256"]:
                raise SystemExit(f"pdf_library: {name} changed on the way")
            part.rename(folder / name)
    return said


# -- the papers the atlas does not use


def guess_title(f: dict[str, Any]) -> str:
    """The title as the file's name, its metadata or its first lines give it."""
    for path in f["paths"]:
        if len(parts := Path(path).stem.split(" - ")) >= 3:
            return parts[-1].strip()
    meta = f["title"]
    if len(title_key(meta).split()) >= 3 and not re.search(
        r"\.(dvi|tex|pdf|doc|ps)|untitled|microsoft|^PII", meta, re.I
    ):
        return str(meta)
    lines = [" ".join(x.split()) for x in f["text"][:1500].splitlines()]
    lines = [x for x in lines if len(re.findall(r"[^\W\d_]{3,}", x)) >= 2]
    return " ".join(lines[:2])[:140] or Path(next(iter(f["paths"]))).stem


def topic_score(f: dict[str, Any]) -> int:
    text = title_key(f["text"][:4000] + " " + f["title"])
    text += " " + f["text"][:4000].lower()
    text += " " + " ".join(Path(p).stem.lower() for p in f["paths"])
    return sum(w for rx, w in TOPIC.items() if re.search(rx, text))


def campaign_record(
    f: dict[str, Any], papers: list[dict[str, Any]]
) -> dict[str, Any] | None:
    """The campaign's record of a file, by arXiv number, or by title and first author; the longest title wins."""
    if number := arxiv_of(f)[0]:
        return next((p for p in papers if p.get("arxiv") == number), None)
    hits = [p for p in papers if opens_with(f, p)]
    return max(hits, key=lambda p: len(p["title"]), default=None)


def others(
    refs: list[dict[str, Any]],
    files: Scan,
    chosen: dict[str, str],
    papers: list[dict[str, Any]],
    also: set[str],
    skip: list[str],
    judgements: dict[str, Any],
) -> list[dict[str, Any]]:
    """Every file that is not an atlas reference, with its group: `cited` (another copy or version of a cited work),
    `campaign`, `new` (on topic, never looked at), `off`, `not_literature`. Copies of one work are one row."""
    used = set(chosen.values()) | also
    cited = {n: r["id"] for r in refs if (n := norm_arxiv(r.get("arxiv")))}
    by_sha = {p["fetched"]["sha256"]: p for p in papers if p.get("fetched")}
    patterns = [re.compile(s) for s in skip]
    rows: dict[str, dict[str, Any]] = {}
    for sha, f in files.items():
        if sha in used:
            continue
        paths = list(f["paths"])
        row: dict[str, Any] = {
            "sha256": [sha],
            "paths": paths,
            "pages": f["pages"],
            "title": guess_title(f),
            "score": topic_score(f),
        }
        record = by_sha.get(sha)
        key = cited.get(arxiv_of(f)[0]) or next(
            (r["id"] for r in refs if not record and opens_with(f, r)), None
        )
        if all(any(rx.search(p) for rx in patterns) for p in paths):
            row["group"] = "not_literature"
        elif key:
            row |= {"group": "cited", "same_work_as": key}
        elif record := record or campaign_record(f, papers):
            row |= {
                "group": "campaign",
                "title": record["title"],
                "authors": record.get("authors"),
                "year": record.get("year"),
                "campaign_id": record["id"],
                "state": record.get("state"),
                "relevance": record.get("relevance"),
            }
        else:
            row["group"] = "new" if row["score"] >= ON_TOPIC else "off"
        row |= judgements.get(sha[:16]) or {}
        row["judged"] = sha[:16] in judgements
        same = row.get("campaign_id") or squeeze(row["title"])[:60] or sha
        if row["group"] == "not_literature":
            same = sha
        if old := rows.get(same):
            old["sha256"].append(sha)
            old["paths"] += paths
            if row["judged"] and not old["judged"]:
                kept = {k: old[k] for k in ("sha256", "paths")}
                old |= row | kept
        else:
            rows[same] = row
    return sorted(
        rows.values(),
        key=lambda r: (
            r["group"],
            r.get("rank") or 999,
            -r["score"],
            r["title"],
        ),
    )


# -- the two pages for people


def cell(x: Any) -> str:
    return " ".join(str(x if x is not None else "").split()).replace("|", "\\|")


def index_page(rows: list[dict[str, Any]], day: str) -> str:
    have = [r for r in rows if r["file"]]
    none = [r for r in rows if not r["file"]]
    out = [
        "# Works cited in the Atlas of Spheres",
        "",
        f"{day}, from `data/atlas.yaml`: {len(rows)} works, {len(have)} with a file here, {len(none)} without.",
        (
            "Written by `scripts/literature/pdf_library.py`; edit `choices.yaml`, not this page. Copyrighted files and local paths:"
            " do not publish, do not add to git."
        ),
        "",
        "## Without a file",
        "",
        "| Reference | Work | Where it is | Cited by | Remark |",
        "|---|---|---|---|---|",
    ]
    kinds = {"personal": "an e-mail", "web": "a web page", "fetch": "to fetch"}
    for r in none:
        link = f"https://arxiv.org/abs/{r['arxiv']}" if r["arxiv"] else r["url"]
        link = link or (f"https://doi.org/{r['doi']}" if r["doi"] else "")
        where = "on arXiv" if r["arxiv"] else kinds[r["why_none"]]
        work = f"{', '.join(r['authors'])}, {r['title']} ({r['year']})"
        out.append(
            f"| `{r['key']}` | {cell(work)} | {where} {link} | {len(r['cited_by'])} | {cell(r['note'])} |"
        )
    out += [
        "",
        "## With a file",
        "",
        (
            "Version: the arXiv version of the file. Cited by: number of items and the first ones; all are in"
            " `index.json`."
        ),
        "",
        "| Reference | File | Version | Pages | SHA-256 | Cited by | Copied from | Remark |",
        "|---|---|---|---|---|---|---|---|",
    ]
    for r in sorted(have, key=lambda r: r["file"].lower()):
        by = ", ".join(r["cited_by"][:3]) + (
            ", …" if len(r["cited_by"]) > 3 else ""
        )
        out.append(
            f"| `{r['key']}` | [{cell(r['file'])}](<{r['file']}>) | {r['version'] or ''} | {r['pages']}"
            f" | `{r['sha256'][:16]}` | {len(r['cited_by'])}: {by} | `{cell(r['copied_from'])}` | {cell(r['note'])} |"
        )
        out += [
            f"| | [{cell(f['file'])}](<{f['file']}>) | | {f['pages']} | `{f['sha256'][:16]}` | |"
            f" `{cell(f['copied_from'])}` | {cell(f['what'])} |"
            for f in r["also"]
        ]
    return "\n".join(out) + "\n"


def others_page(rows: list[dict[str, Any]], day: str) -> str:
    by: dict[str, list[dict[str, Any]]] = defaultdict(list)
    for r in rows:
        by[r["group"]].append(r)
    new = by["new"]
    out = [
        "# Papers here that the atlas does not cite",
        "",
        f"{day}. Copies of one work are counted once. Written by `scripts/literature/pdf_library.py`; edit `judgements.yaml`.",
        "",
        "| Group | Works |",
        "|---|---|",
        f"| On topic, never looked at | {len(new)} |",
        f"| Read or triaged by the campaign, not cited | {len(by['campaign'])} |",
        f"| Off topic | {len(by['off'])} |",
        f"| Other copies, versions or reviews of cited works | {len(by['cited'])} |",
        f"| Not literature (own notes, teaching, talks, forms) | {len(by['not_literature'])} |",
        "",
        "## On topic, never looked at",
        "",
        "Ranked by how likely the paper adds something to the atlas.",
        "",
        "| # | Work | Why | File |",
        "|---|---|---|---|",
    ]
    out += [
        f"| {r['rank']} | {cell(r['title'])} | {cell(r.get('why'))} | `{cell(r['paths'][0])}` |"
        for r in new
        if r["judged"]
    ]
    if fresh := [r for r in new if not r["judged"]]:
        out += ["", f"### Not judged yet ({len(fresh)})", ""]
        out += [
            f"- {cell(r['title'])} (score {r['score']}): `{r['paths'][0]}`"
            for r in fresh
        ]
    out += ["", "## Read or triaged by the campaign, not cited", ""]
    unread = [
        r
        for r in by["campaign"]
        if r["state"] in {"triaged", "unavailable", "new"}
    ]
    order = {"high": 0, "medium": 1, "low": 2}
    for name, part in (
        ("Triaged but not read, although a file is here", unread),
        (
            "Read, or skipped after triage",
            [r for r in by["campaign"] if r not in unread],
        ),
    ):
        out += [f"### {name} ({len(part)})", ""]
        out += ["| Relevance | State | Work | File |", "|---|---|---|---|"]
        out += [
            f"| {r['relevance'] or ''} | {r['state']} | {cell(', '.join(r['authors'] or []))}: {cell(r['title'])}"
            f" ({r['year']}) | `{cell(r['paths'][0])}` |"
            for r in sorted(
                part,
                key=lambda r: (
                    order.get(r["relevance"], 3),
                    r["title"].lower(),
                ),
            )
        ]
        out.append("")
    return "\n".join(out)


def in_checkout(folder: Path) -> bool:
    return any((p / ".git").exists() for p in (folder, *folder.parents))


def write_json(path: Path, data: Any) -> None:
    text = json.dumps(data, ensure_ascii=False, indent=1) + "\n"
    part = path.with_name(path.name + ".part")
    part.write_text(text, encoding="utf-8")
    part.replace(path)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    ap.add_argument("folder", type=Path)
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--atlas", type=Path, default=ATLAS)
    args = ap.parse_args(argv)
    folder: Path = args.folder.resolve()
    if not folder.is_dir():
        raise SystemExit(f"pdf_library: no such folder: {folder}")
    if in_checkout(folder):
        raise SystemExit(
            "pdf_library: the folder is inside a git checkout; copyrighted files must not get there"
        )
    settings = load(folder / "settings.yaml")
    sources = [Path(s).expanduser() for s in settings.get("sources") or []]
    if gone := [str(s) for s in sources if not s.is_dir()]:
        raise SystemExit(f"pdf_library: not there: {', '.join(gone)}")

    atlas = load(args.atlas)
    refs = atlas["references"]
    choices = load(folder / "choices.yaml")
    cache = folder / "scan.json"
    old = json.loads(cache.read_text("utf-8")) if cache.exists() else {}
    files = scan(sources, old)
    if args.write:
        write_json(cache, files)
    chosen, open_ = choose(refs, files, choices)
    rows = index_rows(
        refs, files, chosen, choices, cited_by(atlas, {r["id"] for r in refs})
    )
    for line in copy_files(folder, rows, args.write):
        print(line)
    for key, hits in open_.items():
        print(f"no file: {key}; could be: {', '.join(hits) or 'nothing here'}")
        for sha in hits[:5]:
            print(f"    {sha[:16]}  {next(iter(files[sha]['paths']))}")
    for r in rows:
        if (
            r["file"]
            and (r["version_in_atlas_note"] or r["version"]) != r["version"]
        ):
            print(
                f"version: {r['key']}: read {r['version_in_atlas_note']}, here {r['version']}"
            )

    papers = []
    if settings.get("campaign"):
        state = Path(settings["campaign"]).expanduser()
        papers = [json.loads(x) for x in state.read_text("utf-8").splitlines()]
    rest = others(
        refs,
        files,
        chosen,
        papers,
        {f["sha256"] for r in rows if r["file"] for f in r["also"]},
        settings.get("not_literature") or [],
        load(folder / "judgements.yaml"),
    )
    day = dt.datetime.now().astimezone().date().isoformat()
    if args.write:
        write_json(folder / "index.json", {"date": day, "works": rows})
        write_json(folder / "not-in-atlas.json", {"date": day, "works": rest})
        (folder / "INDEX.md").write_text(index_page(rows, day), "utf-8")
        (folder / "NOT-IN-ATLAS.md").write_text(others_page(rest, day), "utf-8")
    have = sum(bool(r["file"]) for r in rows)
    fresh = sum(r["group"] == "new" and not r["judged"] for r in rest)
    print(
        f"{len(rows)} cited works: {have} with a file, {len(rows) - have} without;"
        f" {fresh} papers on topic not judged yet"
        + ("" if args.write else " (dry run; --write applies it)")
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
