#!/usr/bin/env python3
"""Literature campaign for the Atlas of Spheres (research/literature/README.md).

    uv run python scripts/lit.py status            what is done, what is next
    uv run python scripts/lit.py next              the one job to do now (read it, do it)
    uv run python scripts/lit.py init              authors from seeds.yaml (idempotent)
    uv run python scripts/lit.py crawl SLUG        an author's arXiv papers (network)
    uv run python scripts/lit.py triage-batch [N]  papers waiting for triage
    uv run python scripts/lit.py triage ID REL "why"   REL: high|medium|low|none
    uv run python scripts/lit.py start ID          claim, fetch, extract text, brief (network)
    uv run python scripts/lit.py grep ID [REGEX]   statement lines with their PDF page
    uv run python scripts/lit.py page ID N         one PDF page of the extracted text
    uv run python scripts/lit.py cell ATLAS k=v..  what the atlas holds at a cell
    uv run python scripts/lit.py vocab             atlas, base and technique ids
    uv run python scripts/lit.py check ID          validate findings, anchor quotes, queue cites,
                                                   draft the proposal, close the paper
    uv run python scripts/lit.py release ID        drop a claim (paper back to triaged)
    uv run python scripts/lit.py reopen ID "why"   a checked paper back to triaged, findings kept
    uv run python scripts/lit.py refuses ID "why"  a paper that language models are not to read (paper id or arXiv
                                                   number); with --cleared, on Konrad's word: it may be read
    uv run python scripts/lit.py library           works without an arXiv version
    uv run python scripts/lit.py note "text"       a line in LOG.md
    uv run python scripts/lit.py sync-leads [--write]  match leads/leads.yaml to papers: hold back papers
                                                   whose lead is used/queued/taken/rejected/deferred,
                                                   write each lead's campaign_state (dry run by default)
    uv run python scripts/lit.py backup [DEST]     dated snapshot of this directory into DEST (or
                                                   $LIT_BACKUP_DIR), newest 20 kept, needs 1 GB free

State: research/literature/{papers,authors}.jsonl, written only by this tool. Downloads go to
LIT_CACHE (default: the first writable of the `cache` list in seeds.yaml) and are never executed.
"""

from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import fcntl
import hashlib
import json
import re
import subprocess
import sys
import urllib.error
from collections import Counter
from collections.abc import Callable, Iterable, Iterator
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from literature import arxiv
from literature.backup import BACKUP_KEEP, BACKUP_MIN_FREE, cmd_backup
from literature.campaign import LIT, ROOT, Campaign, now, today
from literature.findings import cmd_check, load_atlas
from literature.leads import cmd_sync_leads, held_back
from literature.names import author_slug
from literature.notices import REASON
from literature.refusals import Refused, record, refused
from literature.texts import fetch, fetch_local, fetched_text, text_path

STATES = (
    "new",
    "triaged",
    "reading",
    "checked",
    "needs_konrad",
    "skipped",
    "unavailable",
)
RELEVANCE = ("high", "medium", "low", "none")
CLAIM_HOURS = 6
RECHECK_HOURS = 24


def cmd_init(c: Campaign, args: argparse.Namespace) -> int:
    n = 0
    for s in c.seeds.get("seeds") or []:
        before = len(c.authors)
        c.add_author(
            s["name"],
            0,
            "seed",
            queries=s.get("arxiv_queries"),
            aliases=s.get("aliases"),
            note=s.get("note"),
        )
        n += len(c.authors) - before
    for w in c.seeds.get("extra_works") or []:
        c.add_paper(
            title=w["title"],
            authors=w["authors"],
            year=w.get("year"),
            depth=0,
            via="seed",
            arxiv=w.get("arxiv"),
            note=w.get("note"),
        )
    c.save()
    c.log(f"init: {n} new seed authors")
    print(
        f"init: {n} new seed authors, {len(c.authors)} authors, {len(c.papers)} papers"
    )
    return 0


def on_topic(c: Campaign, cats: list[str]) -> bool:
    keep = set(c.seeds.get("keep_categories") or [])
    return not keep or any(x in keep for x in cats)


def cmd_crawl(c: Campaign, args: argparse.Namespace) -> int:
    a = c.authors.get(args.slug)
    if not a:
        print(f"lit: no author {args.slug}", file=sys.stderr)
        return 2
    seen, added, off = set(), 0, 0
    for q in a["queries"]:
        start = 0
        while True:
            total, rows = arxiv.search(f"au:{q}", c.cache, start)
            for r in rows:
                if r["arxiv"] in seen:
                    continue
                seen.add(r["arxiv"])
                if not on_topic(c, r["categories"]):
                    off += 1
                    continue
                before = len(c.papers)
                p = c.add_paper(
                    title=r["title"],
                    authors=r["authors"],
                    year=r["year"],
                    depth=a["depth"],
                    via=f"author:{a['id']}",
                    arxiv=r["arxiv"],
                    version=r["version"],
                    abstract=r["abstract"][:1500],
                    categories=r["categories"],
                    doi=r["doi"],
                    journal_ref=r["journal_ref"],
                )
                if p and r["version"] > (p.get("version") or ""):
                    p["version"] = r["version"]
                added += len(c.papers) - before
                if a["depth"] == 0 and p:  # coauthors of the seeds' works
                    for name in r["authors"]:
                        if author_slug(name) != a["id"]:
                            c.add_author(name, 1, f"coauthor:{a['id']}")
            start += len(rows)
            if not rows or start >= total:
                break
    a["crawled"], a["papers"], a["offtopic"] = today(), len(seen) - off, off
    c.save()
    msg = f"crawl {a['id']}: {len(seen)} arXiv hits, {off} off-topic, {added} new papers"
    c.log(msg)
    print(msg)
    return 0


def cmd_triage_batch(c: Campaign, args: argparse.Namespace) -> int:
    k, n = (int(x) for x in args.shard.split("/")) if args.shard else (0, 1)
    if not 0 <= k < n:
        print("lit: --shard K/N needs 0 <= K < N", file=sys.stderr)
        return 2
    rows = sorted(
        (
            p
            for p in c.papers.values()
            if p["state"] == "new"
            and not refused(c, p)
            and int(hashlib.sha256(p["id"].encode()).hexdigest(), 16) % n == k
        ),
        key=lambda p: -c.priority(p),
    )[: args.n]
    for p in rows:
        print(
            f"## {p['id']}  (priority {c.priority(p)}, depth {p['depth']}, via {', '.join(p['via'][:3])})"
        )
        print(
            f"{p['title']} — {', '.join(p['authors'][:6])} ({p.get('year')}) {' '.join(p.get('categories', [])[:4])}"
        )
        if p.get("abstract"):
            print(p["abstract"][:700])
        print()
    print(
        f'({len(rows)} shown; decide each with: lit.py triage ID high|medium|low|none "reason")'
    )
    return 0


def cmd_triage(c: Campaign, args: argparse.Namespace) -> int:
    p = c.papers.get(args.id)
    if not p or args.rel not in RELEVANCE:
        print("lit: unknown paper or relevance", file=sys.stderr)
        return 2
    p["relevance"], p["relevance_reason"] = args.rel, args.reason
    p["state"] = "skipped" if args.rel == "none" else "triaged"
    c.save()
    c.log(f"triage {p['id']}: {args.rel} ({args.reason})")
    print(f"{p['id']}: {p['state']} ({args.rel})")
    return 0


TEMPLATE = """\
# Findings for {id}: {title}
# Fill in per research/literature/README.md ("Reading a paper"); then: uv run python scripts/lit.py check {id}
paper: {id}
source_version: {sv}
read:
  by: ''            # model name of the reading session, e.g. claude-sonnet-5-5
  on: '{today}'
  coverage: full    # full | partial (then say which pages in `note`)
  note: ''
# Quote every string that contains ': ' or starts with a symbol (use '...' or >- blocks).
summary: ''         # 2-4 sentences: what the paper proves that touches homotopy groups of spheres
findings: []
cites: []
"""


def _close_refused(c: Campaign, p: dict[str, Any]) -> None:
    """Close a paper that language models are not to read; the cache's own copies go."""
    for name in ("pdf", "text"):
        if p.get("fetched"):
            (c.cache / p["fetched"][name]).unlink(missing_ok=True)
    p["state"], p["unavailable_reason"], p["unavailable_at"] = (
        "unavailable",
        REASON,
        now(),
    )
    for k in ("unavailable_code", "fetched", "claimed"):
        p.pop(k, None)
    c.save()


def _stopped(c: Campaign, ex: Refused) -> int:
    """Close a paper whose text says that language models should not read it, and say so."""
    p = ex.p
    _close_refused(c, p)
    c.log(f"refused {p['id']}: {ex.why}")
    print(
        f"{p['id']}: STOP, it {REASON}. Do not read it from anywhere else.\n"
        f"The notice: {ex.why}\n"
        "Tell Konrad; if it is no refusal, Konrad can clear it (lit.py refuses ID WHY --cleared). "
        "Then run `lit.py next` again"
    )
    return 0


def cmd_refuses(c: Campaign, args: argparse.Namespace) -> int:
    pid = record(c, args.id, args.why, args.cleared)
    p = c.papers.get(pid)
    if p and not args.cleared and p["state"] in ("new", "triaged", "reading"):
        _close_refused(c, p)
    if p and args.cleared and p.get("unavailable_reason") == REASON:
        p["state"] = "triaged" if p.get("relevance") else "new"
        for k in ("unavailable_reason", "unavailable_at"):
            p.pop(k, None)
        c.save()
    word = "cleared, may be read" if args.cleared else REASON
    c.log(f"refuses {pid}: {word} ({args.why})")
    print(f"{pid}: {word}")
    return 0


def _known_refusal(c: Campaign, p: dict[str, Any]) -> bool:
    """Whether the paper is known to refuse language models; says so."""
    if not refused(c, p):
        return False
    print(
        f"lit: {p['id']} {REASON}; not read here, with --force neither",
        file=sys.stderr,
    )
    return True


def cmd_start(c: Campaign, args: argparse.Namespace) -> int:
    p = c.papers.get(args.id)
    if not p:
        print(f"lit: no paper {args.id}", file=sys.stderr)
        return 2
    if p["state"] not in ("triaged", "reading", "new", "unavailable"):
        print(f"lit: {p['id']} is {p['state']}", file=sys.stderr)
        return 2
    if _known_refusal(c, p):
        return 2
    why = held_back(c, p) if p["state"] != "reading" else None
    if why and not args.force:
        print(
            f"lit: {p['id']} is held back ({why}); not read here (--force reads it anyway)",
            file=sys.stderr,
        )
        return 2
    if getattr(args, "pdf", None):
        try:
            p = fetch_local(c, p, Path(args.pdf).expanduser())
        except LookupError as ex:
            print(f"lit: {ex}", file=sys.stderr)
            return 2
        except Refused as ex:
            return _stopped(c, ex)
        c.log(f"local pdf {p['id']}: {p['fetched']['local_path']}")
    try:
        p = fetch(c, p)
    except Refused as ex:
        return _stopped(c, ex)
    except (LookupError, urllib.error.HTTPError) as ex:
        p["state"], p["unavailable_reason"], p["unavailable_at"] = (
            "unavailable",
            str(ex),
            now(),
        )
        if isinstance(ex, urllib.error.HTTPError):
            p["unavailable_code"] = ex.code
        else:
            p.pop("unavailable_code", None)
        c.save()
        c.log(f"unavailable {p['id']}: {ex}")
        print(f"{p['id']}: unavailable ({ex}); run `lit.py next` again")
        return 0
    for k in ("unavailable_reason", "unavailable_at", "unavailable_code"):
        p.pop(k, None)
    if p["id"] != args.id and p["state"] not in ("new", "triaged", "reading"):
        c.save()
        c.log(f"start {args.id}: is {p['id']}, already {p['state']}")
        print(
            f"{args.id} is {p['id']}, already {p['state']}; run `lit.py next` again"
        )
        return 0
    p["state"], p["claimed"] = (
        "reading",
        {"by": args.by or "agent", "at": now()},
    )
    fpath = c.dir / "findings" / f"{p['id']}.yaml"
    fpath.parent.mkdir(exist_ok=True)
    if not fpath.exists():
        fpath.write_text(
            TEMPLATE.format(
                id=p["id"],
                title=p["title"].replace("\n", " "),
                sv=p["fetched"]["source_version"],
                today=today(),
            ),
            encoding="utf-8",
        )
    c.save()
    c.log(
        f"start {p['id']} ({p['fetched']['source_version']}, {p['fetched']['pages']} pages)"
    )
    print(
        f"PAPER   {p['id']}: {p['title']} — {', '.join(p['authors'])} ({p.get('year')})"
    )
    print(
        f"VERSION {p['fetched']['source_version']}, {p['fetched']['pages']} PDF pages"
    )
    print(
        f"TEXT    {text_path(c, p)}   (pages separated by form feeds; `lit.py page {p['id']} N`)"
    )
    print(f"PDF     {c.cache / p['fetched']['pdf']}")
    print(
        f"WRITE   {fpath.relative_to(ROOT) if fpath.is_relative_to(ROOT) else fpath}"
    )
    print(f"THEN    uv run python scripts/lit.py check {p['id']}")
    print(f"\nStatements (lit.py grep {p['id']}):")
    _grep(c, p, None, limit=args.limit)
    return 0


DEFAULT_GREP = (
    r"^\s*(Theorem|Proposition|Corollary|Conjecture|Lemma|Question|Problem|Main Theorem)\b"
    r"|homotopy (group|shea)|stable stem|π_?\s*[\d{(]|\\pi_|\bstems?\b"
)


def _grep(
    c: Campaign, p: dict[str, Any], pattern: str | None, limit: int = 80
) -> None:
    rx = re.compile(pattern or DEFAULT_GREP, re.I)
    text = fetched_text(c, p)
    shown = 0
    for page, body in enumerate(text.split("\f"), 1):
        for line in body.splitlines():
            if rx.search(line):
                print(f"p{page:>3}: {line.strip()[:160]}")
                shown += 1
                if shown >= limit:
                    print("... (more; narrow with a REGEX or read pages)")
                    return


def cmd_grep(c: Campaign, args: argparse.Namespace) -> int:
    p = c.papers[args.id]
    _grep(c, p, args.regex, limit=args.limit)
    return 0


def cmd_page(c: Campaign, args: argparse.Namespace) -> int:
    pages = fetched_text(c, c.papers[args.id]).split("\f")
    for n in range(args.n, min(args.n + args.count, len(pages) + 1)):
        print(f"===== PDF page {n} of {len(pages)} =====")
        print(pages[n - 1])
    return 0


# -- the atlas


def cmd_vocab(c: Campaign, args: argparse.Namespace) -> int:
    doc = load_atlas()
    for a in doc["atlases"]:
        print(f"atlas {a['id']}: bases {', '.join(a.get('bases') or [])}")
    voc = doc.get("vocabularies") or {}
    for k, items in voc.items():
        ids = (
            [str(i.get("id")) for i in items]
            if isinstance(items, list)
            else list(items)
        )
        print(f"{k}: {', '.join(ids)}")
    print(
        "references: "
        + ", ".join(
            f"{r['id']}" + (f" (arXiv {r['arxiv']})" if r.get("arxiv") else "")
            for r in doc["references"]
        )
    )
    return 0


def load_bundle() -> dict[str, Any]:
    """build/atlas-bundle.json, rebuilt when data/atlas.yaml is newer: it has every cell's candidates
    (entries, families, rules, tables, map rules), so a cell covered by a formula shows up too."""
    bundle, atlas = (
        ROOT / "build" / "atlas-bundle.json",
        ROOT / "data" / "atlas.yaml",
    )
    if not bundle.exists() or bundle.stat().st_mtime < atlas.stat().st_mtime:
        subprocess.run(
            [
                sys.executable,
                str(ROOT / "scripts" / "build_browser_data.py"),
                str(atlas),
                str(bundle),
            ],
            check=True,
            capture_output=True,
            timeout=600,
        )
    bundle_doc: dict[str, Any] = json.loads(bundle.read_text(encoding="utf-8"))
    return bundle_doc


def cmd_cell(c: Campaign, args: argparse.Namespace) -> int:
    want = {}
    for kv in args.keys:
        k, _, v = kv.partition("=")
        want[k] = int(v) if re.fullmatch(r"-?\d+", v) else v
    b = load_bundle()
    atlas = next((a for a in b["atlases"] if a["id"] == args.atlas), None)
    if atlas is None:
        print(
            f"lit: no atlas {args.atlas}; one of {', '.join(a['id'] for a in b['atlases'])}",
            file=sys.stderr,
        )
        return 2
    hits = 0
    for pg in atlas["pages"]:
        for cell in pg["cells"]:
            both = {
                **(cell.get("target") or {}),
                **(cell.get("source") or {}),
                **(cell.get("coords") or {}),
            }
            if not all(both.get(k) == v for k, v in want.items()):
                continue
            hits += 1
            print(
                f"cell {cell.get('target') or ''} {cell['source']}: {len(cell['cands'])} known value(s)"
            )
            for d in cell["cands"]:
                print(
                    f"  {d['plain']!s:<28} {d['origin']}:{d['origin_id']} bases={','.join(d['bases'])} level={d['level']} "
                    f"status={d['status']} verification={d['verification']}"
                )
            if not cell["cands"]:
                print("  nothing known (an open cell)")
    if not hits:
        print(
            "outside the atlas's displayed range; entries there are still possible. data/atlas.yaml has:"
        )
        doc = load_atlas()
        for e in doc["entries"]:
            if e["atlas"] == args.atlas and all(
                {**dict(e.get("target") or {}), **dict(e["source"])}.get(k) == v
                for k, v in want.items()
            ):
                print(
                    f"  entry {e['id']}: base={e['base']['id']} value={e['value'].get('plain')} status={e['status']}"
                )
    return 0


def cmd_release(c: Campaign, args: argparse.Namespace) -> int:
    p = c.papers[args.id]
    p.pop("claimed", None)
    if p["state"] == "reading":
        p["state"] = "triaged"
    c.save()
    c.log(f"release {p['id']}")
    return 0


def cmd_reopen(c: Campaign, args: argparse.Namespace) -> int:
    """A checked paper back to triaged, findings file kept: for a second reading under changed rules."""
    p = c.papers[args.id]
    p["state"] = "triaged"
    p.pop("claimed", None)
    c.save()
    c.log(f"reopen {p['id']}: {args.why}")
    return 0


MERGE_OUTCOMES = ("entered", "noted", "dropped")


def cmd_merged(c: Campaign, args: argparse.Namespace) -> int:
    """A verifier is done with a paper's findings: entered into the atlas, kept as a note only, or dropped."""
    p = c.papers.get(args.id)
    if not p or args.outcome not in MERGE_OUTCOMES:
        print(
            f"lit: unknown paper, or outcome not one of {', '.join(MERGE_OUTCOMES)}",
            file=sys.stderr,
        )
        return 2
    p["merged"] = {"outcome": args.outcome, "why": args.why, "date": today()}
    c.save()
    c.log(f"merged {p['id']}: {args.outcome} ({args.why})")
    print(f"{p['id']}: merged ({args.outcome})")
    return 0


def cmd_note(c: Campaign, args: argparse.Namespace) -> int:
    c.log("note: " + " ".join(args.text))
    return 0


def cmd_library(c: Campaign, args: argparse.Namespace) -> int:
    rows = sorted(
        (
            p
            for p in c.papers.values()
            if not refused(c, p)
            and (
                p["state"] == "unavailable"
                or (not p.get("arxiv") and p["state"] == "triaged")
            )
        ),
        key=lambda p: -c.priority(p),
    )
    for p in rows[: args.n]:
        print(
            f"{c.priority(p):>4}  {p['id']}: {', '.join(p['authors'][:4])}, {p['title']} ({p.get('year')})"
            f"{'  [' + p['unavailable_reason'] + ']' if p.get('unavailable_reason') else ''}"
        )
    print(
        f"({len(rows)} works without an arXiv text; read one from a local copy with"
        " `lit.py start ID --pdf PATH`)"
    )
    return 0


# -- next and status


def _hours_ago(hours: int) -> dt.datetime:
    return dt.datetime.now(dt.UTC) - dt.timedelta(hours=hours)


def _time(stamp: str | None) -> dt.datetime:
    return dt.datetime.fromisoformat(stamp or "1970-01-01T00:00:00+00:00")


def _jobs(c: Campaign) -> Iterator[tuple[int, str, str]]:
    papers = c.papers.values()
    stale = _hours_ago(CLAIM_HOURS)
    for p in papers:
        if p["state"] != "reading":
            continue
        at = _time(p.get("claimed", {}).get("at"))
        if p.get("check_errors"):
            yield (
                10_000,
                "fix",
                (
                    f"`lit.py check {p['id']}` failed last time. Fix "
                    f"research/literature/findings/{p['id']}.yaml (errors: lit.py check {p['id']}), then check again."
                ),
            )
        elif at < stale:
            yield (
                9_000,
                "resume",
                (
                    f"{p['id']} was claimed at {at:%Y-%m-%d %H:%M} and never checked. "
                    f"Run `lit.py start {p['id']}` (keeps the findings file) and finish it."
                ),
            )
    recheck = _hours_ago(RECHECK_HOURS)
    for p in papers:
        code = p.get("unavailable_code")
        if p["state"] != "unavailable" or not code or code in arxiv.GONE:
            continue
        at = _time(p.get("unavailable_at"))
        if at < recheck and not held_back(c, p):
            yield (
                c.priority(p),
                "recheck",
                (
                    f"{p['id']} was unavailable ({p['unavailable_reason']}, "
                    f"{at:%Y-%m-%d %H:%M}). Run `lit.py start {p['id']}` again."
                ),
            )
    for a in c.authors.values():
        if not a["crawled"]:
            yield (
                200 - 60 * a["depth"] - min(len(a["via"]), 10),
                "crawl",
                f"Run `uv run python scripts/lit.py crawl {a['id']}` ({a['name']}, depth {a['depth']}).",
            )
    new = [p for p in papers if p["state"] == "new" and not refused(c, p)]
    if new:
        yield (
            max(c.priority(p) for p in new),
            "triage",
            (
                f"Run `lit.py triage-batch {c.cfg('triage_batch', 20)}` and decide each paper "
                f'with `lit.py triage ID REL "reason"` (README: Triage). {len(new)} papers wait.'
            ),
        )
    readable = [
        p for p in papers if p["state"] == "triaged" and not held_back(c, p)
    ]
    if readable:
        p = max(readable, key=c.priority)
        yield (
            c.priority(p),
            "read",
            (
                f"Run `lit.py start {p['id']}` and read it (README: Reading a paper): "
                f"{p['title']} ({p.get('year')}), relevance {p.get('relevance')}."
            ),
        )


def jobs(c: Campaign) -> list[tuple[int, str, str]]:
    """(score, kind, what to do) for every possible job, best first."""
    return sorted(_jobs(c), key=lambda j: -j[0])


def held_back_papers(c: Campaign) -> list[tuple[int, dict[str, Any], str]]:
    """Papers that would be read (triaged, or unavailable and due for a recheck) but are held back, best
    first, with why."""
    out = []
    for p in c.papers.values():
        if p["state"] in ("triaged", "unavailable"):
            why = held_back(c, p)
            if why:
                out.append((c.priority(p), p, why))
    return sorted(out, key=lambda t: -t[0])


def cmd_next(c: Campaign, args: argparse.Namespace) -> int:
    js = jobs(c)
    best = js[0][0] if js else None
    for score, p, why in held_back_papers(c)[:3]:
        if p["state"] == "triaged" and (best is None or score > best):
            print(f"HELD {p['id']} (score {score}), not offered: {why}")
    if not js:
        print(
            "DONE: nothing left to crawl, triage or read. Tell Konrad (lit.py status)."
        )
        return 0
    score, kind, text = js[0]
    print(f"JOB {kind} (score {score}): {text}")
    return 0


def _listed(items: Iterable[str]) -> str:
    """' (a, b)', or nothing for none."""
    text = ", ".join(items)
    return f" ({text})" if text else ""


def cmd_status(c: Campaign, args: argparse.Namespace) -> int:
    papers = c.papers.values()
    states = Counter(p["state"] for p in papers)
    relevance = Counter(p.get("relevance", "-") for p in papers)
    depths = Counter(p["depth"] for p in papers)
    print(
        f"papers {len(papers)}: "
        + ", ".join(f"{k} {states[k]}" for k in STATES if states[k])
    )
    print(
        "relevance: "
        + ", ".join(f"{k} {v}" for k, v in sorted(relevance.items()))
    )
    print("depth: " + ", ".join(f"{k}: {v}" for k, v in sorted(depths.items())))
    crawled = Counter(a["depth"] for a in c.authors.values() if a["crawled"])
    authors = Counter(a["depth"] for a in c.authors.values())
    print(
        "authors: "
        + ", ".join(
            f"depth {d}: {crawled[d]}/{n} crawled"
            for d, n in sorted(authors.items())
        )
    )
    waiting = [
        p["id"]
        for p in papers
        if not p.get("merged")
        and any(
            (p.get("findings") or {}).get(k)
            for k in ("proposal", "to_draft", "settled_conflicts")
        )
    ]
    print(
        "papers waiting for a verifier (proposals, findings to draft, settled conflicts): "
        f"{len(waiting)}{_listed(waiting[:8])}"
    )
    flagged = [
        p["id"]
        for p in papers
        if p["state"] == "needs_konrad" and not p.get("merged")
    ]
    print(
        f"needs a verifier (flagged needs_konrad, not merged): {len(flagged)}{_listed(flagged[:8])}"
    )
    held = held_back_papers(c)
    reasons = Counter(
        "refuses language models"
        if refused(c, p)
        else p["lead"]["status"]
        if p.get("lead")
        else "in atlas or queue"
        for _, p, _ in held
    )
    print(
        "held back from reading (handled via leads, or already in the atlas or a queue package; "
        f"lit.py sync-leads): {len(held)} of the triaged and unavailable"
        + _listed(f"{k} {v}" for k, v in sorted(reasons.items()))
    )
    print("next jobs:")
    for score, kind, text in jobs(c)[:5]:
        print(f"  {score:>5} {kind}: {text[:150]}")
    return 0


@contextlib.contextmanager
def locked(lit: Path) -> Iterator[None]:
    lit.mkdir(parents=True, exist_ok=True)
    with (lit / ".lock").open("w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        yield


Command = Callable[[Campaign, argparse.Namespace], int]


def _arg(*names: str, **options: Any) -> tuple[tuple[str, ...], dict[str, Any]]:
    """The arguments of `add_argument`."""
    return names, options


ID = _arg("id")
COMMANDS: dict[
    str, tuple[Command, list[tuple[tuple[str, ...], dict[str, Any]]]]
] = {
    "status": (cmd_status, []),
    "next": (cmd_next, []),
    "init": (cmd_init, []),
    "vocab": (cmd_vocab, []),
    "crawl": (cmd_crawl, [_arg("slug")]),
    "triage-batch": (
        cmd_triage_batch,
        [
            _arg("n", nargs="?", type=int, default=20),
            _arg(
                "--shard",
                help="K/N: only the papers whose id hashes to K mod N (parallel triage)",
            ),
        ],
    ),
    "triage": (cmd_triage, [ID, _arg("rel"), _arg("reason")]),
    "start": (
        cmd_start,
        [
            ID,
            _arg("--by"),
            _arg("--limit", type=int, default=60),
            _arg("--force", action="store_true"),
            _arg(
                "--pdf",
                help="read this local PDF instead of the arXiv version (works without one)",
            ),
        ],
    ),
    "sync-leads": (cmd_sync_leads, [_arg("--write", action="store_true")]),
    "backup": (
        cmd_backup,
        [
            _arg("dest", nargs="?"),
            _arg("--keep", type=int, default=BACKUP_KEEP),
            _arg("--min-free", type=int, default=BACKUP_MIN_FREE),
        ],
    ),
    "grep": (
        cmd_grep,
        [ID, _arg("regex", nargs="?"), _arg("--limit", type=int, default=200)],
    ),
    "page": (
        cmd_page,
        [ID, _arg("n", type=int), _arg("--count", type=int, default=1)],
    ),
    "cell": (cmd_cell, [_arg("atlas"), _arg("keys", nargs="*")]),
    "check": (cmd_check, [ID]),
    "release": (cmd_release, [ID]),
    "reopen": (cmd_reopen, [ID, _arg("why")]),
    "refuses": (
        cmd_refuses,
        [ID, _arg("why"), _arg("--cleared", action="store_true")],
    ),
    "library": (cmd_library, [_arg("n", nargs="?", type=int, default=50)]),
    "merged": (
        cmd_merged,
        [ID, _arg("outcome", help="entered | noted | dropped"), _arg("why")],
    ),
    "note": (cmd_note, [_arg("text", nargs="+")]),
}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name, (_, arguments) in COMMANDS.items():
        command = sub.add_parser(name)
        for names, options in arguments:
            command.add_argument(*names, **options)
    args = ap.parse_args(argv)
    with locked(LIT):
        return COMMANDS[args.cmd][0](Campaign(LIT), args)


if __name__ == "__main__":
    sys.exit(main())
