"""What a reading found: the checks of a findings file, and the proposal for the atlas made from it."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
import re
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

from .campaign import ROOT, Campaign, today
from .names import anchor_quote, fold, split_name
from .texts import fetched_text

# The atlas that `check` validates proposals against and `vocab`/`cell` read (the tests use a small one).
ATLAS_FILE = ROOT / "data" / "atlas.yaml"


def load_atlas() -> Any:
    from atlas.loader import load_rt

    return load_rt(ATLAS_FILE)


FINDING_KINDS = (
    "value",
    "vanishing",
    "range",
    "conjecture",
    "map",
    "method",
    "other",
)
# conflicts_settled: the paper disagrees with the atlas (or with another source), and the literature has settled
# which is right; `compare.settled_by` names that source. It goes to a verifier, not to Konrad (2026-12-06).
COMPARE = (
    "new",
    "agrees",
    "refines",
    "conflicts",
    "conflicts_settled",
    "unclear",
)
SETTLED_ACTIONS = ("note", "propose_later", "needs_konrad")
ACTIONS = ("propose", "propose_later", "note", "needs_konrad")


def pub_year(p: dict[str, Any]) -> Any:
    """The year of the journal version if arXiv names one (as the atlas's references do), else the arXiv year."""
    m = re.search(r"\((19|20)(\d\d)\)", p.get("journal_ref") or "")
    return int(m.group(1) + m.group(2)) if m else p.get("year")


def ref_id_for(p: dict[str, Any]) -> str:
    surs = [
        re.sub(
            r"[^A-Za-z]", "", fold(split_name(a)[1]).title().replace(" ", "")
        )
        for a in p["authors"][:3]
    ]
    return (
        "".join(surs)
        + ("EtAl" if len(p["authors"]) > 3 else "")
        + str(pub_year(p) or "")
    )


def reference_item(
    p: dict[str, Any], doc: Any
) -> tuple[str, dict[str, Any] | None]:
    for r in doc["references"]:
        if p.get("arxiv") and str(r.get("arxiv") or "") == p["arxiv"]:
            return r["id"], None
    rid = ref_id_for(p)
    ids = {r["id"] for r in doc["references"]}
    base, i = rid, 1
    while rid in ids:
        i += 1
        rid = f"{base}{chr(96 + i)}"
    item = {
        "id": rid,
        "type": "article" if p.get("journal_ref") else "preprint",
        "authors": p["authors"],
        "title": p["title"],
        "year": pub_year(p),
    }
    if p.get("journal_ref"):
        item["venue"] = p["journal_ref"]
    if p.get("arxiv"):
        item["arxiv"] = p["arxiv"]
    if p.get("doi"):
        item["doi"] = p["doi"]
    item["note"] = (
        f"Read as {p['fetched']['source_version']} (literature campaign)."
    )
    return rid, item


def check_findings(
    c: Campaign, p: dict[str, Any], doc: dict[str, Any]
) -> tuple[list[str], list[dict[str, Any]], dict[str, Any] | None]:
    """Errors, the findings, and the contribution (or None)."""
    fpath = c.dir / "findings" / f"{p['id']}.yaml"
    try:
        f = Campaign._yaml(fpath)
    except Exception as ex:  # noqa: BLE001 - a YAML error is the agent's to fix
        return [f"{fpath.name}: not valid YAML: {ex}"], [], None
    if not isinstance(f, dict):
        return [f"{fpath.name}: missing or not a mapping"], [], None
    errs: list[str] = []
    if f.get("paper") != p["id"]:
        errs.append(f"paper: must be {p['id']}")
    if not (f.get("read") or {}).get("by"):
        errs.append("read.by: say which model read the paper")
    if not str(f.get("summary") or "").strip():
        errs.append("summary: empty")
    text = fetched_text(c, p)
    refs = {r["id"] for r in doc.get("references") or []}
    finds = f.get("findings") or []
    proposed: list[tuple[str, dict[str, Any]]] = []
    seen: set[Any] = set()
    for i, x in enumerate(finds):
        w = f"findings[{i}]"
        if not isinstance(x, dict):
            errs.append(f"{w}: not a mapping")
            continue
        if x.get("id") in seen or not x.get("id"):
            errs.append(f"{w}.id: missing or repeated")
        seen.add(x.get("id"))
        quote = x.get("quote")
        x["pdf_page"] = anchor_quote(text, str(quote)) if quote else None
        errs += [f"{w}.{e}" for e in _finding_errors(x, refs)]
        if x.get("action") == "propose" and isinstance(x.get("entry"), dict):
            proposed.append((w, x))
    errs += [
        f"cites[{i}]: needs title and a list of authors"
        for i, ct in enumerate(f.get("cites") or [])
        if not _is_work(ct)
    ]
    if not proposed:
        return errs, finds, None
    rid, ref = reference_item(p, doc)
    changes = []
    if ref:
        changes.append(
            {"action": "add", "collection": "references", "item": ref}
        )
    for w, x in proposed:
        level = (x["entry"].get("verification") or {}).get("level")
        if level not in (None, "unverified"):
            errs.append(
                f"{w}.entry.verification: the campaign proposes unverified entries only"
            )
        changes.append(
            {
                "action": "add",
                "collection": "entries",
                "item": entry_item(p, x, rid),
            }
        )
    return errs, finds, {"changes": changes}


def _is_work(cited: Any) -> bool:
    return (
        isinstance(cited, dict)
        and bool(cited.get("title") and cited.get("authors"))
        and isinstance(cited["authors"], list)
    )


def _finding_errors(x: dict[str, Any], refs: set[str]) -> Iterator[str]:
    """What is wrong with a finding whose quote was looked up (`pdf_page`), as `field: what`."""
    if x.get("kind") not in FINDING_KINDS:
        yield f"kind: one of {FINDING_KINDS}"
    for k in ("locator", "claim", "quote"):
        if not str(x.get(k) or "").strip():
            yield f"{k}: empty"
    if x.get("quote") and x["pdf_page"] is None:
        yield (
            "quote: not found in the extracted text; copy it verbatim from the text file "
            "(garbled symbols included), use '...' to skip formulas"
        )
    compare = x.get("compare") or {}
    result, act = compare.get("result"), x.get("action")
    if result not in COMPARE:
        yield f"compare.result: one of {COMPARE} (look first: lit.py cell ATLAS k=v ...)"
    if act not in ACTIONS:
        yield f"action: one of {ACTIONS}"
    if result == "conflicts" and act != "needs_konrad":
        yield (
            "action: a conflict with the atlas is needs_konrad"
            " (or conflicts_settled, with the source that settles it)"
        )
    if result == "conflicts_settled":
        yield from _settled_errors(compare.get("settled_by"), refs)
        if act not in SETTLED_ACTIONS:
            yield (
                f"action: a settled conflict is one of {SETTLED_ACTIONS}"
                " (propose_later when the atlas or an erratum should record it)"
            )
    if act == "propose" and not isinstance(x.get("entry"), dict):
        yield "entry: an atlas entry is needed for action propose"


def _settled_errors(by: Any, refs: set[str]) -> Iterator[str]:
    def given(key: str) -> bool:
        return bool(str(by.get(key) or "").strip())

    if (
        not isinstance(by, dict)
        or not given("locator")
        or not (given("ref") or given("work"))
    ):
        yield (
            "compare.settled_by: {ref: atlas reference id, or work: 'Authors Year, Title', "
            "locator: where it is settled}"
        )
    elif by.get("ref") and str(by["ref"]) not in refs:
        yield f"compare.settled_by.ref: {by['ref']!r} is not an atlas reference; use work: instead"


def entry_item(
    p: dict[str, Any], x: dict[str, Any], rid: str
) -> dict[str, Any]:
    """The entry a finding proposes, as the atlas takes it: cited, unverified and dated."""
    e: dict[str, Any] = json.loads(json.dumps(x["entry"]))
    for ct in e.get("citations") or []:
        if ct.get("ref") in ("THIS", None):
            ct["ref"] = rid
    if not e.get("citations"):
        e["citations"] = [{"ref": rid, "locator": x["locator"]}]
    e["verification"] = {
        "level": "unverified",
        "by": "literature-campaign",
        "date": today(),
        "note": f"Quote anchored on PDF p. {x['pdf_page']} of {p['fetched']['source_version']} "
        f"({x['locator']}); statement not yet read by a verifier.",
    }
    e.setdefault("added", today())
    e.setdefault("lean", {"status": "none"})
    e.setdefault("techniques", [])
    return e


def body_hash(body: str) -> str:
    return hashlib.sha256(body.encode("utf-8")).hexdigest()[:16]


def proposal_hand_edited(path: Path) -> bool:
    """Whether a proposal file differs from what `check` wrote: its body no longer matches the recorded hash, or
    it has none (written before the hash existed, so possibly edited)."""
    text = path.read_text(encoding="utf-8")
    m = re.search(r"^# generated-sha256: ([0-9a-f]+)\n", text, re.M)
    if not m:
        return True
    return body_hash(text[m.end() :]) != m.group(1)


def _yaml_text(contribution: dict[str, Any]) -> str:
    from ruamel.yaml import YAML

    y = YAML()
    y.width = 4096
    buf = io.StringIO()
    y.dump(contribution, buf)
    return buf.getvalue()


def _apply_errors(body: str) -> list[str]:
    """What speaks against applying a contribution to the atlas."""
    from atlas.contrib import ContributionError, apply

    try:
        res = apply(
            ATLAS_FILE.read_text(encoding="utf-8"),
            body,
            ROOT / "schema" / "atlas.schema.json",
        )
    except ContributionError as ex:
        return [f"proposal: {ex}"]
    return [
        f"proposal: {f['code']} {f['path']}: {f['message']}" for f in res.errors
    ]


def write_proposal(p: dict[str, Any], path: Path, body: str) -> Path:
    """Write a proposal to `path`, or beside it where a verifier edited the one there: it is never overwritten."""
    path.parent.mkdir(exist_ok=True)
    if path.exists() and proposal_hand_edited(path):
        path = path.with_suffix(".new.yaml")
    rel = path.relative_to(ROOT) if path.is_relative_to(ROOT) else path
    path.write_text(
        f"# Proposal from the literature campaign, {p['fetched']['source_version']}. Not applied.\n"
        f"# Verify each entry (README: Verifying), then: uv run python scripts/apply_contribution.py {rel}\n"
        f"# generated-sha256: {body_hash(body)}\n{body}",
        encoding="utf-8",
    )
    return path


def add_cited(c: Campaign, p: dict[str, Any]) -> tuple[int, int]:
    """The works a paper cites and, from the seeds' and coauthors' works, their authors: how many are new."""
    papers, authors = len(c.papers), len(c.authors)
    f = Campaign._yaml(c.dir / "findings" / f"{p['id']}.yaml")
    for ct in f.get("cites") or []:
        q = c.add_paper(
            title=str(ct["title"]),
            authors=[str(a) for a in ct["authors"]],
            year=ct.get("year"),
            depth=p["depth"] + 1,
            via=f"cited-by:{p['id']}",
            arxiv=str(ct["arxiv"]) if ct.get("arxiv") else None,
            cite_note=ct.get("why"),
        )
        if q is not None and p["depth"] <= 1:
            for name in ct["authors"]:
                c.add_author(str(name), 2, f"cited-in:{p['id']}")
    return len(c.papers) - papers, len(c.authors) - authors


def cmd_check(c: Campaign, args: argparse.Namespace) -> int:
    p = c.papers.get(args.id)
    if not p or not p.get("fetched"):
        print(
            f"lit: {args.id} is not started (lit.py start {args.id})",
            file=sys.stderr,
        )
        return 2
    errs, finds, contribution = check_findings(c, p, load_atlas())
    body = _yaml_text(contribution) if contribution and not errs else ""
    if body:
        errs = _apply_errors(body)
    if errs:
        p["check_errors"] = errs[:30]
        c.save()
        print(
            f"check {p['id']}: {len(errs)} problem(s); fix the findings file and run check again"
        )
        for e in errs:
            print(f"  - {e}")
        return 1
    proposal = c.dir / "proposals" / f"{p['id']}.yaml"
    written = write_proposal(p, proposal, body) if body else proposal
    new_papers, new_authors = add_cited(c, p)
    p.pop("check_errors", None)
    p.pop("claimed", None)

    def with_action(action: str) -> list[str]:
        return [x["id"] for x in finds if x.get("action") == action]

    flagged, to_draft = (
        with_action("needs_konrad"),
        with_action("propose_later"),
    )
    proposed = len(with_action("propose"))
    p["state"] = "needs_konrad" if flagged else "checked"
    p["findings"] = {
        "total": len(finds),
        "proposed": proposed,
        "to_draft": to_draft,
        "needs_konrad": flagged,
        "settled_conflicts": [
            x["id"]
            for x in finds
            if (x.get("compare") or {}).get("result") == "conflicts_settled"
        ],
        "proposal": proposal.name if body else None,
    }
    p["checked"] = today()
    c.save()
    msg = (
        f"check {p['id']}: {p['state']}, {len(finds)} findings ({proposed} proposed, {len(to_draft)} to draft"
        f"{', needs Konrad: ' + ', '.join(flagged) if flagged else ''}), "
        f"{new_papers} new cited works, {new_authors} new authors"
    )
    if written != proposal:
        msg += f"; {proposal.name} was edited by hand and is kept, the new draft is {written.name}"
    c.log(msg)
    print(msg)
    return 0
