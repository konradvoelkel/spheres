"""Papers that others handle: the record research/literature/leads/leads.yaml, and the arXiv ids that are in the atlas
or in a queue package."""

from __future__ import annotations

import argparse
import contextlib
import fcntl
import re
import sys
from collections import defaultdict
from collections.abc import Iterator
from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .campaign import Campaign
from .names import fold, norm_arxiv, split_name, title_key
from .notices import REASON
from .refusals import refused

# A lead whose includer_status starts with one of these words is handled outside this campaign, so its
# paper is not offered for reading; the first word wins when several leads name one paper. `open` leads
# (and any other word) hold nothing back.
LEAD_BLOCKING = ("used", "queued", "taken", "rejected", "deferred")
ARXIV_KEY = re.compile(
    r"(?:^|[\s{,])arxiv:\s*['\"]?([A-Za-z.\-]+/\d{7}|\d{4}\.\d{4,5})",
    re.M,
)


def lead_kind(status: Any) -> tuple[str, str]:
    """('rejected', 'reason') from 'rejected: reason'; ('taken', 'taken-by-A') from 'taken-by-A';
    ('used', '') from 'used'."""
    s = " ".join(str(status or "").split())
    m = re.match(r"[a-z]+", s)
    kind = m.group(0) if m else ""
    head, colon, reason = s.partition(":")
    if colon:
        return kind, reason.strip() if head == kind else s
    return kind, "" if s == kind else s


def lead_text(lead: dict[str, str]) -> str:
    """'L001 rejected: reason', or 'L017 used'."""
    return f"{lead['id']} {lead['status']}" + (
        f": {lead['reason']}" if lead["reason"] else ""
    )


def _year(y: Any) -> int | None:
    m = re.match(r"\d{4}", str(y or ""))
    return int(m.group(0)) if m else None


def leads_path(c: Campaign) -> Path:
    return c.dir / "leads" / "leads.yaml"


def known_arxiv(c: Campaign) -> dict[str, str]:
    """arXiv ids that are in the atlas or on their way there, with where: the references of the atlas,
    of the queue's atlas snapshot and of every queue package's contribution.yaml."""
    if c._known is None:
        q = c.dir / "queue"
        files = [
            (c.atlas_file, "data/atlas.yaml"),
            (q / "atlas-snapshot.yaml", "queue/atlas-snapshot.yaml"),
        ]
        files += [
            (f, f"queue package {f.parent.name}")
            for f in sorted(q.glob("*/contribution.yaml"))
        ]
        known: dict[str, str] = {}
        for f, label in files:
            if f.exists():
                for a in ARXIV_KEY.findall(f.read_text(encoding="utf-8")):
                    known.setdefault(norm_arxiv(a), label)
        c._known = known
    return c._known


def held_back(c: Campaign, p: dict[str, Any]) -> str | None:
    """Why this paper is not to be read here (it refuses language models, its lead is handled, or its arXiv id
    is already in the atlas or a queue package), or None."""
    if refused(c, p):
        return REASON
    lead = p.get("lead")
    if lead:
        return f"lead {lead_text(lead)}"[:160]
    a = norm_arxiv(p.get("arxiv"))
    where = known_arxiv(c).get(a) if a else None
    return f"arXiv {a} already in {where}" if where else None


def _first_surname(record: dict[str, Any]) -> str | None:
    authors = record.get("authors") or []
    return fold(split_name(str(authors[0]))[1]).lower() if authors else None


def match_leads(
    c: Campaign, leads: list[Any]
) -> tuple[dict[str, tuple[str, str]], dict[str, str]]:
    """({lead id: (paper id, 'arxiv' | 'title')}, {lead id: why it is ambiguous}). A lead matches a paper
    by its arXiv id; failing that, by the same normalized title and the same year, and only if exactly one
    paper qualifies and no arXiv id contradicts it."""
    by_arxiv: defaultdict[str, list[str]] = defaultdict(list)
    by_title: defaultdict[str, list[str]] = defaultdict(list)
    for pid, p in c.papers.items():
        by_arxiv[norm_arxiv(p.get("arxiv"))].append(pid)
        by_title[title_key(p.get("title") or "")].append(pid)
    by_arxiv.pop("", None)
    by_title.pop("", None)
    matched: dict[str, tuple[str, str]] = {}
    ambiguous: dict[str, str] = {}
    for lead in leads:
        lid = str(lead.get("id"))
        a = norm_arxiv(lead.get("arxiv"))
        hits = by_arxiv.get(a, [])
        if len(hits) == 1:
            matched[lid] = (hits[0], "arxiv")
        elif hits:
            ambiguous[lid] = f"arXiv {a} is on {', '.join(sorted(hits))}"
        else:
            title = str(lead.get("title") or "")
            same = [c.papers[i] for i in by_title.get(title_key(title), [])]
            hit, why = _match_title(lead, same)
            if hit:
                matched[lid] = (hit, "title")
            elif why:
                ambiguous[lid] = (
                    f"title {str(lead.get('title'))[:60]!r} matches {why}"
                )
    return matched, ambiguous


def _match_title(
    lead: dict[str, Any], papers: list[dict[str, Any]]
) -> tuple[str | None, str]:
    """The one paper among those with the lead's title that is the lead's, or what speaks against a match."""
    a, year = norm_arxiv(lead.get("arxiv")), _year(lead.get("year"))
    same, near, why = [], [], []
    for p in papers:
        if str(p.get("relevance_reason") or "").startswith("duplicate of "):
            continue  # closed as a duplicate: its twin is the candidate
        pa, py = norm_arxiv(p.get("arxiv")), _year(p.get("year"))
        apart = None if year is None or py is None else abs(year - py)
        if a and pa and pa != a:
            why.append(f"{p['id']} has arXiv {pa}, the lead {a}")
        elif apart == 0:
            same.append(p["id"])
        elif (
            # arXiv year against journal year, same first author
            apart is not None
            and apart <= 5
            and (surname := _first_surname(lead)) is not None
            and surname == _first_surname(p)
        ):
            near.append(p["id"])
        else:
            why.append(f"{p['id']} is from {py}, the lead from {year}")
    if len(same) == 1:
        return same[0], ""
    if not same and len(near) == 1 and not why:
        return near[0], ""
    return None, ", ".join(sorted(same or near)) or "; ".join(why)


def leads_yaml() -> Any:
    """Round-trip YAML as claim.py writes leads.yaml (width 120, an empty value for null), so loading and
    dumping keeps the file. Its own representer class: atlas.loader makes the shared one write `null`."""
    from ruamel.yaml import YAML
    from ruamel.yaml.representer import RoundTripRepresenter

    class LeadsRepresenter(RoundTripRepresenter):
        pass

    LeadsRepresenter.add_representer(
        type(None), RoundTripRepresenter.represent_none
    )
    y = YAML()
    y.Representer = LeadsRepresenter
    y.width = 120
    return y


@contextlib.contextmanager
def leads_locked(path: Path) -> Iterator[None]:
    """The lock that research/literature/queue/claim.py takes for leads.yaml."""
    with path.with_suffix(".lock").open("w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        yield


@dataclass(frozen=True)
class Sync:
    """What sync-leads changes: on papers the lead that holds them back, on leads the state of their paper."""

    leads: list[Any]
    matched: dict[str, tuple[str, str]]  # as `match_leads` gives them
    ambiguous: dict[str, str]
    of_paper: dict[str, list[str]]  # paper id -> its leads
    holding: dict[
        str, dict[str, str]
    ]  # paper id -> the lead that holds it back
    mark: list[str]
    unmark: list[str]
    states: list[tuple[Any, str]]  # (lead, its new campaign_state)


def plan_sync(c: Campaign, leads: list[Any]) -> Sync:
    matched, ambiguous = match_leads(c, leads)
    of_paper: defaultdict[str, list[str]] = defaultdict(list)
    blocking: defaultdict[str, list[dict[str, str]]] = defaultdict(list)
    states = []
    for lead in leads:
        lid, state = str(lead.get("id")), "none"
        if lid in ambiguous:
            continue
        if lid in matched:
            pid = matched[lid][0]
            state = c.papers[pid]["state"]
            of_paper[pid].append(lid)
            kind, reason = lead_kind(lead.get("includer_status"))
            if kind in LEAD_BLOCKING:
                blocking[pid].append(
                    {"id": lid, "status": kind, "reason": reason}
                )
        if str(lead.get("campaign_state")) != state:
            states.append((lead, state))
    holding = {
        pid: min(held, key=lambda x: LEAD_BLOCKING.index(x["status"]))
        for pid, held in blocking.items()
    }
    return Sync(
        leads,
        matched,
        ambiguous,
        of_paper,
        holding,
        mark=[
            pid
            for pid in sorted(holding)
            if c.papers[pid].get("lead") != holding[pid]
        ],
        unmark=[
            pid
            for pid, p in sorted(c.papers.items())
            if p.get("lead") and pid not in holding
        ],
        states=states,
    )


def print_sync(c: Campaign, plan: Sync, write: bool) -> None:
    n_leads, n_matched = len(plan.leads), len(plan.matched)
    n_arxiv = sum(how == "arxiv" for _, how in plan.matched.values())
    print(
        f"sync-leads{'' if write else ' (dry run; --write applies it)'}: {n_leads} leads, "
        f"{n_matched} matched ({n_arxiv} by arXiv id, {n_matched - n_arxiv} by title and year), "
        f"{len(plan.ambiguous)} ambiguous, {n_leads - n_matched - len(plan.ambiguous)} without a paper here"
    )
    print(
        f"papers held back by a lead: {len(plan.holding)} ({len(plan.mark)} to mark, {len(plan.unmark)} to unmark)"
    )
    for pid in plan.mark:
        p, lead = c.papers[pid], lead_text(plan.holding[pid])
        print(
            f"  mark   {pid} ({p['state']}, {p.get('relevance', '-')}): {lead[:110]}"
        )
    for pid in plan.unmark:
        print(
            f"  unmark {pid}: lead {c.papers[pid]['lead']['id']} no longer holds it"
        )
    for pid, lids in sorted(plan.of_paper.items()):
        if len(lids) > 1:
            print(f"  note   {pid} is the paper of {', '.join(lids)}")
    print(f"leads whose campaign_state changes: {len(plan.states)}")
    for lead, new in plan.states:
        print(f"  {lead.get('id')}: {lead.get('campaign_state')} -> {new}")
    if plan.ambiguous:
        print("ambiguous (left alone; decide by hand):")
        for lid, why in plan.ambiguous.items():
            print(f"  {lid}: {why}")


def cmd_sync_leads(c: Campaign, args: argparse.Namespace) -> int:
    """Match leads to papers. A paper whose lead is used, queued, taken, rejected or deferred gets
    `lead: {id, status, reason}` and is not offered for reading (a lead back to open lifts it); each lead
    gets its paper's state in `campaign_state` (`none` for no paper here; ambiguous leads are left alone).
    Dry run unless --write; a second run changes nothing."""
    path = leads_path(c)
    if not path.exists():
        print(f"lit: no {path}", file=sys.stderr)
        return 2
    y = leads_yaml()
    with leads_locked(path):
        leads = y.load(path.read_text(encoding="utf-8")) or []
        plan = plan_sync(c, leads)
        print_sync(c, plan, args.write)
        if not args.write or not (plan.mark or plan.unmark or plan.states):
            return 0
        for pid in plan.mark:
            c.papers[pid]["lead"] = plan.holding[pid]
        for pid in plan.unmark:
            del c.papers[pid]["lead"]
        c.save()
        if plan.states:
            for lead, new in plan.states:
                lead["campaign_state"] = new
            tmp = path.with_suffix(".yaml.tmp")
            with tmp.open("w", encoding="utf-8") as fh:
                y.dump(leads, fh)
            tmp.replace(path)
    c.log(
        f"sync-leads: {len(plan.mark)} papers marked, {len(plan.unmark)} unmarked, "
        f"{len(plan.states)} leads' campaign_state set, {len(plan.ambiguous)} ambiguous"
    )
    return 0
