"""Papers that say language models should not read them: no session reads those (the promise on /about/ai/).

The notices found, and the papers named by hand, are in research/literature/refusals.jsonl (local, not tracked)."""

from __future__ import annotations

import json
import re
from typing import Any

from .campaign import Campaign, today
from .names import norm_arxiv, paper_id_for

REASON = "says that language models should not read it"
_MACHINE = (
    r"(?:language models?|\bLLMs?\b|\bA\.?I\.?(?=\W|$)|artificial intelligence|machine learning|chat-?bots?|ChatGPT"
    r"|\bClaude\b|data mining)"
)
_NOT = re.compile(
    r"\b(?:(?:must|may|shall|should|do|does|is|are) not|cannot|don't|not (?:be |to be )?(?:permitted|allowed|authori[sz]ed)"
    r"|not (?:give|grant|consent)|no part|no permission|prohibit\w*|forbid\w*|forbidden|refus\w+|object to|opt(?:s|ed)?.out"
    r"|without (?:\w+ ){0,4}(?:permission|consent))\b",
    re.I,
)
_READ = re.compile(
    r"\b(?:read|reading|process(?:ed|ing)?|train(?:ed|ing)?|ingest\w*|feed|fed|feeding|upload\w*|input|scrap(?:e|ed|ing)"
    r"|min(?:e|ed|ing)|summari[sz]\w+|analy[sz]ed?|pars(?:e|ed|ing)|access(?:ed)?|use of this|used? (?:by|with))\b",
    re.I,
)
_MACHINES = re.compile(_MACHINE, re.I)
_NOT_FOR = re.compile(
    rf"\bnot (?:intended |meant |written )?for (?:\w+ ){{0,3}}{_MACHINE}", re.I
)


class Refused(Exception):
    """The paper `p` is not to be read; `why` is the notice, or who named the paper."""

    def __init__(self, p: dict[str, Any], why: str):
        super().__init__(why)
        self.p, self.why = p, why


def notice(text: str) -> str | None:
    """The sentence of a text that asks language models not to read it, or None. It knows English words only, and
    stops at a ban on training or data mining too: whether such a paper may be read is for a person to say."""
    for block in re.split(r"\n\s*\n|\f", text):
        # lines and words are broken in the extracted text
        line = " ".join(re.sub(r"(?<=\w)-\n\s*(?=[a-z])", "", block).split())
        for s in re.split(r"(?<=[.!?;])\s+(?=[A-Z])", line):
            if _MACHINES.search(s) and (
                _NOT_FOR.search(s) or (_NOT.search(s) and _READ.search(s))
            ):
                return s[:300]
    return None


def _key(name: str) -> str:
    """The paper id for an arXiv number; a paper id stays."""
    if name.startswith(("arxiv-", "ref-")):
        return name
    return paper_id_for(norm_arxiv(name))


def _records(c: Campaign) -> dict[str, dict[str, Any]]:
    return c._jsonl(c.dir / "refusals.jsonl")


def record(c: Campaign, name: str, why: str, cleared: bool = False) -> str:
    """Write down that a paper refuses, or that a person has cleared it; its id."""
    rows, pid = _records(c), _key(name)
    rows[pid] = {"id": pid, "why": why, "cleared": cleared, "on": today()}
    tmp = c.dir / "refusals.jsonl.tmp"
    tmp.write_text(
        "".join(
            json.dumps(rows[k], ensure_ascii=False, sort_keys=True) + "\n"
            for k in sorted(rows)
        ),
        encoding="utf-8",
    )
    tmp.replace(c.dir / "refusals.jsonl")
    return pid


def _entry(c: Campaign, p: dict[str, Any]) -> dict[str, Any] | None:
    rows = _records(c)
    ids = [p["id"], *p.get("aliases", [])]
    if p.get("arxiv"):
        ids.append(_key(p["arxiv"]))
    return next((rows[i] for i in ids if i in rows), None)


def refused(c: Campaign, p: dict[str, Any]) -> str | None:
    """Why this paper is known not to be read by a language model, or None."""
    row = _entry(c, p)
    return row["why"] if row and not row["cleared"] else None


def stop_if_refused(c: Campaign, p: dict[str, Any], text: str = "") -> None:
    """Raise `Refused` for a paper known to refuse, or whose text says so (then it is written down)."""
    row = _entry(c, p)
    if row:
        if row["cleared"]:
            return
        raise Refused(p, row["why"])
    found = notice(text)
    if found:
        record(c, p["id"], found)
        raise Refused(p, found)
