"""The notice of a paper that language models should not read it (the promise on /about/ai/). Used by the campaign
(refusals.py) and by the weekly leads (scripts/leads/weekly.py); it imports nothing of either."""

from __future__ import annotations

import re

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
