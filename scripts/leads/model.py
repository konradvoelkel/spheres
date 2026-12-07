"""The typed core of the leads pipeline: signals, leads, runs, score, merge, de-duplication, the file
format (research/leads-pipeline.md §3).

Pure functions on frozen dataclasses. Invariants are checked in `__post_init__` and raised as
`deal.InvContractError`; pre- and postconditions are `deal` contracts (SPEC §15.4, the EiPy notes). A
violation is a bug in this repository, never a problem of the input: bad input is rejected at the
boundary (`sources.py`, `daily.py`) as a domain error before it reaches these types.
"""

from __future__ import annotations

import json
import re
from collections.abc import Iterable, Mapping, Sequence
from dataclasses import dataclass, field, replace
from typing import Any

import deal

SCHEMA_VERSION = 1
GENERATOR = "find_leads 1"

KINDS = ("keyword", "author", "citation", "lean")
WHERE = ("title", "abstract", "arxiv", "openalex", "mathlib", "tauceti")
SOURCES = ("arxiv", "openalex", "mathlib", "tauceti")
# key prefixes allowed per source (a citing work is keyed by its arXiv id when it has one)
KEY_PREFIXES: Mapping[str, tuple[str, ...]] = {
    "arxiv": ("arxiv:",),
    "openalex": ("arxiv:", "doi:", "openalex:"),
    "mathlib": ("mathlib:",),
    "tauceti": ("tauceti:", "tauceti-removed:"),
}
# What one matched reference or Lean term weighs, and the most a kind can add to a score.
CITATION_WEIGHT = 2  # one cited reference alone stays below the threshold of 3
LEAN_WEIGHT = 4
CAPS: Mapping[str, int] = {
    "keyword": 6,
    "author": 6,
    "citation": 12,
    "lean": 8,
}
ABSTRACT_MAX = 1500
_DATE = re.compile(r"^\d{4}-\d{2}-\d{2}$")


def _inv(ok: bool, what: str) -> None:
    if not ok:
        raise deal.InvContractError(what)


def _sorted_unique(xs: Sequence[str]) -> bool:
    return list(xs) == sorted(set(xs))


@dataclass(frozen=True)
class Signal:
    """Why a lead fired: a kind, where it fired, the matched terms and the atlas references behind it,
    and what it weighs."""

    kind: str
    where: str
    terms: tuple[str, ...] = ()
    refs: tuple[str, ...] = ()
    weight: int = 0

    def __post_init__(self) -> None:
        _inv(self.kind in KINDS, f"signal kind {self.kind!r}")
        _inv(self.where in WHERE, f"signal where {self.where!r}")
        _inv(_sorted_unique(self.terms), "signal terms sorted and unique")
        _inv(_sorted_unique(self.refs), "signal refs sorted and unique")
        _inv(self.weight >= 0, "signal weight >= 0")
        _inv(bool(self.terms or self.refs), "a signal names what matched")

    def as_json(self) -> dict[str, Any]:
        return {
            "kind": self.kind,
            "refs": list(self.refs),
            "terms": list(self.terms),
            "weight": self.weight,
            "where": self.where,
        }


@dataclass(frozen=True)
class Related:
    references: tuple[str, ...] = ()
    items: tuple[str, ...] = ()
    atlases: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        for name in ("references", "items", "atlases"):
            _inv(
                _sorted_unique(getattr(self, name)),
                f"related.{name} sorted and unique",
            )

    def union(self, other: Related) -> Related:
        return Related(
            tuple(sorted(set(self.references) | set(other.references))),
            tuple(sorted(set(self.items) | set(other.items))),
            tuple(sorted(set(self.atlases) | set(other.atlases))),
        )

    def as_json(self) -> dict[str, Any]:
        return {
            "atlases": list(self.atlases),
            "items": list(self.items),
            "references": list(self.references),
        }


@deal.pre(lambda signals: all(isinstance(s, Signal) for s in signals))
@deal.post(lambda result: result >= 0)
def score_of(signals: Iterable[Signal]) -> int:
    """The sum of the signal weights, each kind capped (CAPS). Monotone: a further signal never
    lowers it (checked by the tests)."""
    per_kind: dict[str, int] = {}
    for s in signals:
        per_kind[s.kind] = per_kind.get(s.kind, 0) + s.weight
    return sum(min(w, CAPS[k]) for k, w in per_kind.items())


@dataclass(frozen=True)
class Lead:
    key: str
    source: str
    id: str
    url: str
    title: str
    date: str
    signals: tuple[Signal, ...]
    authors: tuple[str, ...] = ()
    categories: tuple[str, ...] = ()
    abstract: str = ""
    doi: str = ""
    related: Related = field(default_factory=Related)
    score: int = -1  # -1: computed from the signals

    def __post_init__(self) -> None:
        if self.score == -1:
            object.__setattr__(self, "score", score_of(self.signals))
        _inv(self.source in SOURCES, f"lead source {self.source!r}")
        _inv(
            self.key.startswith(KEY_PREFIXES[self.source]),
            f"lead key {self.key!r} fits source {self.source}",
        )
        _inv(bool(self.id) and bool(self.title), "a lead has an id and a title")
        _inv(self.url.startswith("https://"), f"lead url {self.url!r}")
        _inv(bool(_DATE.match(self.date)), f"lead date {self.date!r}")
        _inv(len(self.signals) >= 1, "a lead has a signal")
        _inv(
            list(self.signals) == sorted(set(self.signals), key=_signal_key),
            "signals sorted and unique",
        )
        _inv(self.score == score_of(self.signals), "score = score_of(signals)")
        _inv(len(self.abstract) <= ABSTRACT_MAX, "abstract cut")
        _inv(_sorted_unique(self.categories), "categories sorted and unique")

    def as_json(self) -> dict[str, Any]:
        return {
            "abstract": self.abstract,
            "authors": list(self.authors),
            "categories": list(self.categories),
            "date": self.date,
            "doi": self.doi,
            "id": self.id,
            "key": self.key,
            "record": "lead",
            "related": self.related.as_json(),
            "score": self.score,
            "signals": [s.as_json() for s in self.signals],
            "source": self.source,
            "title": self.title,
            "url": self.url,
        }


def _signal_key(s: Signal) -> tuple[str, str, tuple[str, ...], tuple[str, ...]]:
    return (s.kind, s.where, s.terms, s.refs)


def sort_signals(signals: Iterable[Signal]) -> tuple[Signal, ...]:
    return tuple(sorted(set(signals), key=_signal_key))


def lead_order(lead: Lead) -> tuple[int, str]:
    return (-lead.score, lead.key)


@dataclass(frozen=True)
class SourceRun:
    """What one source did today: requests made, items seen, and an error (a domain error) if any."""

    ok: bool
    requests: int = 0
    items: int = 0
    error: str | None = None

    def __post_init__(self) -> None:
        _inv(self.requests >= 0 and self.items >= 0, "counts >= 0")
        _inv(self.ok == (self.error is None), "ok iff no error")

    def as_json(self) -> dict[str, Any]:
        return {
            "error": self.error,
            "items": self.items,
            "ok": self.ok,
            "requests": self.requests,
        }


@dataclass(frozen=True)
class Run:
    date: str
    sources: Mapping[str, SourceRun]
    leads: int

    def __post_init__(self) -> None:
        _inv(bool(_DATE.match(self.date)), f"run date {self.date!r}")
        _inv(set(self.sources) <= set(SOURCES), "known sources")
        _inv(self.leads >= 0, "lead count >= 0")

    @property
    def ok(self) -> bool:
        return all(s.ok for s in self.sources.values())

    def as_json(self) -> dict[str, Any]:
        return {
            "date": self.date,
            "generator": GENERATOR,
            "leads": self.leads,
            "record": "run",
            "schema": SCHEMA_VERSION,
            "sources": {
                k: self.sources[k].as_json() for k in sorted(self.sources)
            },
        }


# ---- merge and de-duplication ------------------------------------------------------------------

_SOURCE_PREFERENCE = {"arxiv": 0, "openalex": 1, "mathlib": 2, "tauceti": 3}


@dataclass(frozen=True)
class Candidate:
    """A paper, commit or declaration a source found, before keyword and author matching: the
    fields of a lead, with the source's own signals (citation, Lean) only, possibly none."""

    key: str
    source: str
    id: str
    url: str
    title: str
    date: str
    signals: tuple[Signal, ...] = ()
    authors: tuple[str, ...] = ()
    categories: tuple[str, ...] = ()
    abstract: str = ""
    doi: str = ""
    related: Related = field(default_factory=Related)

    def __post_init__(self) -> None:
        _inv(self.source in SOURCES, f"candidate source {self.source!r}")
        _inv(
            self.key.startswith(KEY_PREFIXES[self.source]),
            f"candidate key {self.key!r} fits source {self.source}",
        )
        _inv(
            list(self.signals) == list(sort_signals(self.signals)),
            "signals sorted and unique",
        )
        _inv(
            all(
                s.kind in ("citation", "lean")
                or s.where in ("mathlib", "tauceti")
                for s in self.signals
            ),
            "a source gives citation and Lean signals, and keywords on Lean text",
        )


def _merge_signals(signals: Iterable[Signal]) -> tuple[Signal, ...]:
    """Citation and Lean signals of one kind and place merge into one (union of refs and terms,
    weight recomputed); keyword and author signals are kept as they are."""
    out: list[Signal] = []
    pooled: dict[tuple[str, str], tuple[set[str], set[str]]] = {}
    for s in signals:
        if s.kind in ("citation", "lean"):
            terms, refs = pooled.setdefault((s.kind, s.where), (set(), set()))
            terms |= set(s.terms)
            refs |= set(s.refs)
        else:
            out.append(s)
    for (kind, where), (terms, refs) in pooled.items():
        n = len(refs) if kind == "citation" else len(terms)
        w = CITATION_WEIGHT if kind == "citation" else LEAN_WEIGHT
        out.append(
            Signal(
                kind, where, tuple(sorted(terms)), tuple(sorted(refs)), w * n
            )
        )
    return sort_signals(out)


def _merge_two(a: Candidate, b: Candidate) -> Candidate:
    first, second = sorted(
        (a, b), key=lambda x: (_SOURCE_PREFERENCE[x.source], x.date, x.id)
    )
    return replace(
        first,
        signals=_merge_signals((*a.signals, *b.signals)),
        authors=first.authors or second.authors,
        categories=first.categories or second.categories,
        abstract=first.abstract or second.abstract,
        doi=first.doi or second.doi,
        related=a.related.union(b.related),
    )


def _covers(result: Sequence[Candidate], x: Candidate) -> bool:
    """Every signal of `x` survives in the merged candidate of its key."""
    merged = next(r for r in result if r.key == x.key)
    return all(
        any(
            t.kind == s.kind
            and t.where == s.where
            and set(s.terms) <= set(t.terms)
            and set(s.refs) <= set(t.refs)
            for t in merged.signals
        )
        for s in x.signals
    )


@deal.pre(lambda cands: all(isinstance(x, Candidate) for x in cands))
@deal.ensure(lambda cands, result: len({x.key for x in result}) == len(result))
@deal.ensure(
    lambda cands, result: {x.key for x in result} == {x.key for x in cands}
)
@deal.ensure(
    lambda cands, result: (
        [x.key for x in result] == sorted(x.key for x in result)
    )
)
@deal.ensure(lambda cands, result: all(_covers(result, x) for x in cands))
def merge(cands: Sequence[Candidate]) -> tuple[Candidate, ...]:
    """One candidate per key: signals and relations united, metadata from the preferred source
    (arXiv before OpenAlex), sorted by key."""
    by_key: dict[str, Candidate] = {}
    for x in cands:
        by_key[x.key] = _merge_two(by_key[x.key], x) if x.key in by_key else x
    return tuple(by_key[k] for k in sorted(by_key))


@dataclass(frozen=True)
class Known:
    """What the atlas and the earlier days already have."""

    seen_keys: frozenset[str] = frozenset()
    arxiv_ids: frozenset[str] = frozenset()
    dois: frozenset[str] = frozenset()
    title_keys: frozenset[str] = frozenset()
    mathlib_prs: frozenset[int] = frozenset()


def _known_by_atlas(lead: Lead, known: Known, title_key_of: Any) -> bool:
    if lead.key.startswith("arxiv:") and lead.key[6:] in known.arxiv_ids:
        return True
    if lead.doi and lead.doi.lower() in known.dois:
        return True
    if lead.source in ("arxiv", "openalex") and (
        title_key_of(lead.title) in known.title_keys
    ):
        return True
    m = re.match(r"mathlib:pr-(\d+)$", lead.key)
    return bool(m and int(m.group(1)) in known.mathlib_prs)


@deal.ensure(
    lambda leads, known, title_key_of, min_score, result: (
        set(result) <= set(leads)
    )
)
@deal.ensure(
    lambda leads, known, title_key_of, min_score, result: all(
        x.key not in known.seen_keys and x.score >= min_score for x in result
    )
)
@deal.ensure(
    lambda leads, known, title_key_of, min_score, result: (
        list(result) == sorted(result, key=lead_order)
    )
)
def dedupe(
    leads: Sequence[Lead], known: Known, title_key_of: Any, min_score: int
) -> tuple[Lead, ...]:
    """Drop leads seen on an earlier day, leads the atlas already has, and leads below the
    threshold."""
    return tuple(
        sorted(
            (
                x
                for x in leads
                if x.key not in known.seen_keys
                and x.score >= min_score
                and not _known_by_atlas(x, known, title_key_of)
            ),
            key=lead_order,
        )
    )


# ---- the file format --------------------------------------------------------------------------


def _dump(obj: Mapping[str, Any]) -> str:
    return json.dumps(obj, ensure_ascii=False, sort_keys=True)


@deal.pre(lambda run, leads: run.leads == len(leads))
@deal.pre(lambda run, leads: list(leads) == sorted(leads, key=lead_order))
@deal.ensure(
    lambda run, leads, result: (
        result.count("\n") == len(leads) + 1 and result.endswith("\n")
    )
)
@deal.ensure(
    lambda run, leads, result: parse_file(result) == (run, tuple(leads))
)
def serialize(run: Run, leads: Sequence[Lead]) -> str:
    """The day's file: the run record, then one line per lead."""
    return "".join(
        _dump(x) + "\n" for x in (run.as_json(), *(x.as_json() for x in leads))
    )


def signal_from_json(d: Mapping[str, Any]) -> Signal:
    return Signal(
        d["kind"],
        d["where"],
        tuple(d["terms"]),
        tuple(d["refs"]),
        int(d["weight"]),
    )


def lead_from_json(d: Mapping[str, Any]) -> Lead:
    r = d["related"]
    return Lead(
        key=d["key"],
        source=d["source"],
        id=d["id"],
        url=d["url"],
        title=d["title"],
        date=d["date"],
        signals=tuple(signal_from_json(s) for s in d["signals"]),
        authors=tuple(d["authors"]),
        categories=tuple(d["categories"]),
        abstract=d["abstract"],
        doi=d["doi"],
        related=Related(
            tuple(r["references"]), tuple(r["items"]), tuple(r["atlases"])
        ),
        score=int(d["score"]),
    )


def run_from_json(d: Mapping[str, Any]) -> Run:
    return Run(
        date=d["date"],
        sources={
            k: SourceRun(v["ok"], v["requests"], v["items"], v["error"])
            for k, v in d["sources"].items()
        },
        leads=int(d["leads"]),
    )


def parse_file(text: str) -> tuple[Run, tuple[Lead, ...]]:
    """The inverse of `serialize` (for files this program wrote; schema checks are the boundary's)."""
    lines = [json.loads(x) for x in text.splitlines() if x.strip()]
    if not lines or lines[0].get("record") != "run":
        raise ValueError("a leads file starts with its run record")
    return run_from_json(lines[0]), tuple(lead_from_json(x) for x in lines[1:])
