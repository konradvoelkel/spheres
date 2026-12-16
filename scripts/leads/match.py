"""Keyword and author signals on a candidate, and the step from candidate to lead (§3.1-3.3). Pure."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from typing import Any

import deal
from literature.names import author_slug

from .model import Candidate, Lead, Related, Signal, sort_signals
from .profile import Keyword, Profile, normalize

TITLE_FACTOR = 2


def _contains(haystack: str, needle: str) -> bool:
    return f" {needle} " in f" {haystack} "


@deal.pre(lambda text, keywords: all(isinstance(k, Keyword) for k in keywords))
@deal.ensure(
    lambda text, keywords, result: (
        set(result) <= set(keywords)
        and list(result) == sorted(set(result), key=lambda k: k.term)
    )
)
@deal.ensure(
    lambda text, keywords, result: (
        _match(normalize(normalize(text)), keywords) == result
    )
)
def match_keywords(
    text: str, keywords: Sequence[Keyword]
) -> tuple[Keyword, ...]:
    """The configured keywords that occur in `text` as whole words (after normalizing both).
    Normalizing the text first gives the same result."""
    return _match(normalize(text), keywords)


def _match(norm: str, keywords: Sequence[Keyword]) -> tuple[Keyword, ...]:
    return tuple(
        sorted(
            {k for k in keywords if _contains(norm, k.norm)},
            key=lambda k: k.term,
        )
    )


def keyword_signals(
    title: str, abstract: str, profile: Profile
) -> list[Signal]:
    out = []
    in_title = match_keywords(title, profile.keywords)
    if in_title:
        out.append(
            Signal(
                "keyword",
                "title",
                tuple(sorted(k.term for k in in_title)),
                (),
                TITLE_FACTOR * sum(k.weight for k in in_title),
            )
        )
    in_abstract = [
        k
        for k in match_keywords(abstract, profile.keywords)
        if k not in in_title
    ]
    if in_abstract:
        out.append(
            Signal(
                "keyword",
                "abstract",
                tuple(sorted(k.term for k in in_abstract)),
                (),
                sum(k.weight for k in in_abstract),
            )
        )
    return out


def author_signal(
    authors: Sequence[str],
    profile: Profile,
    weights: Mapping[str, Any],
    where: str,
) -> Signal | None:
    """Authors of atlas references among the candidate's authors; the heaviest `max_counted` count."""
    hits = sorted(
        {
            s
            for s in (author_slug(a) for a in authors)
            if s and s in profile.authors
        }
    )
    if not hits:
        return None
    core, other = int(weights["core_weight"]), int(weights["weight"])
    ws = sorted(
        (profile.author_weight(s, core, other) for s in hits), reverse=True
    )
    refs = sorted({r for s in hits for r in profile.authors[s]})
    return Signal(
        "author",
        where,
        tuple(hits),
        tuple(refs),
        sum(ws[: int(weights["max_counted"])]),
    )


def _atlases(title: str, abstract: str, profile: Profile) -> tuple[str, ...]:
    ks = match_keywords(title + " \n " + abstract, profile.keywords)
    return tuple(sorted({a for k in ks for a in k.atlases}))


@deal.ensure(
    lambda cand, profile, config, result: (
        result is None
        or (
            result.key == cand.key
            and set(cand.signals) <= set(result.signals)
            and result.score >= 0
        )
    )
)
def to_lead(
    cand: Candidate, profile: Profile, config: Mapping[str, Any]
) -> Lead | None:
    """The candidate with its keyword and author signals, as a lead; None if nothing fired. An
    author signal is kept for an arXiv paper only in a core category (config arxiv.core)."""
    signals = list(cand.signals)
    if cand.source in ("arxiv", "openalex"):
        signals += keyword_signals(cand.title, cand.abstract, profile)
        core = set(config["arxiv"]["core"])
        if cand.source == "openalex" or set(cand.categories) & core:
            a = author_signal(
                cand.authors,
                profile,
                config["authors"],
                "arxiv" if cand.source == "arxiv" else "openalex",
            )
            if a is not None:
                signals.append(a)
    if not signals:
        return None
    related = cand.related
    cited = {r for s in signals if s.kind == "citation" for r in s.refs}
    named = {
        r for s in signals if s.kind in ("citation", "author") for r in s.refs
    }
    related = related.union(
        Related(
            references=tuple(sorted(named)),
            items=tuple(
                sorted(
                    {i for r in cited for i in profile.items_by_ref.get(r, ())}
                )
            ),
            atlases=_atlases(cand.title, cand.abstract, profile),
        )
    )
    return Lead(
        key=cand.key,
        source=cand.source,
        id=cand.id,
        url=cand.url,
        title=cand.title,
        date=cand.date,
        signals=sort_signals(signals),
        authors=cand.authors,
        categories=cand.categories,
        abstract=cand.abstract,
        doi=cand.doi,
        related=related,
    )


def best_of_week(leads: Sequence[Lead]) -> tuple[Lead, ...]:
    """Leads of several days, one per key (the highest score; ties: the earliest date)."""
    best: dict[str, Lead] = {}
    for x in leads:
        y = best.get(x.key)
        if y is None or (x.score, y.date) > (y.score, x.date):
            best[x.key] = x
    return tuple(sorted(best.values(), key=lambda x: (-x.score, x.key)))
