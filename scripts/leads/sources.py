"""The three sources of the daily program (§3.1): arXiv, OpenAlex, GitHub (mathlib and TauCeti).

Each `collect_*` makes its requests through a `Fetcher`, parses the answers and returns candidates and
a `SourceRun`. This is the boundary: a failed request or an answer that does not parse is a domain
error, caught here and reported in the run record; the other sources go on. The parsers below the
fetch calls are pure and are tested on recorded answers.
"""

from __future__ import annotations

import datetime as dt
import json
import re
import urllib.parse
import xml.etree.ElementTree as ET
from collections.abc import Callable, Iterable, Mapping, Sequence
from typing import Any

from literature.arxiv import ATOM, parse_atom
from literature.names import norm_arxiv

from .model import (
    ABSTRACT_MAX,
    CITATION_WEIGHT,
    LEAN_WEIGHT,
    Candidate,
    Related,
    Signal,
    SourceRun,
    sort_signals,
)
from .net import Fetcher, FetchError
from .profile import Profile, lean_words, short_name

ARXIV_API = "https://export.arxiv.org/api/query"
OPENALEX = "https://api.openalex.org/works"
GITHUB = "https://api.github.com/repos"
MATHLIB = "leanprover-community/mathlib4"
TAUCETI = "TauCetiProject/TauCeti"
LEAN_KEYWORD_WEIGHT = 2
OPENALEX_CHUNK = 50
_ARXIV_ID = re.compile(r"^(\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7})$")
_ARXIV_URL = re.compile(r"arxiv\.org/(?:abs|pdf)/([^\s?#v]+(?:v\d+)?)")
_DATE = re.compile(r"^\d{4}-\d{2}-\d{2}")
# errors of an answer that does not have the expected shape
BAD_ANSWER = (ValueError, KeyError, TypeError, IndexError, ET.ParseError)


def _day(d: str, delta: int) -> dt.date:
    return dt.date.fromisoformat(d) + dt.timedelta(days=delta)


def _cut(text: str) -> str:
    t = " ".join(text.split())
    return t if len(t) <= ABSTRACT_MAX else t[: ABSTRACT_MAX - 1] + "…"


def _guard(
    name: str,
    fetcher: Fetcher,
    work: Callable[[], tuple[list[Candidate], int]],
) -> tuple[list[Candidate], SourceRun]:
    before = fetcher.requests
    try:
        cands, items = work()
    except FetchError as ex:
        return [], SourceRun(False, fetcher.requests - before, 0, str(ex)[:300])
    except BAD_ANSWER as ex:
        return [], SourceRun(
            False,
            fetcher.requests - before,
            0,
            f"{name}: unexpected answer: {type(ex).__name__}: {ex}"[:300],
        )
    return cands, SourceRun(True, fetcher.requests - before, items)


# ---- arXiv -------------------------------------------------------------------------------------


def arxiv_query_url(
    categories: Sequence[str], date: str, window: int, start: int, n: int
) -> str:
    cats = " OR ".join(f"cat:{c}" for c in categories)
    lo = _day(date, -window).strftime("%Y%m%d0000")
    hi = _day(date, 0).strftime("%Y%m%d0000")
    return (
        ARXIV_API
        + "?"
        + urllib.parse.urlencode(
            {
                "search_query": f"({cats}) AND submittedDate:[{lo} TO {hi}]",
                "start": start,
                "max_results": n,
                "sortBy": "submittedDate",
                "sortOrder": "ascending",
            }
        )
    )


def _published(xml: bytes) -> dict[str, str]:
    out = {}
    for e in ET.fromstring(xml).findall("a:entry", ATOM):
        m = re.search(
            r"arxiv\.org/abs/(.+?)(v\d+)?$", e.findtext("a:id", "", ATOM)
        )
        if m:
            out[m.group(1)] = e.findtext("a:published", "", ATOM)[:10]
    return out


def parse_arxiv(xml: bytes) -> tuple[int, list[Candidate]]:
    """Candidates from one arXiv API answer (Atom), with `literature.arxiv.parse_atom`."""
    total, papers = parse_atom(xml)
    dates = _published(xml)
    out = []
    for p in papers:
        aid = norm_arxiv(p["arxiv"])
        if not _ARXIV_ID.match(aid) or not p["title"]:
            continue
        out.append(
            Candidate(
                key=f"arxiv:{aid}",
                source="arxiv",
                id=aid,
                url=f"https://arxiv.org/abs/{aid}",
                title=" ".join(p["title"].split()),
                date=dates.get(p["arxiv"], "") or f"{p['year']}-01-01",
                authors=tuple(p["authors"]),
                categories=tuple(sorted({c for c in p["categories"] if c})),
                abstract=_cut(p["abstract"]),
                doi=(p.get("doi") or "").lower(),
            )
        )
    return total, out


def collect_arxiv(
    fetcher: Fetcher, config: Mapping[str, Any], date: str
) -> tuple[list[Candidate], SourceRun]:
    c = config["arxiv"]

    def work() -> tuple[list[Candidate], int]:
        out: list[Candidate] = []
        seen = 0
        for page in range(int(c["max_pages"])):
            n = int(c["page_size"])
            url = arxiv_query_url(
                c["categories"], date, int(c["window_days"]), page * n, n
            )
            total, cands = parse_arxiv(fetcher.get(url, "application/atom+xml"))
            out += cands
            seen += len(cands)
            if len(cands) < n or (page + 1) * n >= total:
                break
        return out, seen

    return _guard("arxiv", fetcher, work)


# ---- OpenAlex ----------------------------------------------------------------------------------


def _doi_of(url: Any) -> str:
    s = str(url or "").lower()
    return s.removeprefix("https://doi.org/").removeprefix("http://doi.org/")


def _wid(url: Any) -> str:
    return str(url or "").rsplit("/", 1)[-1]


def openalex_url(filter_: str, page: int, per_page: int, select: str) -> str:
    return (
        OPENALEX
        + "?"
        + urllib.parse.urlencode(
            {
                "filter": filter_,
                "per-page": per_page,
                "page": page,
                "select": select,
                "sort": "publication_date:desc",
            },
            safe=":|,",
        )
    )


def parse_resolve(data: bytes, ref_dois: Mapping[str, str]) -> dict[str, str]:
    """OpenAlex work id -> atlas reference id, from a `filter=doi:…` answer."""
    out = {}
    for w in json.loads(data)["results"]:
        d = _doi_of(w.get("doi"))
        if d in ref_dois and w.get("id"):
            out[_wid(w["id"])] = ref_dois[d]
    return out


def _arxiv_of_work(w: Mapping[str, Any]) -> str:
    d = _doi_of(w.get("doi"))
    if d.startswith("10.48550/arxiv."):
        return norm_arxiv(d.removeprefix("10.48550/arxiv."))
    for loc in [w.get("primary_location") or {}, *(w.get("locations") or [])]:
        for k in ("landing_page_url", "pdf_url"):
            m = _ARXIV_URL.search(str((loc or {}).get(k) or ""))
            if m:
                return norm_arxiv(m.group(1))
    return ""


def parse_citing(
    data: bytes, wid_to_ref: Mapping[str, str], ignore: Iterable[str] = ()
) -> tuple[int, list[Candidate]]:
    """Candidates from a `filter=cites:…` answer: works citing atlas references."""
    body = json.loads(data)
    out = []
    for w in body["results"]:
        title = " ".join(
            str(w.get("title") or w.get("display_name") or "").split()
        )
        date = str(w.get("publication_date") or "")
        if not title or not _DATE.match(date):
            continue
        refs = sorted(
            {
                wid_to_ref[_wid(r)]
                for r in w.get("referenced_works") or []
                if _wid(r) in wid_to_ref
            }
            - set(ignore)
        )
        if not refs:
            continue
        aid = _arxiv_of_work(w)
        doi = _doi_of(w.get("doi"))
        wid = _wid(w.get("id"))
        if aid and _ARXIV_ID.match(aid):
            key, ident, url = (
                f"arxiv:{aid}",
                aid,
                f"https://arxiv.org/abs/{aid}",
            )
        elif doi:
            key, ident, url = f"doi:{doi}", doi, f"https://doi.org/{doi}"
        else:
            key, ident, url = (
                f"openalex:{wid}",
                wid,
                f"https://openalex.org/{wid}",
            )
        out.append(
            Candidate(
                key=key,
                source="openalex",
                id=ident,
                url=url,
                title=title,
                date=date[:10],
                signals=(
                    Signal(
                        "citation",
                        "openalex",
                        (),
                        tuple(refs),
                        CITATION_WEIGHT * len(refs),
                    ),
                ),
                authors=tuple(
                    " ".join(str(a["author"]["display_name"]).split())
                    for a in w.get("authorships") or []
                    if (a.get("author") or {}).get("display_name")
                ),
                doi=doi if not doi.startswith("10.48550/") else "",
            )
        )
    return int(body.get("meta", {}).get("count", len(out))), out


def _chunks(xs: Sequence[str], n: int) -> Iterable[Sequence[str]]:
    for i in range(0, len(xs), n):
        yield xs[i : i + n]


def collect_openalex(
    fetcher: Fetcher, profile: Profile, config: Mapping[str, Any], date: str
) -> tuple[list[Candidate], SourceRun]:
    c = config["openalex"]
    per_page = int(c["per_page"])

    def work() -> tuple[list[Candidate], int]:
        wid_to_ref: dict[str, str] = {}
        for chunk in _chunks(sorted(profile.ref_dois), OPENALEX_CHUNK):
            url = openalex_url("doi:" + "|".join(chunk), 1, per_page, "id,doi")
            wid_to_ref.update(parse_resolve(fetcher.get(url), profile.ref_dois))
        since = _day(date, -int(c["window_days"])).isoformat()
        out: list[Candidate] = []
        for chunk in _chunks(sorted(wid_to_ref), OPENALEX_CHUNK):
            for page in range(1, int(c["max_pages"]) + 1):
                url = openalex_url(
                    f"cites:{'|'.join(chunk)},from_publication_date:{since}",
                    page,
                    per_page,
                    "id,doi,title,publication_date,authorships,"
                    "referenced_works,primary_location,locations",
                )
                count, cands = parse_citing(
                    fetcher.get(url),
                    wid_to_ref,
                    config.get("citation_ignore") or (),
                )
                out += cands
                if page * per_page >= count:
                    break
        return out, len(out)

    return _guard("openalex", fetcher, work)


# ---- GitHub: TauCeti and mathlib ---------------------------------------------------------------

_DECL = re.compile(
    r"^([+-])\s*(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|scoped)\s+)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|opaque|axiom)\s+"
    r"([^\s:({\[]+)",
    re.M,
)
_TAG = re.compile(r"^main-(\d{4}-\d{2}-\d{2})$")
_PR = re.compile(r"\(#(\d+)\)\s*$")


def decls_in_patch(patch: str) -> tuple[set[str], set[str]]:
    """Declarations a unified diff adds and removes (a name on both sides was edited, not removed)."""
    added: set[str] = set()
    removed: set[str] = set()
    for m in _DECL.finditer(patch):
        if m.group(0).startswith(("+++", "---")):
            continue
        (added if m.group(1) == "+" else removed).add(m.group(2))
    return added - removed, removed - added


def lean_keyword_hits(text: str, profile: Profile) -> tuple[str, ...]:
    words = f" {lean_words(text)} "
    return tuple(k for k in profile.lean_keywords if f" {k} " in words)


def _need_hits(
    names: Iterable[str], profile: Profile
) -> dict[str, tuple[str, ...]]:
    """Needed declarations (full names) whose short name is among `names` -> what needs them."""
    shorts = {short_name(n) for n in names}
    return {
        need: items
        for need, items in profile.lean_needs.items()
        if short_name(need) in shorts
    }


def latest_tag(tags: Sequence[Mapping[str, Any]], date: str) -> str:
    """The newest `main-YYYY-MM-DD` tag not after `date` ('' if none)."""
    names = [
        str(t["name"])
        for t in tags
        if (m := _TAG.match(str(t.get("name") or ""))) and m.group(1) <= date
    ]
    return max(names, default="")


def parse_tauceti_compare(
    data: bytes, tag: str, date: str, profile: Profile
) -> list[Candidate]:
    body = json.loads(data)
    added: set[str] = set()
    removed: set[str] = set()
    for f in body.get("files") or []:
        if str(f.get("filename", "")).endswith(".lean") and f.get("patch"):
            a, r = decls_in_patch(str(f["patch"]))
            added |= a
            removed |= r
    removed -= added
    url = f"https://github.com/{TAUCETI}/releases/tag/{tag}"
    out = []
    for need, items in sorted(_need_hits(added, profile).items()):
        out.append(
            Candidate(
                key=f"tauceti:{need}",
                source="tauceti",
                id=need,
                url=url,
                title=f"TauCeti {tag} adds {short_name(need)}, needed by {', '.join(items)}",
                date=date,
                signals=(
                    Signal(
                        "lean", "tauceti", (f"adds {need}",), (), LEAN_WEIGHT
                    ),
                ),
                related=Related(items=items),
            )
        )
    for used in sorted(profile.tauceti_used):
        if short_name(used) in {short_name(r) for r in removed}:
            out.append(
                Candidate(
                    key=f"tauceti-removed:{used}",
                    source="tauceti",
                    id=used,
                    url=url,
                    title=f"TauCeti {tag} removes or renames {used} (used by the atlas's Lean files)",
                    date=date,
                    signals=(
                        Signal(
                            "lean",
                            "tauceti",
                            (f"removes {used}",),
                            (),
                            LEAN_WEIGHT,
                        ),
                    ),
                )
            )
    for name in sorted(added):
        hits = lean_keyword_hits(name, profile)
        if hits and not any(c.id.endswith(name) for c in out):
            out.append(
                Candidate(
                    key=f"tauceti:{name}",
                    source="tauceti",
                    id=name,
                    url=url,
                    title=f"TauCeti {tag} adds {name}",
                    date=date,
                    signals=(
                        Signal(
                            "keyword",
                            "tauceti",
                            hits,
                            (),
                            LEAN_KEYWORD_WEIGHT * len(hits),
                        ),
                    ),
                )
            )
    return out


def collect_tauceti(
    fetcher: Fetcher, profile: Profile, date: str
) -> tuple[list[Candidate], SourceRun]:
    def work() -> tuple[list[Candidate], int]:
        tags = json.loads(fetcher.get(f"{GITHUB}/{TAUCETI}/tags?per_page=100"))
        tag = latest_tag(tags, date)
        if not tag or not profile.tauceti_pin or tag <= profile.tauceti_pin:
            return [], 0
        data = fetcher.get(
            f"{GITHUB}/{TAUCETI}/compare/{profile.tauceti_pin}...{tag}"
        )
        cands = parse_tauceti_compare(data, tag, date, profile)
        return cands, len(cands)

    return _guard("tauceti", fetcher, work)


def mathlib_commit_candidate(
    c: Mapping[str, Any], profile: Profile, patch_decls: set[str] | None = None
) -> Candidate | None:
    msg = str(c["commit"]["message"])
    title = msg.splitlines()[0].strip() if msg.strip() else ""
    if not title:
        return None
    m = _PR.search(title)
    pr = int(m.group(1)) if m else None
    signals: list[Signal] = []
    hits = lean_keyword_hits(title, profile)
    if hits:
        signals.append(
            Signal(
                "keyword", "mathlib", hits, (), LEAN_KEYWORD_WEIGHT * len(hits)
            )
        )
    # only declarations the commit adds: a needed name in a title (a type mathlib already has, as
    # `QuadraticForm`) says nothing (first live run, 2026-12-07)
    needs = _need_hits(patch_decls or set(), profile)
    terms = {f"needs {n}" for n in needs}
    items = {i for v in needs.values() for i in v}
    if pr is not None and pr in profile.mathlib_open_prs:
        terms.add(f"merges #{pr}")
        items |= set(profile.mathlib_open_prs[pr])
    if terms:
        signals.append(
            Signal(
                "lean",
                "mathlib",
                tuple(sorted(terms)),
                (),
                LEAN_WEIGHT * len(terms),
            )
        )
    if not signals:
        return None
    sha = str(c["sha"])
    return Candidate(
        key=f"mathlib:pr-{pr}" if pr is not None else f"mathlib:{sha[:12]}",
        source="mathlib",
        id=f"#{pr}" if pr is not None else sha[:12],
        url=(
            f"https://github.com/{MATHLIB}/pull/{pr}"
            if pr is not None
            else f"https://github.com/{MATHLIB}/commit/{sha}"
        ),
        title=title,
        date=str(c["commit"]["committer"]["date"])[:10],
        signals=sort_signals(signals),
        authors=tuple(
            x
            for x in [str((c["commit"].get("author") or {}).get("name") or "")]
            if x
        ),
        related=Related(items=tuple(sorted(items))),
    )


def mathlib_worth_detail(c: Mapping[str, Any], profile: Profile) -> bool:
    """Whether a commit's diff is worth a request: its title has a Lean keyword, merges an open PR,
    or names (in words) a declaration the atlas needs. The diff then decides (§3.1)."""
    msg = str(c["commit"]["message"])
    title = msg.splitlines()[0].strip() if msg.strip() else ""
    if not title:
        return False
    if lean_keyword_hits(title, profile):
        return True
    m = _PR.search(title)
    if m and int(m.group(1)) in profile.mathlib_open_prs:
        return True
    words = f" {lean_words(title)} "
    return any(
        f" {lean_words(short_name(n))} " in words for n in profile.lean_needs
    )


def mathlib_pr_candidate(
    pr: int, data: bytes, profile: Profile, date: str
) -> Candidate | None:
    """A PR an effort lists as open, if it has been merged (GitHub's flag, or bors' title)."""
    p = json.loads(data)
    title = str(p.get("title") or "")
    merged = bool(p.get("merged")) or (
        p.get("state") == "closed" and title.startswith("[Merged by Bors]")
    )
    if not merged:
        return None
    when = str(p.get("merged_at") or p.get("closed_at") or date)[:10]
    return Candidate(
        key=f"mathlib:pr-{pr}",
        source="mathlib",
        id=f"#{pr}",
        url=f"https://github.com/{MATHLIB}/pull/{pr}",
        title=title or f"mathlib PR #{pr}",
        date=when,
        signals=(
            Signal("lean", "mathlib", (f"merges #{pr}",), (), LEAN_WEIGHT),
        ),
        related=Related(items=profile.mathlib_open_prs[pr]),
    )


def collect_mathlib(
    fetcher: Fetcher, profile: Profile, config: Mapping[str, Any], date: str
) -> tuple[list[Candidate], SourceRun]:
    c = config["github"]

    def work() -> tuple[list[Candidate], int]:
        since = _day(date, -int(c["mathlib_window_days"])).isoformat()
        commits: list[Mapping[str, Any]] = []
        for page in (1, 2, 3):
            url = (
                f"{GITHUB}/{MATHLIB}/commits?since={since}T00:00:00Z"
                f"&until={date}T00:00:00Z&per_page=100&page={page}"
            )
            batch = json.loads(fetcher.get(url))
            commits += batch
            if len(batch) < 100:
                break
        out: list[Candidate] = []
        details = 0
        for cm in commits:
            cand = mathlib_commit_candidate(cm, profile)
            if not mathlib_worth_detail(cm, profile):
                continue
            if details < int(c["max_commit_details"]):
                details += 1
                full = json.loads(
                    fetcher.get(f"{GITHUB}/{MATHLIB}/commits/{cm['sha']}")
                )
                decls: set[str] = set()
                gone: set[str] = set()
                for f in full.get("files") or []:
                    if f.get("patch"):
                        a, r = decls_in_patch(str(f["patch"]))
                        decls |= a
                        gone |= r
                cand = (
                    mathlib_commit_candidate(cm, profile, decls - gone) or cand
                )
            if cand is not None:
                out.append(cand)
        for pr in sorted(profile.mathlib_open_prs):
            cand = mathlib_pr_candidate(
                pr, fetcher.get(f"{GITHUB}/{MATHLIB}/pulls/{pr}"), profile, date
            )
            if cand is not None:
                out.append(cand)
        return out, len(commits)

    return _guard("mathlib", fetcher, work)
