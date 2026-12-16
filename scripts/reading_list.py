"""The temporary reading list offered on /contribute/ (Konrad, 2026-12-07): a download, not a page, and not part
of the data package.

Two lists from the local literature campaign, for readers who want to point their own agents at them:

- ``to_read``: works the campaign judged of low relevance and will not read itself;
- ``to_find``: works for which it found no copy (no arXiv version, nothing in the library).

Only bibliographic data and the one-line reason are exported. Never exported: the campaign's seeds and the seeds'
own papers (depth 0), the depth, how a paper was found, findings, notes. Works already handled (their lead used,
their arXiv id or title already an atlas reference) are left out.

    LIT_DIR=/path/to/main/checkout/research/literature uv run python scripts/reading_list.py

writes ``web/contribute/reading-list.json``; the build copies it to ``/contribute/reading-list.json`` when it exists.
"""

from __future__ import annotations

import datetime as dt
import json
import re
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from literature.campaign import LIT, Campaign  # noqa: E402
from literature.leads import held_back  # noqa: E402

OUT = ROOT / "web" / "contribute" / "reading-list.json"
FIELDS = (
    "id",
    "title",
    "authors",
    "year",
    "arxiv",
    "doi",
    "journal_ref",
    "relevance",
    "why",
    "cited_by",
    "missing",
)
ORDER = {"high": 0, "medium": 1, "low": 2}
HANDLED = re.compile(r"already in the atlas|^on hold|duplicate", re.I)
# Remarks about the campaign's own decisions, not about the work: a parenthesis or clause naming a person's decision.
INTERNAL = re.compile(
    r"\s*\((?:[^()]*\b(?:Konrad|open question|queue|lead)\b[^()]*)\)|;\s*[^;]*\b(?:Konrad|open question)\b[^;]*",
    re.I,
)

ABOUT = (
    "A temporary list from the Atlas of Spheres literature campaign, offered for anyone who wants to help, by hand or "
    "with an agent. It is not part of the atlas's data and may change or disappear. 'to_read': works judged of low "
    "relevance that nobody here will read; skim one for statements about homotopy groups or sheaves of spheres "
    "(motivic, classical, C2-equivariant, etale; stable or unstable) and report each with its exact place (theorem, "
    "page) through the form on https://spheres.konradvoelkel.com/contribute/ or as a pull request. 'to_find': works "
    "for which no copy was found; report where an openly accessible copy is (publisher open access, the author's page, "
    "an institutional repository, arXiv under another title) or a DOI. Please send links, not files."
)


def title_key(t: str) -> str:
    return re.sub(r"[^a-z0-9]+", "", re.sub(r"\\[a-zA-Z]+", "", t).lower())[:40]


def atlas_titles(atlas_text: str) -> set[str]:
    refs = atlas_text[atlas_text.index("\nreferences:") :]
    return {
        title_key(m.group(1).strip("'\""))
        for m in re.finditer(r"^    title: (.+)$", refs, re.M)
    }


def build(c: Campaign, atlas_text: str, today: str) -> dict[str, Any]:
    known = atlas_titles(atlas_text)
    lists: dict[str, list[dict[str, Any]]] = {"to_read": [], "to_find": []}
    for p in c.papers.values():
        st, rel = p.get("state"), p.get("relevance")
        if st == "triaged" and rel == "low":
            name = "to_read"
        elif st == "unavailable":
            name = "to_find"
        else:
            continue
        if (
            p.get("depth") == 0
            or held_back(c, p)
            or title_key(p.get("title", "")) in known
        ):
            continue
        why = p.get("relevance_reason") or ""
        if HANDLED.search(
            why
        ):  # the triage says it is handled already (in the atlas, a duplicate, on hold)
            continue
        r = {
            k: p[k]
            for k in (
                "id",
                "title",
                "authors",
                "year",
                "arxiv",
                "doi",
                "journal_ref",
            )
            if p.get(k)
        }
        r["relevance"] = rel
        why = INTERNAL.sub("", why).strip(" ;,")
        if why:
            r["why"] = why
        r["cited_by"] = sum(
            1 for v in p.get("via", []) if str(v).startswith("cited-by:")
        )
        if name == "to_find":
            r["missing"] = (
                "arXiv copy not reachable"
                if p.get("arxiv")
                else "no arXiv version, no copy found"
            )
        lists[name].append({k: r[k] for k in FIELDS if k in r})
    for rows in lists.values():
        rows.sort(
            key=lambda r: (
                ORDER.get(r["relevance"], 3),
                -r["cited_by"],
                r.get("year") or 0,
                r["title"],
            )
        )
    return {"generated": today, "about": ABOUT, **lists}


def main() -> int:
    c = Campaign(LIT)
    data = build(
        c,
        (ROOT / "data" / "atlas.yaml").read_text(encoding="utf-8"),
        dt.date.today().isoformat(),
    )
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(
        json.dumps(data, ensure_ascii=False, indent=1) + "\n", encoding="utf-8"
    )
    print(
        f"{OUT.relative_to(ROOT)}: to_read {len(data['to_read'])}, to_find {len(data['to_find'])}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
