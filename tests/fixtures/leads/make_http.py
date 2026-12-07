"""Writes the recorded answers of the leads tests (`http/`), for the synthetic atlas in `repo/` and
the configuration `config.yaml`, on the day `DATE`. Every paper, title, author and declaration here
is invented. The URLs come from the program's own URL builders, so a change of the request format
shows up as a failing replay test: rerun this script, then read the diff.

    uv run python tests/fixtures/leads/make_http.py
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any
from xml.sax.saxutils import escape

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))

from leads import sources  # noqa: E402

DATE = "2026-12-07"
OUT = HERE / "http"

# ---- arXiv: seven papers in two pages of four ---------------------------------------------------

PAPERS: list[dict[str, Any]] = [
    {  # keywords in the title; also cited (merges with the OpenAlex work below)
        "id": "2612.90001v1",
        "date": "2026-12-01",
        "title": "Toda brackets and the stable stems in a toy range",
        "abstract": "We compute something invented for a test.",
        "authors": ["Ada Alpha", "Zed Zeta"],
        "cats": ["math.AT"],
    },
    {  # two core authors in a core category, no keyword: kept (2 + 2)
        "id": "2612.90002v1",
        "date": "2026-12-02",
        "title": "Graph colourings revisited",
        "abstract": "Nothing about spheres.",
        "authors": ["Ada Alpha", "Bert Beta"],
        "cats": ["math.AT", "math.CO"],
    },
    {  # one core author alone: dropped (2)
        "id": "2612.90003v1",
        "date": "2026-12-03",
        "title": "Graph colourings II",
        "abstract": "Still nothing about spheres.",
        "authors": ["Bert Beta"],
        "cats": ["math.AT"],
    },
    {  # two core authors outside a core category: no author signal, dropped
        "id": "2612.90004v1",
        "date": "2026-12-03",
        "title": "Knots for a test",
        "abstract": "Geometric topology only.",
        "authors": ["Ada Alpha", "Bert Beta"],
        "cats": ["math.GT"],
    },
    {  # a keyword in LaTeX spelling, in the abstract only: kept (3)
        "id": "2612.90005v1",
        "date": "2026-12-04",
        "title": "A periodicity statement",
        "abstract": "We study the $\\eta$-periodic toy sphere in a made-up range.",
        "authors": ["Dora Delta"],
        "cats": ["math.AG", "math.AT"],
    },
    {  # the title of an atlas reference (Gamma2019): the atlas has it, dropped
        "id": "2612.90006v2",
        "date": "2026-12-05",
        "title": "The toy spectral sequence revisited",
        "abstract": "A new version.",
        "authors": ["Carla Gamma"],
        "cats": ["math.AT"],
    },
    {  # a strong keyword, but seen on an earlier day (the tests write that day's file)
        "id": "2612.90007v1",
        "date": "2026-12-06",
        "title": "The EHP sequence for a toy",
        "abstract": "Invented.",
        "authors": ["Erik Epsilon"],
        "cats": ["math.AT"],
    },
]


def atom(total: int, papers: list[dict[str, Any]]) -> str:
    entries = []
    for p in papers:
        authors = "".join(
            f"<author><name>{escape(a)}</name></author>" for a in p["authors"]
        )
        cats = "".join(f'<category term="{c}"/>' for c in p["cats"])
        entries.append(
            f"<entry><id>http://arxiv.org/abs/{p['id']}</id>"
            f"<published>{p['date']}T12:00:00Z</published>"
            f"<title>{escape(p['title'])}</title>"
            f"<summary>{escape(p['abstract'])}</summary>{authors}"
            f'<arxiv:primary_category term="{p["cats"][0]}"/>{cats}</entry>'
        )
    return (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<feed xmlns="http://www.w3.org/2005/Atom" '
        'xmlns:opensearch="http://a9.com/-/spec/opensearch/1.1/" '
        'xmlns:arxiv="http://arxiv.org/schemas/atom">'
        f"<opensearch:totalResults>{total}</opensearch:totalResults>"
        + "".join(entries)
        + "</feed>\n"
    )


# ---- OpenAlex ----------------------------------------------------------------------------------

RESOLVED = [
    {
        "id": "https://openalex.org/W1001",
        "doi": "https://doi.org/10.48550/arxiv.2001.00001",
    },
    {
        "id": "https://openalex.org/W1002",
        "doi": "https://doi.org/10.1000/beta.2021",
    },
    {
        "id": "https://openalex.org/W1003",
        "doi": "https://doi.org/10.1000/gamma.2019",
    },
    {
        "id": "https://openalex.org/W1004",
        "doi": "https://doi.org/10.1000/hopf.1931",
    },
]


def work(
    wid: str, title: str, doi: str | None, cites: list[str], **kw: Any
) -> dict[str, Any]:
    return {
        "id": f"https://openalex.org/{wid}",
        "doi": f"https://doi.org/{doi}" if doi else None,
        "title": title,
        "publication_date": kw.get("date", "2026-12-02"),
        "authorships": [
            {"author": {"display_name": a}} for a in kw.get("authors", [])
        ],
        "referenced_works": [f"https://openalex.org/{c}" for c in cites],
        "primary_location": kw.get("primary_location"),
        "locations": [],
    }


CITING = [
    # the arXiv paper 2612.90001 again, by its arXiv DOI: two cited references (2 + 2)
    work(
        "W9001",
        "Toda brackets and the stable stems in a toy range",
        "10.48550/arxiv.2612.90001",
        ["W1002", "W1003"],
        authors=["Ada Alpha"],
    ),
    # cites only the ignored classic: no signal
    work(
        "W9002",
        "Monopoles and fluids",
        "10.1234/physics.1",
        ["W1004"],
        authors=["Paula Physics"],
    ),
    # no DOI, an arXiv landing page: keyed by its arXiv id; one reference (2) + an author (1)
    work(
        "W9003",
        "A survey without the words",
        None,
        ["W1001"],
        authors=["Carla Gamma"],
        primary_location={
            "landing_page_url": "https://arxiv.org/abs/2611.80001v1"
        },
    ),
]


# ---- GitHub ------------------------------------------------------------------------------------


def commit(
    sha: str, title: str, date: str = "2026-12-06T10:00:00Z"
) -> dict[str, Any]:
    return {
        "sha": sha,
        "commit": {
            "message": title + "\n\nBody.",
            "author": {"name": "A. Contributor"},
            "committer": {"date": date},
        },
    }


SHA = {k: (k * 40)[:40] for k in ("a", "b", "c", "d")}
COMMITS = [
    commit(
        SHA["a"],
        "feat(AlgebraicTopology): add homotopyGroup_sphere_zero (#40100)",
    ),
    commit(SHA["b"], "chore: bump the toolchain (#40101)"),
    commit(SHA["c"], "feat: hurewicz iso for toy spaces (#40102)"),
    commit(SHA["d"], "[Merged by Bors] - feat: the open pull request (#40001)"),
]
DETAILS = {
    SHA[
        "a"
    ]: "@@ -1,0 +1,3 @@\n+theorem homotopyGroup_sphere_zero : True := trivial\n"
    "+theorem ToyNeed.hurewiczIso : True := trivial\n",
    # the title names the need in words, the diff does not add it: no lean signal
    SHA["c"]: "@@ -1,0 +1,1 @@\n+def hurewiczIsoAux : Nat := 0\n",
    SHA["d"]: "",
}
PULL_40001 = {
    "number": 40001,
    "state": "closed",
    "merged": False,
    "title": "[Merged by Bors] - feat: the open pull request",
    "closed_at": "2026-12-06T11:00:00Z",
}
TAGS = [
    {"name": "main-2026-12-09"},
    {"name": "main-2026-12-06"},
    {"name": "main-2026-12-01"},
]
COMPARE = {
    "files": [
        {
            "filename": "TauCeti/Sphere.lean",
            "patch": "@@ -1,2 +1,3 @@\n+theorem Sphere.fooBar : True := trivial\n"
            "+theorem homotopyGroup_sphere_one : True := trivial\n",
        },
        {
            "filename": "TauCeti/Old.lean",
            "patch": "@@ -1,1 +0,0 @@\n-def usedThing : Nat := 0\n",
        },
        {
            "filename": "README.md",
            "patch": "+theorem notLean : True := trivial\n",
        },
    ]
}


def main() -> None:
    OUT.mkdir(exist_ok=True)
    for old in OUT.iterdir():
        old.unlink()
    index: dict[str, Any] = {}

    def put(url: str, name: str, body: str | bytes | Any) -> None:
        if not isinstance(body, (str, bytes)):
            body = json.dumps(body, indent=1, sort_keys=True) + "\n"
        data = body.encode() if isinstance(body, str) else body
        (OUT / name).write_bytes(data)
        index[url] = name

    cats = ["math.AT", "math.GT"]
    put(
        sources.arxiv_query_url(cats, DATE, 7, 0, 4),
        "arxiv-p1.xml",
        atom(7, PAPERS[:4]),
    )
    put(
        sources.arxiv_query_url(cats, DATE, 7, 4, 4),
        "arxiv-p2.xml",
        atom(7, PAPERS[4:]),
    )

    dois = sorted(
        [
            "10.48550/arxiv.2001.00001",
            "10.1000/beta.2021",
            "10.1000/gamma.2019",
            "10.1000/hopf.1931",
        ]
    )
    put(
        sources.openalex_url("doi:" + "|".join(dois), 1, 2, "id,doi"),
        "openalex-resolve.json",
        {"meta": {"count": 4}, "results": RESOLVED},
    )
    select = "id,doi,title,publication_date,authorships,referenced_works,primary_location,locations"
    cites = "cites:W1001|W1002|W1003|W1004,from_publication_date:2026-11-07"
    put(
        sources.openalex_url(cites, 1, 2, select),
        "openalex-cites-p1.json",
        {"meta": {"count": 3}, "results": CITING[:2]},
    )
    put(
        sources.openalex_url(cites, 2, 2, select),
        "openalex-cites-p2.json",
        {"meta": {"count": 3}, "results": CITING[2:]},
    )

    gh = sources.GITHUB
    put(
        f"{gh}/{sources.MATHLIB}/commits?since=2026-12-05T00:00:00Z"
        f"&until={DATE}T00:00:00Z&per_page=100&page=1",
        "mathlib-commits.json",
        COMMITS,
    )
    for sha, patch in DETAILS.items():
        put(
            f"{gh}/{sources.MATHLIB}/commits/{sha}",
            f"mathlib-commit-{sha[0]}.json",
            {
                "sha": sha,
                "files": [{"filename": "Mathlib/Toy.lean", "patch": patch}],
            },
        )
    put(
        f"{gh}/{sources.MATHLIB}/pulls/40001",
        "mathlib-pull-40001.json",
        PULL_40001,
    )
    put(f"{gh}/{sources.TAUCETI}/tags?per_page=100", "tauceti-tags.json", TAGS)
    put(
        f"{gh}/{sources.TAUCETI}/compare/main-2026-12-01...main-2026-12-06",
        "tauceti-compare.json",
        COMPARE,
    )
    (OUT / "index.json").write_text(
        json.dumps(index, indent=1, sort_keys=True) + "\n", encoding="utf-8"
    )


if __name__ == "__main__":
    main()
