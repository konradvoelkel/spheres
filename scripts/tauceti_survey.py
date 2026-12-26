"""Who works on what in Tau Ceti: a survey of its pull requests by our subjects.

Reads, with the GitHub CLI (`gh`, read-only), the pull requests of TauCeti and of TauCetiRoadmap, keeps those
that touch the subjects of the atlas (by roadmap label, or by a keyword in the title) and writes a report in
Markdown. Run it before every step towards TauCeti (`research/lean-plan.md` §6): TauCeti merges about 600 pull
requests a day, so a search for duplicates is stale within days. It does not see what TauCeti merges from its
own Forgejo server; for that read `git log` between two tags.

What is read:

- the open pull requests of TauCeti;
- the TauCeti pull requests merged since `--since`. Bors merges them, so GitHub lists them as closed, titled
  "[Merged by Bors] - ..."; GitHub's search returns at most 1000 hits per query, so they are fetched one day
  at a time, and a day that reaches the cap is named in the report (some of its merges are missing);
- the open roadmap pull requests, and those merged since `--since` (merged on GitHub; the same cap, per day).

Only titles and labels are read, never the diffs. The raw lists are kept beside the report (`raw/`), so that
`--offline` filters them again without asking GitHub.

    uv run python scripts/tauceti_survey.py --since 2026-12-14
    uv run python scripts/tauceti_survey.py --since 2026-12-14 --out build/tauceti-survey --offline
"""

from __future__ import annotations

import argparse
import collections
import datetime as dt
import json
import re
import subprocess
import sys
from collections.abc import Iterable
from pathlib import Path
from typing import Any

PR = dict[str, Any]

CODE = "TauCetiProject/TauCeti"
ROADMAPS = "TauCetiProject/TauCetiRoadmap"
CAP = 1000  # GitHub's search returns at most this many hits per query
MERGED_PREFIX = "[Merged by Bors] - "
FIELDS = "number,title,author,createdAt,closedAt,labels"

# Tau Ceti roadmaps whose pull requests count as ours to watch, whatever their title says.
WATCHED_ROADMAPS = frozenset(
    {
        "AlgebraicTopology",
        "AlgebraicTopologyPartII",
        "CharacteristicClasses",
        "ClassifyingSpaces",
        "EnhancedDerivedSheaves",
        "EtaleHomotopyTypes",
        "GeneralizedCohomology",
        "HomotopySpheres",
        "K2SymbolsBrauer",
        "K2SymbolsBrauerPartII",
        "ModelCategoryTheory",
        "MotivicEtaleKTheory",
        "MotivicHomotopyAndCobordismDictionary",
        "MotivicSteenrodOperations",
        "NormResidueIsomorphism",
        "QuadraticFormInvariants",
        "QuadraticFormInvariantsPartII",
        "RationalHomotopyModels",
        "SchemeKTheoryOperations",
        "SchemeKTheoryOperationsPartII",
        "SheafTheoreticSmithTheory",
        "SpectralSequencesAndConvergence",
        "StableHomotopyKTheory",
        "TopologicalKTheory",
        "UnstableMotivicHomotopyTheory",
    }
)

# Words in a title that mark a pull request as near the atlas, whatever its roadmap.
KEYWORDS = re.compile(
    r"homotop|sphere|suspension|freudenthal|kan complex|kan fibration|simplicial set|"
    r"spectral sequence|fibration|hopf (fib|map|inv)|milnor|witt|quadratic form|"
    r"pfister|equivariant|burnside|mackey|motivic|nisnevich|model categ|"
    r"model struct|bousfield|cubical|stiefel|whitehead|hurewicz|steenrod|\bbott\b|"
    r"quasicateg|spectra\b|Ω-spectr|orthogonal group|unitary group|"
    r"∞-categ|infinity.categ|orbit categ|presheaves|norm residue",
    re.IGNORECASE,
)


def today() -> dt.date:
    return dt.datetime.now(dt.UTC).date()


def roadmaps_of(pr: PR) -> list[str]:
    """The roadmaps a pull request names by its labels `roadmap/NAME`."""
    return [
        lab["name"].removeprefix("roadmap/")
        for lab in pr.get("labels", [])
        if lab["name"].startswith("roadmap/")
    ]


def other_labels(pr: PR) -> list[str]:
    """The labels that are not roadmaps (the state of the pull request)."""
    return [
        lab["name"]
        for lab in pr.get("labels", [])
        if not lab["name"].startswith("roadmap/")
    ]


def is_merged(pr: PR) -> bool:
    """A closed TauCeti pull request was merged by Bors."""
    return bool(pr["title"].startswith(MERGED_PREFIX))


def title_of(pr: PR) -> str:
    return str(pr["title"]).removeprefix(MERGED_PREFIX)


def is_relevant(pr: PR, roadmap_titles: bool = False) -> bool:
    """A pull request near the atlas: on a watched roadmap, or with a keyword in its title.

    For roadmap pull requests (`roadmap_titles`) there are no roadmap labels to go by: the title alone decides,
    and a watched roadmap's name in it counts as a keyword.
    """
    title = title_of(pr)
    if KEYWORDS.search(title):
        return True
    if roadmap_titles:
        return any(name in title for name in WATCHED_ROADMAPS)
    return any(r in WATCHED_ROADMAPS for r in roadmaps_of(pr))


def days(since: dt.date, until: dt.date) -> list[dt.date]:
    """Every day from `since` to `until`, both included."""
    n = (until - since).days
    return [since + dt.timedelta(days=k) for k in range(n + 1)]


def gh_list(repo: str, state: str, search: str | None) -> list[PR]:
    """`gh pr list`, read-only; at most `CAP` hits when `search` is given."""
    cmd = [
        "gh",
        "pr",
        "list",
        "--repo",
        repo,
        "--state",
        state,
        "--json",
        FIELDS,
        "--limit",
        str(CAP if search else 20000),
    ]
    if search:
        cmd += ["--search", search]
    out = subprocess.run(cmd, capture_output=True, text=True, check=True)
    result: list[PR] = json.loads(out.stdout)
    return result


def fetch(raw: Path, since: dt.date, until: dt.date) -> None:
    """Fetch the four lists into `raw/` (one file per list, closed ones per day)."""
    raw.mkdir(parents=True, exist_ok=True)
    for name, repo in (("code", CODE), ("roadmaps", ROADMAPS)):
        open_prs = gh_list(repo, "open", None)
        (raw / f"{name}-open.json").write_text(json.dumps(open_prs))
        for day in days(since, until):
            # TauCeti merges by Bors (closed, titled); the roadmaps merge on GitHub
            if name == "code":
                prs = gh_list(repo, "closed", f"closed:{day.isoformat()}")
            else:
                prs = gh_list(repo, "merged", f"merged:{day.isoformat()}")
            (raw / f"{name}-closed-{day.isoformat()}.json").write_text(
                json.dumps(prs)
            )
            print(f"{name} {day}: {len(prs)} closed", file=sys.stderr)


def load(raw: Path, name: str) -> tuple[list[PR], list[PR], list[str]]:
    """The open and the merged pull requests of one repository, and the days that reached the cap."""
    open_prs: list[PR] = json.loads((raw / f"{name}-open.json").read_text())
    merged: dict[int, PR] = {}
    capped: list[str] = []
    for f in sorted(raw.glob(f"{name}-closed-*.json")):
        prs: list[PR] = json.loads(f.read_text())
        if len(prs) >= CAP:
            capped.append(f.stem.removeprefix(f"{name}-closed-"))
        for pr in prs:
            if name == "roadmaps" or is_merged(pr):
                merged[pr["number"]] = pr
    return open_prs, list(merged.values()), capped


def line(pr: PR, repo: str, merged: bool) -> str:
    when = (pr.get("closedAt") if merged else pr.get("createdAt")) or ""
    rms = ", ".join(roadmaps_of(pr)) or "–"
    state = "" if merged else (", ".join(other_labels(pr)) or "–")
    tail = "" if merged else f" [{state}]"
    return (
        f"- {repo}#{pr['number']} {when[:10]} {pr['author']['login']} "
        f"({rms}): {title_of(pr)}{tail}"
    )


def section(
    heading: str, prs: Iterable[PR], repo: str, merged: bool
) -> list[str]:
    prs = sorted(prs, key=lambda p: (roadmaps_of(p), p["number"]))
    out = [f"## {heading} ({len(prs)})", ""]
    by_roadmap: dict[str, list[PR]] = collections.defaultdict(list)
    for pr in prs:
        by_roadmap[", ".join(roadmaps_of(pr)) or "no roadmap label"].append(pr)
    if list(by_roadmap) == ["no roadmap label"]:  # roadmap pull requests
        out += [line(p, repo, merged) for p in prs] + [""]
        return out
    for rm in sorted(by_roadmap):
        out.append(f"### {rm} ({len(by_roadmap[rm])})")
        out.append("")
        out += [line(p, repo, merged) for p in by_roadmap[rm]]
        out.append("")
    return out


def authors(prs: Iterable[PR], top: int = 15) -> str:
    c = collections.Counter(p["author"]["login"] for p in prs)
    return ", ".join(f"{a} {n}" for a, n in c.most_common(top))


def report(raw: Path, since: dt.date, until: dt.date) -> str:
    code_open, code_merged, code_capped = load(raw, "code")
    rm_open, rm_merged, rm_capped = load(raw, "roadmaps")
    code_open_r = [p for p in code_open if is_relevant(p)]
    code_merged_r = [p for p in code_merged if is_relevant(p)]
    rm_open_r = [p for p in rm_open if is_relevant(p, roadmap_titles=True)]
    rm_merged_r = [p for p in rm_merged if is_relevant(p, roadmap_titles=True)]
    out = [
        f"# Tau Ceti survey, {since} to {until}",
        "",
        f"Made by `scripts/tauceti_survey.py` on {today()}. Titles and labels only.",
        "",
        (
            f"- TauCeti: {len(code_open)} open, {len(code_open_r)} near the "
            f"atlas; {len(code_merged)} merged since {since}, "
            f"{len(code_merged_r)} near the atlas."
        ),
        (
            f"- TauCetiRoadmap: {len(rm_open)} open, {len(rm_open_r)} near the "
            f"atlas; {len(rm_merged)} merged since {since}, "
            f"{len(rm_merged_r)} near the atlas."
        ),
    ]
    if code_capped or rm_capped:
        out.append(
            "- **Incomplete:** these days reached GitHub's cap of 1000 hits, so some of "
            f"their pull requests are missing: TauCeti {', '.join(code_capped) or '–'}; "
            f"TauCetiRoadmap {', '.join(rm_capped) or '–'}."
        )
    out += [
        f"- Authors near the atlas, open: {authors(code_open_r)}.",
        f"- Authors near the atlas, merged: {authors(code_merged_r)}.",
        "",
    ]
    out += section(
        "Roadmap pull requests, open", rm_open_r, "TauCetiRoadmap", False
    )
    out += section(
        "Roadmap pull requests, merged since " + str(since),
        rm_merged_r,
        "TauCetiRoadmap",
        True,
    )
    out += section("TauCeti pull requests, open", code_open_r, "TauCeti", False)
    out += section(
        "TauCeti pull requests, merged since " + str(since),
        code_merged_r,
        "TauCeti",
        True,
    )
    return "\n".join(out).rstrip() + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument(
        "--since", required=True, type=dt.date.fromisoformat, help="YYYY-MM-DD"
    )
    ap.add_argument(
        "--until",
        type=dt.date.fromisoformat,
        default=today(),
        help="YYYY-MM-DD (default: today)",
    )
    ap.add_argument("--out", type=Path, default=Path("build/tauceti-survey"))
    ap.add_argument(
        "--offline",
        action="store_true",
        help="filter the lists already in OUT/raw again, without asking GitHub",
    )
    args = ap.parse_args(argv)
    raw = args.out / "raw"
    if not args.offline:
        fetch(raw, args.since, args.until)
    text = report(raw, args.since, args.until)
    (args.out / "report.md").write_text(text)
    print(f"wrote {args.out / 'report.md'}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
