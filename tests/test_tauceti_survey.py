"""scripts/tauceti_survey.py: filtering and reporting on synthetic pull requests (no network)."""

from __future__ import annotations

import datetime as dt
import json
from pathlib import Path
from typing import Any

import tauceti_survey as S


def pr(
    number: int,
    title: str,
    labels: tuple[str, ...] = (),
    author: str = "someone",
    closed: str | None = None,
) -> dict[str, Any]:
    return {
        "number": number,
        "title": title,
        "author": {"login": author},
        "createdAt": "2026-12-20T10:00:00Z",
        "closedAt": closed,
        "labels": [{"name": n} for n in labels],
    }


def test_roadmaps_and_states_come_from_the_labels() -> None:
    p = pr(1, "x", ("roadmap/HomotopySpheres", "awaiting-author"))
    assert S.roadmaps_of(p) == ["HomotopySpheres"]
    assert S.other_labels(p) == ["awaiting-author"]


def test_merged_means_merged_by_bors() -> None:
    assert S.is_merged(pr(1, "[Merged by Bors] - feat: a thing"))
    assert not S.is_merged(pr(2, "feat: a thing"))
    assert (
        S.title_of(pr(1, "[Merged by Bors] - feat: a thing")) == "feat: a thing"
    )


def test_relevant_by_watched_roadmap_or_by_keyword() -> None:
    assert S.is_relevant(
        pr(1, "feat: anything", ("roadmap/GeneralizedCohomology",))
    )
    assert S.is_relevant(pr(2, "feat: the Freudenthal suspension theorem"))
    assert S.is_relevant(pr(3, "feat: Milnor–Witt K-theory of a field"))
    assert not S.is_relevant(pr(4, "feat: Bessel functions", ("roadmap/PDE",)))


def test_roadmap_pull_requests_go_by_their_title() -> None:
    assert S.is_relevant(
        pr(1, "Close supplier gaps of GeneralizedCohomology"),
        roadmap_titles=True,
    )
    assert S.is_relevant(
        pr(2, "Roadmap: Model Category Theory"), roadmap_titles=True
    )
    assert not S.is_relevant(
        pr(3, "Add a roadmap on random trees"), roadmap_titles=True
    )


def test_days_include_both_ends() -> None:
    got = S.days(dt.date(2026, 12, 30), dt.date(2027, 1, 1))
    assert [d.isoformat() for d in got] == [
        "2026-12-30",
        "2026-12-31",
        "2027-01-01",
    ]


def write(raw: Path, name: str, data: list[dict[str, Any]]) -> None:
    (raw / name).write_text(json.dumps(data))


def test_report_counts_filters_and_names_capped_days(tmp_path: Path) -> None:
    raw = tmp_path / "raw"
    raw.mkdir()
    write(
        raw,
        "code-open.json",
        [
            pr(
                10,
                "feat: Kan fibrations",
                ("roadmap/AlgebraicTopology", "awaiting-review"),
            ),
            pr(11, "feat: Bessel functions", ("roadmap/PDE",)),
        ],
    )
    capped = [pr(100 + k, "feat: unrelated") for k in range(S.CAP)]
    capped.append(
        pr(
            20,
            "[Merged by Bors] - feat: π₃(S³) ≅ ℤ via the Hopf fibration",
            ("roadmap/DGFloer",),
            author="t4v1",
            closed="2026-12-09T08:00:00Z",
        )
    )
    write(raw, "code-closed-2026-12-09.json", capped)
    write(
        raw,
        "code-closed-2026-12-10.json",
        [pr(21, "feat: closed without merge, about spheres")],
    )
    write(
        raw,
        "roadmaps-open.json",
        [
            pr(
                30,
                "feat: add the UnstableMotivicHomotopyTheory roadmap",
                author="kim-em",
            )
        ],
    )
    write(raw, "roadmaps-closed-2026-12-09.json", [])
    write(raw, "roadmaps-closed-2026-12-10.json", [])
    text = S.report(raw, dt.date(2026, 12, 9), dt.date(2026, 12, 10))
    assert "TauCeti: 2 open, 1 near the atlas" in text
    assert "TauCeti#10" in text and "TauCeti#11" not in text
    # merged by Bors and near the atlas; the closed but unmerged one is not counted
    assert "TauCeti#20 2026-12-09 t4v1 (DGFloer): feat: π₃(S³) ≅ ℤ" in text
    assert "TauCeti#21" not in text
    assert "**Incomplete:**" in text and "TauCeti 2026-12-09" in text
    assert "TauCetiRoadmap#30" in text
    assert "[awaiting-review]" in text


def test_offline_run_writes_the_report(tmp_path: Path) -> None:
    raw = tmp_path / "raw"
    raw.mkdir()
    for name in ("code-open.json", "roadmaps-open.json"):
        write(raw, name, [])
    assert (
        S.main(["--since", "2026-12-01", "--out", str(tmp_path), "--offline"])
        == 0
    )
    assert (tmp_path / "report.md").read_text().startswith("# Tau Ceti survey")
