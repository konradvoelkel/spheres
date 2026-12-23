"""Every GitHub workflow file is valid YAML with jobs.

A step name with ": " in it, unquoted, made `.github/workflows/ci.yml` invalid YAML from
2026-12-06 to 2026-12-08: GitHub started no job on any push, and nothing local noticed, since
check.sh runs the same commands without reading the workflow file."""

import re
from pathlib import Path

import pytest
from conftest import SECONDS, shard_of
from ruamel.yaml import YAML

ROOT = Path(__file__).resolve().parent.parent
WORKFLOWS = sorted((ROOT / ".github" / "workflows").glob("*.y*ml"))


def test_there_are_workflows() -> None:
    assert WORKFLOWS


@pytest.mark.parametrize("path", WORKFLOWS, ids=lambda p: p.name)
def test_workflow_is_valid_yaml_with_jobs(path: Path) -> None:
    doc = YAML(typ="safe").load(path.read_text(encoding="utf-8"))
    assert isinstance(doc, dict), path.name
    jobs = doc.get("jobs")
    assert isinstance(jobs, dict) and jobs, f"{path.name}: no jobs"
    for name, job in jobs.items():
        steps = job.get("steps", [])
        assert isinstance(steps, list), f"{path.name}: {name}: steps"
        for step in steps:
            assert isinstance(step, dict), f"{path.name}: {name}: {step!r}"
            assert "run" in step or "uses" in step, (
                f"{path.name}: {name}: {step}"
            )


def test_every_action_is_pinned_by_its_commit() -> None:
    files = [*WORKFLOWS, *sorted((ROOT / ".github/actions").rglob("*.yml"))]
    uses = [
        (f.name, m.group(1))
        for f in files
        for m in re.finditer(r"^\s*(?:- )?uses: (\S+)", f.read_text(), re.M)
    ]
    assert uses
    loose = [
        (f, u)
        for f, u in uses
        if not u.startswith("./") and not re.search(r"@[0-9a-f]{40}$", u)
    ]
    assert loose == []


def test_the_parts_of_the_suite_hold_every_file_once() -> None:
    files = {p.stem: 20 for p in (ROOT / "tests").glob("test_*.py")}
    assert set(SECONDS) <= set(files), "a file with a weight is gone"
    where = shard_of(files, 2)
    assert set(where) == set(files) and set(where.values()) == {0, 1}
