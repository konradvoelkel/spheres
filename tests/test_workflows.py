"""Every GitHub workflow file is valid YAML with jobs.

A step name with ": " in it, unquoted, made `.github/workflows/ci.yml` invalid YAML from
2026-12-06 to 2026-12-08: GitHub started no job on any push, and nothing local noticed, since
check.sh runs the same commands without reading the workflow file."""

from pathlib import Path

import pytest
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
