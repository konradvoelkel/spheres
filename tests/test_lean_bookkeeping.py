"""scripts/lean_bookkeeping.py: the list of proved statements, and who writes the graph and the numbers
(lean/README.md, "Working in parallel")."""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import lean_bookkeeping as B
import lean_history
import pytest
import status_numbers
from atlas import domain
from atlas import lean as L
from atlas import lean_report as R
from conftest import real_plain

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
AUDIT = ROOT / "build" / "lean-audit.json"


def test_the_bookkeeping_is_current() -> None:
    """On the trunk: the list, the graph and the numbers in prose. With LANE=1: the list alone."""
    assert B.main(["--check"]) == 0, (
        "stale: uv run python scripts/lean_bookkeeping.py "
        "(a lane: add --lane, and check with LANE=1)"
    )


def test_a_lane_answers_for_the_list_alone(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """With a stale graph and stale numbers a lane's check passes, the trunk's does not."""
    monkeypatch.setattr(lean_history, "main", lambda argv: 1)
    monkeypatch.setattr(status_numbers, "main", lambda argv: 1)
    assert B.check(lane=True) == []
    assert B.main(["--check", "--lane"]) == 0
    assert len(B.check(lane=False)) == 2
    monkeypatch.setenv("LANE", "1")
    assert status_numbers.lane()
    monkeypatch.setenv("LANE", "")
    assert not status_numbers.lane()


def test_the_list_is_what_the_lean_files_prove() -> None:
    """One key per line, sorted, each a statement of the generator whose proof below ATLAS-PROOF is not `sorry`."""
    listed = R.read_proved(LEAN)
    assert listed == sorted(set(listed))
    assert set(listed) == R.proved_keys(LEAN)
    assert (LEAN / R.PROVED).read_text(encoding="utf-8") == R.render_proved(
        listed
    )
    plain = real_plain()
    blocks, _ = L.inventory(domain.build(plain), plain)
    assert set(listed) <= {b.key for b in blocks}
    assert B.proved_problems(LEAN) == []


def test_the_list_agrees_with_the_audit() -> None:
    """Where `#print axioms` ran on these Lean files (build/lean-audit.json, written by
    `sync_lean_stubs.py --status-from-lean`): proved there is listed here, and the other way round. An audit
    older than a Lean file says nothing about it; `./check.sh` runs the audit after the build, and the audit
    makes the same comparison."""
    if not AUDIT.exists():
        pytest.skip("no audit: build/lean-audit.json")
    newest = max(
        p.stat().st_mtime for p in LEAN.glob("AtlasOfSpheres/**/*.lean")
    )
    if AUDIT.stat().st_mtime < newest:
        pytest.skip("the audit is older than the Lean files")
    entries = json.loads(AUDIT.read_text(encoding="utf-8"))["entries"]
    proved = {k for k, v in entries.items() if v["classification"] == "proved"}
    assert proved == set(R.read_proved(LEAN))


def _lean_copy(tmp_path: Path) -> Path:
    shutil.copytree(
        LEAN,
        tmp_path / "lean",
        ignore=shutil.ignore_patterns(".lake", "AtlasAudit.lean", "Theory"),
    )
    return tmp_path / "lean"


def test_a_new_proof_wants_its_line(tmp_path: Path) -> None:
    lean = _lean_copy(tmp_path)
    f = lean / "AtlasOfSpheres" / "ClassicalStable" / "Tables.lean"
    text = f.read_text(encoding="utf-8")
    # two statements of the file that are not proved, whichever they are
    key, other = [
        k for k, v in L.proofs_in(text).items() if v.strip() == "sorry"
    ][:2]
    sorry = f"{L.PROOF}\n  sorry\n{L.END}{key}\n"
    assert sorry in text
    f.write_text(
        text.replace(sorry, sorry.replace("  sorry", "  exact foo")),
        encoding="utf-8",
    )
    assert B.proved_problems(lean) == [
        f"proved.txt: {key} has a proof in the Lean files and no line"
    ]
    assert B.write_proved(lean)
    assert key in R.read_proved(lean)
    assert B.proved_problems(lean) == []
    assert not B.write_proved(lean)
    # a line without a proof, and lines out of order
    listed = R.read_proved(lean)
    (lean / R.PROVED).write_text(
        "".join(f"{k}\n" for k in [*listed, other]), encoding="utf-8"
    )
    assert B.proved_problems(lean) == [
        f"proved.txt: {other} is listed, but its proof is `sorry` or the statement is gone"
    ]
    (lean / R.PROVED).write_text(
        "".join(f"{k}\n" for k in reversed(listed)), encoding="utf-8"
    )
    assert B.proved_problems(lean) == [
        "proved.txt: not sorted, or a line twice (after a merge by union)"
    ]
    (lean / R.PROVED).unlink()
    assert B.proved_problems(lean) == ["proved.txt: missing"]


def _git(cwd: Path, *args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [
            "git",
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@example.invalid",
            "-c",
            "commit.gpgsign=false",
            *args,
        ],
        cwd=cwd,
        capture_output=True,
        text=True,
        check=False,
    )


def test_two_branches_with_a_new_proof_each_merge(tmp_path: Path) -> None:
    """`.gitattributes` merges lean/proved.txt by union: two branches that add a line at the same place do not
    conflict, and the merged file has both lines."""
    repo = tmp_path / "repo"
    (repo / "lean").mkdir(parents=True)
    shutil.copy(ROOT / ".gitattributes", repo / ".gitattributes")
    listed = R.read_proved(LEAN)
    (repo / "lean" / R.PROVED).write_text(
        R.render_proved(listed), encoding="utf-8"
    )
    assert (
        _git(repo, "init", "--quiet", "--initial-branch=trunk").returncode == 0
    )
    _git(repo, "add", "-A")
    assert _git(repo, "commit", "--quiet", "-m", "base").returncode == 0
    for branch, key in (("c", "zz_lane_c"), ("l", "zz_lane_l")):
        _git(repo, "checkout", "--quiet", "-b", branch, "trunk")
        (repo / "lean" / R.PROVED).write_text(
            R.render_proved([*listed, key]), encoding="utf-8"
        )
        assert _git(repo, "commit", "--quiet", "-am", branch).returncode == 0
    _git(repo, "checkout", "--quiet", "trunk")
    for branch in ("c", "l"):
        merged = _git(repo, "merge", "--quiet", "--no-edit", branch)
        assert merged.returncode == 0, merged.stdout + merged.stderr
    assert set(R.read_proved(repo / "lean")) == {
        *listed,
        "zz_lane_c",
        "zz_lane_l",
    }


def test_the_audit_compares_with_the_list() -> None:
    import sync_lean_stubs as S

    result = {
        "a": {"classification": "proved"},
        "b": {"classification": "sorry"},
        "c": {"classification": "proved"},
        "d": {"classification": "foreign axioms"},
    }
    assert list(S._proved_list(["a", "c"], result)) == []
    assert list(S._proved_list(["a", "b", "d", "e"], result)) == [
        "b: listed in lean/proved.txt, but Lean says 'sorry'",
        "c: proved in Lean, but not listed in lean/proved.txt",
        "d: listed in lean/proved.txt, but Lean says 'foreign axioms'",
        "e: listed in lean/proved.txt, but no statement has this key",
    ]
