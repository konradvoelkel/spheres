"""Proved in Lean over time: how many of the atlas's statements have a proof, after each commit that changed a Lean
file. Read from git, without a Lean build; writes lean-history.json: the first commit, each one that changed the number
of proofs, and the last.

A statement counts as proved when its proof in the file is not `sorry`. For the commit of 2026-12-17 this is the number
of the axiom audit (61).

uv run python research/progress-charts/history.py
"""

from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "scripts"))

from atlas import lean, lean_report  # noqa: E402


def git(*args: str) -> str:
    done = subprocess.run(
        ["git", *args], cwd=REPO, capture_output=True, text=True, check=True
    )
    return done.stdout


def numbers(commit: str) -> tuple[int, int]:
    """(stated, proved) in the Lean files of a commit."""
    names = git("ls-tree", "-r", "--name-only", commit, "lean/").splitlines()
    proofs = [
        proof
        for name in names
        if name.endswith(".lean")
        for proof in lean.proofs_in(git("show", f"{commit}:{name}")).values()
    ]
    done = sum(lean_report.proof_state(p) == "edited" for p in proofs)
    return len(proofs), done


def main() -> None:
    log = git(
        "log", "--reverse", "--first-parent", "--format=%h %cI", "--", "lean/"
    )
    rows: list[dict[str, str | int]] = []
    lines = log.splitlines()
    for line in lines:
        commit, when = line.split()
        stated, proved = numbers(commit)
        if not rows or proved != rows[-1]["proved"] or line == lines[-1]:
            row = {"commit": commit, "time": when}
            rows.append({**row, "stated": stated, "proved": proved})
            print(commit, when, stated, proved)
    text = ",\n".join(json.dumps(r) for r in rows)
    (HERE / "lean-history.json").write_text(f"[\n{text}\n]\n")


if __name__ == "__main__":
    main()
