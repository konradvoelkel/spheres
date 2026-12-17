"""Progress over time: counts the atlas as it was at the end of each day, with today's rules, and writes history.json.

Each day's data, code and Lean files come from git (`git archive`); count.py runs on them, about a minute per day.
Days already in history.json are kept, so a later run only adds the new ones.

uv run python research/progress-charts/history.py 2026-12-04 2026-12-17
"""

from __future__ import annotations

import datetime as dt
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
OUT = HERE / "history.json"


def git(*args: str) -> str:
    done = subprocess.run(
        ["git", *args], cwd=REPO, capture_output=True, text=True, check=True
    )
    return done.stdout.strip()


def count(commit: str) -> dict[str, Any]:
    with tempfile.TemporaryDirectory() as tmp:
        tree, out = Path(tmp) / "repo", Path(tmp) / "counts.json"
        tree.mkdir()
        tar = Path(tmp) / "repo.tar"
        git("archive", "-o", str(tar), commit, "data", "scripts", "lean")
        subprocess.run(["tar", "xf", str(tar), "-C", str(tree)], check=True)
        subprocess.run(
            [
                sys.executable,
                str(HERE / "count.py"),
                "--repo",
                str(tree),
                "--out",
                str(out),
                "--no-cells",
            ],
            check=True,
            stdout=subprocess.DEVNULL,
        )
        got = json.loads(out.read_text())
    return {
        "lean": got["lean_statements"],
        "atlases": {
            a: {g: rec[g] for g in ("far", "near")}
            for a, rec in got["atlases"].items()
        },
    }


def main() -> None:
    day, last = (dt.date.fromisoformat(x) for x in sys.argv[1:3])
    rows = json.loads(OUT.read_text()) if OUT.exists() else []
    known = {r["date"]: r for r in rows}
    while day <= last:
        commit = git("rev-list", "-1", f"--before={day} 23:59:59", "HEAD")
        if commit and str(day) not in known:
            short = git("rev-parse", "--short", commit)
            known[str(day)] = {
                "date": str(day),
                "commit": short,
                **count(commit),
            }
            print(day, short)
        day += dt.timedelta(days=1)
    lines = [json.dumps(known[d], separators=(",", ":")) for d in sorted(known)]
    OUT.write_text("[\n" + ",\n".join(lines) + "\n]\n")


if __name__ == "__main__":
    main()
