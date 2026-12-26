#!/usr/bin/env python3
"""The bookkeeping of the Lean proofs: what a branch beside others (a lane) writes, and what is written on the trunk after a merge.

    uv run python scripts/lean_bookkeeping.py --lane          # a lane, after a new proof: lean/proved.txt
    uv run python scripts/lean_bookkeeping.py                 # on the trunk, after a merge: everything below
    uv run python scripts/lean_bookkeeping.py --what "LABEL"  # the same, with the label of the new point of the graph
    uv run python scripts/lean_bookkeeping.py --check         # exit 1 if any of it is stale

Three things follow from the proofs in the Lean files (`lean/README.md`, "Working in parallel"):

1. `lean/proved.txt`, the keys of the proved statements, one per line, sorted. A lane that proves a statement
   adds its line (`--lane` does it); git merges the file by union (`.gitattributes`), so two lanes never conflict
   in it. After a merge the lines may be out of order: this script sorts them.
2. `web/content/lean-history.json`, the graph on /news/ and /progress/ (`scripts/lean_history.py`).
3. The counts of statements and proofs in prose (`scripts/status_numbers.py`).

2 and 3 are written on the trunk only. With `LANE=1` in the environment (a lane's `./check.sh`) or
`--lane`, `--check` looks at 1 alone, so a lane's check passes after a new proof without touching them; without,
it fails until this script has run, which is how the trunk notices that it was forgotten. `CHANGELOG.md` is
written by hand.
"""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

import lean_history
import status_numbers
from atlas import lean_report

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"


def proved_problems(lean_dir: Path) -> list[str]:
    """What is wrong with `proved.txt` of the Lean files at `lean_dir`; [] if it is the sorted list of the
    statements with a proof."""
    path = lean_dir / lean_report.PROVED
    if not path.exists():
        return [f"{path.name}: missing"]
    listed = lean_report.read_proved(lean_dir)
    proved = lean_report.proved_keys(lean_dir)
    out = [
        f"{path.name}: {key} has a proof in the Lean files and no line"
        for key in sorted(proved - set(listed))
    ]
    out += [
        f"{path.name}: {key} is listed, but its proof is `sorry` or the statement is gone"
        for key in sorted(set(listed) - proved)
    ]
    if not out and lean_report.render_proved(listed) != path.read_text(
        encoding="utf-8"
    ):
        out.append(
            f"{path.name}: not sorted, or a line twice (after a merge by union)"
        )
    return out


def write_proved(lean_dir: Path) -> bool:
    """Write `proved.txt` from the Lean files; whether it changed."""
    path = lean_dir / lean_report.PROVED
    new = lean_report.render_proved(lean_report.proved_keys(lean_dir))
    if path.exists() and path.read_text(encoding="utf-8") == new:
        return False
    path.write_text(new, encoding="utf-8")
    return True


def check(lane: bool) -> list[str]:
    """What is stale. A lane answers for `proved.txt` alone."""
    out = proved_problems(LEAN)
    if lane:
        return out
    if lean_history.main(["--check"]) != 0:
        out.append(f"{lean_history.HISTORY.name}: stale")
    if status_numbers.main(["--check"]) != 0:
        out.append("the numbers in prose: stale")
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true")
    ap.add_argument(
        "--lane",
        action="store_true",
        default=status_numbers.lane(),
        help="only lean/proved.txt: what a lane writes (also LANE=1)",
    )
    ap.add_argument(
        "--what",
        help="the label of the new point of the graph (web/content/lean-history.json)",
    )
    args = ap.parse_args(argv)
    if args.check:
        problems = check(args.lane)
        for p in problems:
            print(f"lean_bookkeeping: {p}", file=sys.stderr)
        if problems:
            print(
                "lean_bookkeeping: run uv run python scripts/lean_bookkeeping.py"
                + (
                    " --lane"
                    if args.lane
                    else " (on the trunk, after a merge; a lane checks with LANE=1)"
                ),
                file=sys.stderr,
            )
        return 1 if problems else 0
    if write_proved(LEAN):
        print(
            f"{lean_report.PROVED}: {len(lean_report.read_proved(LEAN))} proved statements"
        )
    if args.lane:
        return 0
    history = ["--what", args.what] if args.what else []
    return lean_history.main(history) or status_numbers.main([])


if __name__ == "__main__":
    raise SystemExit(main())
