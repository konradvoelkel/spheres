#!/usr/bin/env python3
"""web/content/lean-history.json: how many statements of the atlas were proved in Lean at the end of each day on which
the number changed. /news/ and /progress/ draw it (SPEC §13.35). A file, because the site is also built where the git
history is not there.

    uv run python scripts/lean_history.py           # bring the last line up to the Lean files
    uv run python scripts/lean_history.py --check   # exit 1 if it is stale

A statement counts as proved when its proof in the file is not `sorry`. `what`, the label in the picture, is written by
hand where a step deserves one.
"""

from __future__ import annotations

import argparse
import json
import sys
from datetime import date
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas import lean, lean_report

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
HISTORY = ROOT / "web" / "content" / "lean-history.json"


def proved(lean_dir: Path) -> int:
    """The statements with a proof in the atlas's Lean files."""
    return sum(
        lean_report.proof_state(proof) == "edited"
        for path in sorted(lean_dir.glob("AtlasOfSpheres/**/*.lean"))
        for proof in lean.proofs_in(path.read_text(encoding="utf-8")).values()
    )


def updated(
    rows: list[dict[str, Any]], now: int, today: str
) -> list[dict[str, Any]]:
    """The history with the number `now`: a new line, or today's line changed; as it is if the number is the last one."""
    if rows and rows[-1]["proved"] == now:
        return rows
    if rows and rows[-1]["date"] == today:
        return [*rows[:-1], {**rows[-1], "proved": now}]
    return [*rows, {"date": today, "proved": now}]


def render(rows: list[dict[str, Any]]) -> str:
    lines = (
        "  { " + json.dumps(r, ensure_ascii=False)[1:-1] + " }" for r in rows
    )
    return "[\n" + ",\n".join(lines) + "\n]\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)
    rows = json.loads(HISTORY.read_text(encoding="utf-8"))
    new = updated(rows, proved(LEAN), date.today().isoformat())  # noqa: DTZ011
    if new == rows:
        return 0
    if args.check:
        print(
            f"{HISTORY.name}: {new[-1]['proved']} statements are proved, the last line says {rows[-1]['proved']}; "
            "run uv run python scripts/lean_history.py",
            file=sys.stderr,
        )
        return 1
    HISTORY.write_text(render(new), encoding="utf-8")
    print(f"{HISTORY.name}: {new[-1]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
