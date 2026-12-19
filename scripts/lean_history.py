#!/usr/bin/env python3
"""web/content/lean-history.json: how many statements of the atlas were proved in Lean at the end of each day on which
the number changed. /news/ and /progress/ draw it (SPEC §13.35). A file, because the site is also built where the git
history is not there.

    uv run python scripts/lean_history.py                  # bring the last line up to the Lean files
    uv run python scripts/lean_history.py --what "LABEL"   # the same, and give that line its label
    uv run python scripts/lean_history.py --check          # exit 1 if it is stale

A statement counts as proved when its proof in the file is not `sorry`. `what`, the label in the picture, is written by
hand where a step deserves one: a few words, at most `MAX_WHAT` characters (Konrad, 2026-12-19: the graph on /news/ had
whole sentences in it).

The file is written by the integrator only (`scripts/lean_bookkeeping.py` calls this script; `lean/README.md`,
"Working in parallel"): a branch that proves a statement leaves it alone. With `LANE=1` in the environment, or `--lane`,
`--check` does not compare the last line with the Lean files, so that such a branch passes its check.
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from datetime import date
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas import lean_report

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
HISTORY = ROOT / "web" / "content" / "lean-history.json"


def proved(lean_dir: Path) -> int:
    """The statements with a proof in the atlas's Lean files."""
    return len(lean_report.proved_keys(lean_dir))


MAX_WHAT = (
    24  # characters of a label: the graph has room for a few words, not a list
)


def updated(
    rows: list[dict[str, Any]], now: int, today: str, what: str | None = None
) -> list[dict[str, Any]]:
    """The history with the number `now`: a new line, or today's line changed; as it is if the number is the last one.
    `what` is the label of the line that is added; a line of today that is changed keeps its label and gets `what`
    after it (two merges on one day are one point of the graph) if both fit in `MAX_WHAT` characters, else keeps its
    own. A line that stays keeps its own."""
    if what and len(what) > MAX_WHAT:
        raise ValueError(f"label {what!r} is longer than {MAX_WHAT} characters")
    if rows and rows[-1]["proved"] == now:
        return rows
    if rows and rows[-1]["date"] == today:
        both = ", ".join(x for x in (rows[-1].get("what"), what) if x)
        if len(both) > MAX_WHAT:
            both = rows[-1].get("what") or what or ""
        label = {"what": both} if both else {}
        return [*rows[:-1], {**rows[-1], "proved": now, **label}]
    return [
        *rows,
        {"date": today, "proved": now, **({"what": what} if what else {})},
    ]


def render(rows: list[dict[str, Any]]) -> str:
    lines = (
        "  { " + json.dumps(r, ensure_ascii=False)[1:-1] + " }" for r in rows
    )
    return "[\n" + ",\n".join(lines) + "\n]\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--check", action="store_true")
    ap.add_argument(
        "--lane",
        action="store_true",
        default=os.environ.get("LANE", "") == "1",
        help="with --check: do not compare the last line with the Lean files (also LANE=1)",
    )
    ap.add_argument("--what", help="the label of the line that is added")
    args = ap.parse_args(argv)
    rows = json.loads(HISTORY.read_text(encoding="utf-8"))
    if args.check and args.lane:
        return 0
    new = updated(
        rows,
        proved(LEAN),
        date.today().isoformat(),  # noqa: DTZ011
        args.what,
    )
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
