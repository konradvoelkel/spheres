#!/usr/bin/env python3
"""Apply a contribution file (SPEC §14.2) to data/atlas.yaml.

    uv run python scripts/apply_contribution.py CONTRIBUTION.yaml [--atlas data/atlas.yaml] [--write]

Without --write it only reports what would change and what the validator says. Exit 0 if the result
validates without errors, 1 otherwise, 2 for a contribution that cannot apply.
"""

from __future__ import annotations

import argparse
import difflib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas.contrib import ContributionError, apply  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("contribution", type=Path)
    ap.add_argument("--atlas", type=Path, default=ROOT / "data" / "atlas.yaml")
    ap.add_argument(
        "--schema", type=Path, default=ROOT / "schema" / "atlas.schema.json"
    )
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args(argv)
    old = args.atlas.read_text(encoding="utf-8")
    try:
        res = apply(
            old, args.contribution.read_text(encoding="utf-8"), args.schema
        )
    except ContributionError as ex:
        print(f"apply_contribution: {ex}", file=sys.stderr)
        return 2
    for a, c, i in res.applied:
        print(f"{a} {c}[{i}]")
    for f in res.findings:
        print(
            f"{args.atlas}:{f['line']}: {f['code']} {f['path']}: {f['message']}"
        )
    if not args.write:
        sys.stdout.writelines(
            list(
                difflib.unified_diff(
                    old.splitlines(True),
                    res.text.splitlines(True),
                    str(args.atlas),
                    "after",
                    n=1,
                )
            )[:200]
        )
    elif res.ok:
        args.atlas.write_text(res.text, encoding="utf-8")
        print(f"apply_contribution: wrote {args.atlas}")
    return 0 if res.ok else 1


if __name__ == "__main__":
    sys.exit(main())
