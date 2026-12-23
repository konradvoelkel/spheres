"""The CI guard for pull requests (research/archive/going-public.md §1, point 2): no item's `verification.level` rises.

A pull request may add data and correct it, but `citation_checked` is set only in a commit of the atlas's own, after
the cited statement was read at its locator and logged in docs/VERIFICATION.md (CLAUDE.md, "The one rule"). So this
compares data/atlas.yaml of the pull request with the base branch and fails when an item that was `unverified`, or
did not exist, is now at a higher level. A level that falls is fine (a doubt can lower it).

    uv run python scripts/check_levels.py --base origin/main [--file data/atlas.yaml]
"""

from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas.loader import parse_plain

ORDER = {"unverified": 0, "citation_checked": 1}


def levels(doc: Any) -> dict[tuple[str, str], str]:
    """(section, id) -> level for every item with an id and a verification block, at any depth."""
    out: dict[tuple[str, str], str] = {}

    def walk(x: Any, section: str) -> None:
        if isinstance(x, dict):
            v = x.get("verification")
            if "id" in x and isinstance(v, dict) and "level" in v:
                out[(section, str(x["id"]))] = str(v["level"])
            for y in x.values():
                walk(y, section)
        elif isinstance(x, list):
            for y in x:
                walk(y, section)

    if isinstance(doc, dict):
        for section, x in doc.items():
            walk(x, str(section))
    return out


def risen(base: Any, head: Any) -> list[str]:
    """The items whose level is higher in head than in base (a new item counts from `unverified`)."""
    b, h = levels(base), levels(head)
    bad = []
    for key, lv in sorted(h.items()):
        was = b.get(key, "unverified")
        if ORDER.get(lv, 0) > ORDER.get(was, 0):
            bad.append(f"{key[0]}: {key[1]}: {was} -> {lv}")
    return bad


def load(text: str) -> Any:
    return parse_plain(text)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument(
        "--base", required=True, help="the base ref, e.g. origin/main"
    )
    ap.add_argument("--file", default="data/atlas.yaml")
    a = ap.parse_args(argv)
    p = subprocess.run(
        ["git", "show", f"{a.base}:{a.file}"], capture_output=True, text=True
    )
    if p.returncode:
        print(
            f"check_levels: cannot read {a.file} at {a.base}: {p.stderr.strip()}",
            file=sys.stderr,
        )
        return 2
    bad = risen(load(p.stdout), load(Path(a.file).read_text(encoding="utf-8")))
    if bad:
        print(
            "check_levels: verification levels rise in this pull request; `citation_checked` is set only by the"
        )
        print(
            "atlas's own commits, after reading the cited statement (CONTRIBUTING.md). Leave these `unverified`:"
        )
        for line in bad:
            print("  " + line)
        return 1
    print(f"check_levels: no verification level rises against {a.base}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
