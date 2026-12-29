#!/usr/bin/env python3
"""The proofs behind our own values stand in `proofs/`, not in `research/`: moves the notes and rewrites their paths.

Used once for v1.0.0 (research/spec-reorganization.md). A branch that started before runs it after it has merged: it
changes only what still has an old path, so a second run changes nothing. Goes with `scripts/spec_move.py`."""

import posixpath
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
NOTES = [
    "motivic-groups-proofs",
    "motivic-groups-odd-primes",
    "motivic-groups-metastable",
    "motivic-groups-lower-weights",
    "motivic-groups-small-rank",
    "motivic-groups-spin",
    "motivic-groups-spin-second",
    "motivic-groups-exceptional-lower",
    "motivic-groups-grassmannian",
    "motivic-groups-e6-f4-next",
    "motivic-groups-next-weight",
    "motivic-groups-sp-all-weights",
    "stem-bounds",
    "stems-push",
    "stems-second-reading-116-128",
    "odd-primes",
    "unstable-groups-plan",
    "stunted-projective-groups",
    "nonzero-groups-odd-spheres",
    "c2-stem-15-8",
    "c2-lower-bounds-ko",
    "c2-unstable-splitting",
    "c-motivic-stems-23-to-30",
    "ext-r-groups",
    "ext-c2-groups",
    "motivic-nilpotence",
    "tau-multiples",
    "tau-extensions",
    "hidden-extensions",
]
NEW = {n: n for n in NOTES} | {"unstable-groups-plan": "unstable-groups"}
SKIP = {
    "scripts/proofs_move.py",
    "scripts/spec_move.py",
    "research/spec-reorganization.md",
}
NAMES = "|".join(sorted(NOTES, key=len, reverse=True))
PATH = re.compile(rf"(?<![\w-])research/({NAMES})\.md")
LINK = re.compile(r"\]\((?![a-z]+:|#|/)([^)\s#]+)(#[^)\s]*)?\)")


def tracked() -> list[str]:
    out = subprocess.run(
        ["git", "ls-files", "-z"], cwd=ROOT, capture_output=True, check=True
    )
    return [f for f in out.stdout.decode().split("\0") if f]


def moved(path: str) -> str:
    """Where the file at an old or new path is now."""
    m = re.fullmatch(rf"research/({NAMES})\.md", path)
    return f"proofs/{NEW[m[1]]}.md" if m else path


def relink(text: str, old: str, new: str) -> str:
    """The relative links of a Markdown file that was at `old` and is at `new`."""

    def one(m: re.Match[str]) -> str:
        there = posixpath.normpath(posixpath.join(posixpath.dirname(old), m[1]))
        if (moved(there) == there and old == new) or not (
            ROOT / moved(there)
        ).exists():
            return m[0]
        rel = posixpath.relpath(moved(there), posixpath.dirname(new) or ".")
        return f"]({rel}{'/' if m[1].endswith('/') else ''}{m[2] or ''})"

    return LINK.sub(one, text)


def main() -> None:
    (ROOT / "proofs").mkdir(exist_ok=True)
    was = {}
    for name in NOTES:
        old = f"research/{name}.md"
        if (ROOT / old).exists():
            subprocess.run(["git", "mv", old, moved(old)], cwd=ROOT, check=True)
            was[moved(old)] = old
    changed = 0
    for f in tracked():
        p = ROOT / f
        if f in SKIP or not p.is_file() or p.is_symlink():
            continue
        try:
            text = p.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        new = relink(text, was.get(f, f), f) if f.endswith(".md") else text
        new = PATH.sub(lambda m: moved(m[0]), new)
        # the one note with a new name, where only its name is given
        new = new.replace("unstable-groups-plan", "unstable-groups")
        if new != text:
            p.write_text(new, encoding="utf-8")
            changed += 1
    print(
        f"proofs_move: {len(was)} notes moved, paths rewritten in {changed} files"
    )


if __name__ == "__main__":
    main()
