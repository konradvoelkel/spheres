"""What a newer TauCeti means for us: the commits between two of its tags, read against our Lean library.

`scripts/tauceti_survey.py` reads GitHub's pull requests. About 40 % of TauCeti's commits come from its own server and
have none (`research/tauceti-plan.md` §7.4), so this program reads the git history itself, in a clone that is already
there (by default the one in `lean/.lake/packages/TauCeti`, whose tags it fetches). It writes a report in Markdown:

- the move of the Lean toolchain and of mathlib, if there is one;
- the modules that we import and that were deleted, renamed or changed;
- the names of declarations that TauCeti gained and that we have too (by the last two components): candidates for a duplicate;
- the commits whose title is near the atlas (the keywords of `tauceti_survey.py`).

Titles and names only: a duplicate under another name is not found.

    uv run python scripts/tauceti_pin.py
    uv run python scripts/tauceti_pin.py --old main-2026-12-24 --new main-2026-12-25 --offline
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
import tomllib
from collections.abc import Iterable
from pathlib import Path

from tauceti_survey import KEYWORDS

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"
COMMIT = "https://github.com/TauCetiProject/TauCeti/commit/"
NIGHTLY = re.compile(r"main-\d{4}-\d{2}-\d{2}")
IMPORT = re.compile(
    r"^(?:public )?(?:meta )?import (?:all )?(TauCeti[\w.]*)", re.M
)
DECL = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:public|protected|noncomputable|scoped|unsafe|partial|meta) )*"
    r"(?:theorem|lemma|def|abbrev|structure|class|inductive|instance)\s+([^\s:({\[⦃]+)"
)


def git(clone: Path, *args: str) -> str:
    return subprocess.run(
        ["git", "-C", str(clone), *args],
        check=True,
        capture_output=True,
        text=True,
    ).stdout


def pinned(lakefile: str) -> str:
    """The tag of TauCeti in our lakefile."""
    for req in tomllib.loads(lakefile)["require"]:
        if req["name"] == "TauCeti":
            return str(req["rev"])
    raise ValueError("no TauCeti in the lakefile")


def newest(tags: Iterable[str]) -> str:
    return max(t for t in tags if NIGHTLY.fullmatch(t))


def our_files() -> list[Path]:
    return [
        p
        for p in sorted(LEAN.rglob("*.lean"))
        if ".lake" not in p.relative_to(LEAN).parts
    ]


def module(path: str) -> str:
    return path.removesuffix(".lean").replace("/", ".")


def key(name: str) -> str | None:
    """What two names are compared by: the last two components. None for a single plain word such as `map`."""
    parts = name.removeprefix("_root_.").split(".")
    if len(parts) == 1 and re.fullmatch(r"[a-z]+", parts[0]):
        return None
    return ".".join(parts[-2:])


def names(lines: Iterable[str]) -> set[str]:
    return {m[1] for line in lines if (m := DECL.match(line))}


def gained(diff: str) -> dict[str, str]:
    """The declaration names a diff adds and nowhere removes, each with its file."""
    added: dict[str, str] = {}
    removed: set[str] = set()
    path = ""
    for line in diff.splitlines():
        if line.startswith("+++ "):
            path = line[4:].removeprefix("b/")
        elif line.startswith("--- "):
            continue
        elif line.startswith("+") and (m := DECL.match(line[1:])):
            added.setdefault(m[1], path)
        elif line.startswith("-") and (m := DECL.match(line[1:])):
            removed.add(m[1])
    return {n: p for n, p in added.items() if n not in removed}


def touched(status: str, imported: set[str]) -> dict[str, list[str]]:
    """The imported modules in the output of `git diff --name-status`, by what happened to them."""
    out: dict[str, list[str]] = {"deleted": [], "renamed": [], "changed": []}
    for line in status.splitlines():
        kind, *paths = line.split("\t")
        if (old := module(paths[0])) not in imported:
            continue
        if kind == "D":
            out["deleted"].append(old)
        elif kind.startswith("R"):
            out["renamed"].append(f"{old} → {module(paths[1])}")
        elif kind == "M":
            out["changed"].append(old)
    return out


def bullets(items: Iterable[str]) -> list[str]:
    return [f"- {i}" for i in items] or ["- none"]


def report(clone: Path, old: str, new: str) -> str:
    span = f"{old}..{new}"
    texts = [p.read_text() for p in our_files()]
    imported = {m for t in texts for m in IMPORT.findall(t)}
    ours = {key(n) for t in texts for n in names(t.splitlines())} - {None}
    log = [
        line.split("\t", 2)
        for line in git(
            clone, "log", "--format=%H%x09%cs%x09%s", span
        ).splitlines()
    ]
    near = [c for c in log if KEYWORDS.search(c[2])]
    base = []
    for tag in (old, new):
        packages = json.loads(git(clone, "show", f"{tag}:lake-manifest.json"))[
            "packages"
        ]
        mathlib = next(p["rev"] for p in packages if p["name"] == "mathlib")
        chain = git(clone, "show", f"{tag}:lean-toolchain").strip()
        base.append(f"{chain}, mathlib {mathlib[:7]}")
    status = touched(
        git(clone, "diff", "--name-status", "-M", old, new), imported
    )
    twins = [
        f"`{n}` in `{p}`"
        for n, p in sorted(
            gained(git(clone, "diff", "-U0", old, new, "--", "TauCeti")).items()
        )
        if key(n) in ours
    ]
    moved = "unchanged" if base[0] == base[1] else f"was {base[0]}"
    out = [
        f"# TauCeti from {old} to {new}",
        "",
        "Made by `scripts/tauceti_pin.py`. Titles and names only.",
        "",
        f"- {len(log)} commits, {len(near)} with a title near the atlas.",
        f"- {base[1]} ({moved}).",
        f"- We import {len(imported)} of its modules.",
        "",
    ]
    for kind, items in status.items():
        out += [f"## Imported by us and {kind} ({len(items)})", ""]
        out += [*bullets(f"`{i}`" for i in sorted(items)), ""]
    out += [
        f"## New names that we have too ({len(twins)})",
        "",
        *bullets(twins),
        "",
    ]
    out += [f"## Commits near the atlas ({len(near)})", ""]
    out += bullets(f"[{h[:9]}]({COMMIT}{h}) {d} {t}" for h, d, t in near)
    return "\n".join(out) + "\n"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--old", help="tag (default: the one in our lakefile)")
    ap.add_argument("--new", help="tag (default: the newest nightly)")
    ap.add_argument(
        "--clone", type=Path, default=LEAN / ".lake/packages/TauCeti"
    )
    ap.add_argument("--out", type=Path, default=ROOT / "build/tauceti-survey")
    ap.add_argument(
        "--offline", action="store_true", help="do not fetch new tags"
    )
    args = ap.parse_args(argv)
    if not args.offline:
        git(args.clone, "fetch", "-q", "--tags", "origin")
    old = args.old or pinned((LEAN / "lakefile.toml").read_text())
    new = args.new or newest(git(args.clone, "tag").split())
    if old == new:
        print(f"nothing new: {old} is the newest nightly", file=sys.stderr)
        return 0
    args.out.mkdir(parents=True, exist_ok=True)
    path = args.out / f"pin-{new}.md"
    path.write_text(report(args.clone, old, new))
    print(f"wrote {path}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
