#!/usr/bin/env python3
"""A key for everything the Lean job of CI reads (research/fast-ci.md): two commits with one key get one verdict.

    uv run python scripts/lean_key.py            # the key
    uv run python scripts/lean_key.py --list     # what went into it, one line per input

A green Lean job on `main` leaves a mark under its key, and a later run with the same key does not build again. So an
input that is missing here is an error nobody sees before the nightly run, which always builds. The key covers

- every file in `lean/` except its Markdown,
- the programs of the job and every module of `scripts/` they import, found by following the imports,
- the packages those run with (`uv.lock`), and the workflow itself,
- of `data/atlas.yaml` only what the audit takes from it: the statements the data ask for, and each entry's `lean.status`.
"""

from __future__ import annotations

import argparse
import ast
import hashlib
import json
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas import domain
from atlas import lean as L
from atlas.loader import load_plain
from atlas.model import Atlas

ROOT = Path(__file__).resolve().parent.parent
PROGRAMS = ("sync_lean_stubs.py", "lean_debt.py", "lean_key.py")
OTHERS = ("uv.lock", ".python-version", ".github/workflows/ci.yml")


def _imported(path: Path, scripts: Path) -> Iterator[Path]:
    """The files in `scripts` that a Python file imports, wherever in it the import stands."""
    names: set[str] = set()
    package = path.parent.relative_to(scripts).parts
    for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
        if isinstance(node, ast.Import):
            names |= {a.name for a in node.names}
        elif isinstance(node, ast.ImportFrom):
            up = package[: len(package) - node.level + 1] if node.level else ()
            base = ".".join([*up, *([node.module] if node.module else [])])
            names |= {base} | {f"{base}.{a.name}" for a in node.names}
    for name in names:
        parts = name.split(".")
        for i in range(1, len(parts) + 1):
            at = scripts.joinpath(*parts[:i])
            for file in (at.with_suffix(".py"), at / "__init__.py"):
                if file.is_file():
                    yield file


def programs(root: Path = ROOT) -> list[Path]:
    """The programs of the Lean job with every module of `scripts/` they import."""
    scripts = root / "scripts"
    found: set[Path] = set()
    todo = [scripts / name for name in PROGRAMS]
    while todo:
        path = todo.pop()
        if path not in found:
            found.add(path)
            todo += _imported(path, scripts)
    return sorted(found)


def lean_files(root: Path = ROOT) -> list[Path]:
    """The files of `lean/`, without Lake's directory and without Markdown."""
    lean = root / "lean"
    return sorted(
        p
        for p in lean.rglob("*")
        if p.is_file()
        and p.relative_to(lean).parts[0] != ".lake"
        and p.suffix != ".md"
        and p.name != "AtlasAudit.lean"  # a local output, ignored by git
    )


def from_data(plain: dict[str, Any]) -> dict[str, Any]:
    """What the audit reads from the data."""
    blocks, _ = L.blocks(domain.build(plain), plain)
    return {
        "statements": sorted(
            (b.key, b.file, L.decl(b), b.entry or "") for b in blocks
        ),
        "status": sorted(
            (e["id"], e["lean"]["status"]) for e in L.lean_entries(Atlas(plain))
        ),
    }


def inputs(root: Path = ROOT) -> dict[str, str]:
    """Each input of the Lean job with its SHA-256."""
    files = [
        *lean_files(root),
        *programs(root),
        *(root / name for name in OTHERS),
    ]
    out = {
        p.relative_to(root).as_posix(): hashlib.sha256(
            p.read_bytes()
        ).hexdigest()
        for p in files
    }
    for name, part in from_data(
        load_plain(root / "data" / "atlas.yaml")
    ).items():
        text = json.dumps(part, ensure_ascii=False)
        out[f"data/atlas.yaml: {name}"] = hashlib.sha256(
            text.encode()
        ).hexdigest()
    return out


def key_of(found: dict[str, str]) -> str:
    text = "".join(f"{h}  {name}\n" for name, h in sorted(found.items()))
    return hashlib.sha256(text.encode()).hexdigest()[:32]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").split("\n")[0])
    ap.add_argument(
        "--list", action="store_true", help="the inputs with their hashes"
    )
    args = ap.parse_args(argv)
    found = inputs()
    if args.list:
        for name, h in sorted(found.items()):
            print(f"{h[:16]}  {name}")
    print(key_of(found))
    return 0


if __name__ == "__main__":
    sys.exit(main())
