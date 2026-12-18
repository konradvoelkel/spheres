#!/usr/bin/env python3
"""The numbers in STATUS.md, computed from data/atlas.yaml.

    uv run python scripts/status_numbers.py           # rewrite the block in STATUS.md
    uv run python scripts/status_numbers.py --check   # exit 1 if the block is stale
    uv run python scripts/status_numbers.py --print   # print the block only

The block sits between the markers `<!-- status-numbers:begin -->` and
`<!-- status-numbers:end -->`; everything outside them is prose and stays as
it is. The Lean counts come from `scripts/atlas/lean.py` (the statements the
generator would write), not from a Lean build.
"""

from __future__ import annotations

import argparse
import sys
from collections import Counter
from collections.abc import Iterable, Mapping
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas import domain
from atlas import lean as L
from atlas.loader import load_rt, to_plain

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "atlas.yaml"
STATUS = ROOT / "STATUS.md"
BEGIN = "<!-- status-numbers:begin -->"
END = "<!-- status-numbers:end -->"
LEVELS = ("citation_checked", "unverified")
# Sections with a `verification` on every item, in the order of the table.
VERIFIED = (
    ("entries", "Entries"),
    ("families", "Families"),
    ("tables", "Tables"),
    ("rules", "Rules"),
    ("map_rules", "Map rules"),
    ("sequences", "Exact sequences"),
    ("maps", "Maps"),
    ("notes", "Notes"),
    ("problems", "Problems"),
    ("errata", "Errata"),
)


def _items(plain: Mapping[str, Any], section: str) -> list[dict[str, Any]]:
    if section == "maps":
        vocab = plain.get("vocabularies") or {}
        return list(vocab.get("maps") or [])
    return list(plain.get(section) or [])


def _split(counts: Counter[str]) -> str:
    """`proved 60, open_unknown 18`, most frequent first, ties by name."""
    pairs = sorted(counts.items(), key=lambda kv: (-kv[1], kv[0]))
    return ", ".join(f"{k} {n}" for k, n in pairs)


def _count(xs: Iterable[dict[str, Any]], key: str) -> Counter[str]:
    return Counter(str(x.get(key)) for x in xs)


def _level(x: Mapping[str, Any]) -> str:
    v = x.get("verification") or {}
    return str(v.get("level", "unverified"))


def lean_counts(plain: dict[str, Any]) -> tuple[int, Counter[str], int]:
    """Statements the generator writes, the items without a statement by category, and the open values (no
    bound either, so nothing to state: counted as open, not as missing)."""
    blocks, skipped = L.inventory(domain.build(plain), plain)
    missing = Counter(s.category for s in L.missing(skipped))
    return len(blocks), missing, len(L.open_values(skipped))


def render(plain: dict[str, Any]) -> str:
    """The block between the markers (without them)."""
    atlases = plain.get("atlases") or []
    tables = _items(plain, "tables")
    efforts = _items(plain, "efforts")
    refs = _items(plain, "references")
    vocab = plain.get("vocabularies") or {}
    errata = _items(plain, "errata")
    n_stmt, missing, n_open = lean_counts(plain)
    rows = [
        ("Atlases", f"{len(atlases)}: " + ", ".join(a["id"] for a in atlases)),
        (
            "Entries",
            (
                f"{len(_items(plain, 'entries'))} "
                f"({_split(_count(_items(plain, 'entries'), 'status'))})"
            ),
        ),
        ("Families", str(len(_items(plain, "families")))),
        (
            "Tables",
            (
                f"{len(tables)}, with "
                f"{sum(len(t.get('cells') or []) for t in tables)} values"
            ),
        ),
        ("Rules", str(len(_items(plain, "rules")))),
        ("Maps", str(len(_items(plain, "maps")))),
        ("Map rules", str(len(_items(plain, "map_rules")))),
        (
            "References",
            (
                f"{len(refs)} ({sum(1 for r in refs if r.get('not_seen'))} "
                "not yet seen)"
            ),
        ),
        ("Techniques", str(len(vocab.get("techniques") or []))),
        (
            "Notes",
            (
                f"{len(_items(plain, 'notes'))} "
                f"({_split(_count(_items(plain, 'notes'), 'kind'))})"
            ),
        ),
        (
            "Problems",
            (
                f"{len(_items(plain, 'problems'))} "
                f"({_split(_count(_items(plain, 'problems'), 'status'))})"
            ),
        ),
        (
            "Errata",
            f"{len(errata)} ("
            + _split(
                Counter(
                    str((x.get("resolution") or {}).get("state"))
                    for x in errata
                )
            )
            + ")",
        ),
        (
            "Efforts",
            (
                f"{len(efforts)} ({_split(_count(efforts, 'kind'))}; "
                f"{sum(1 for e in efforts if e.get('unconfirmed'))} "
                "partly unconfirmed)"
            ),
        ),
        (
            "Formalization targets",
            str(len(_items(plain, "formalization_targets"))),
        ),
        (
            "Lean statements",
            (
                f"{n_stmt} generated; {sum(missing.values())} items without a "
                f"statement ({_split(missing)}); {n_open} open values, counted "
                "as open"
            ),
        ),
    ]
    out = [
        "| What | Count |",
        "|---|---|",
        *(f"| {k} | {v} |" for k, v in rows),
        "",
        "Verification levels (`verification.level`, docs/VERIFICATION.md):",
        "",
        "| Section | " + " | ".join(f"`{lv}`" for lv in LEVELS) + " |",
        "|---|" + "---:|" * len(LEVELS),
    ]
    for section, label in VERIFIED:
        c = Counter(_level(x) for x in _items(plain, section))
        out.append(
            f"| {label} | " + " | ".join(str(c[lv]) for lv in LEVELS) + " |"
        )
    return "\n".join(out) + "\n"


def splice(text: str, block: str) -> str:
    """`text` with the block between the markers replaced by `block`."""
    head, sep, rest = text.partition(BEGIN)
    _, sep2, tail = rest.partition(END)
    if not sep or not sep2:
        raise SystemExit(f"STATUS.md: markers {BEGIN} / {END} not found")
    return f"{head}{BEGIN}\n{block}{END}{tail}"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--print", action="store_true")
    ap.add_argument("--data", type=Path, default=DATA)
    ap.add_argument("--status", type=Path, default=STATUS)
    a = ap.parse_args(argv)
    block = render(to_plain(load_rt(a.data)))
    if a.print:
        print(block, end="")
        return 0
    old = a.status.read_text(encoding="utf-8")
    new = splice(old, block)
    if a.check:
        if new != old:
            print(
                f"{a.status.name}: the numbers are stale; run "
                "uv run python scripts/status_numbers.py",
                file=sys.stderr,
            )
            return 1
        return 0
    if new != old:
        a.status.write_text(new, encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
