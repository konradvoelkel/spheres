#!/usr/bin/env python3
"""Canonical formatting of data/atlas.yaml: key order per item, 2-space indentation, and a check
that entries are ordered by target (p, q), then source (a, b), then base, then id.

    uv run python scripts/fmt_atlas.py data/atlas.yaml           # rewrite in place
    uv run python scripts/fmt_atlas.py --check data/atlas.yaml   # exit 1 if not canonical

Entries are never moved automatically (comments between them would travel wrongly); an
out-of-order entry is reported with the id it should follow.
"""

from __future__ import annotations

import argparse
import difflib
import io
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas.loader import yaml_rt
from ruamel.yaml.comments import CommentedMap

TOP = [
    "schema_version",
    "conventions_version",
    "title",
    "license",
    "atlases",
    "vocabularies",
    "references",
    "rules",
    "map_rules",
    "sequences",
    "families",
    "tables",
    "element_tables",
    "real_forms",
    "relations",
    "entries",
    "notes",
    "problems",
    "errata",
]
COMMON = [
    "id",
    "atlas",
    "title",
    "kind",
    "map",
    "params",
    "where",
    "terms",
    "shift",
    "from_base",
    "integral",
    "between",
    "summands",
    "property",
    "qualifier",
    "target",
    "source",
    "base",
    "level",
    "group_kind",
    "regime",
    "status",
    "conclusion",
    "value",
    "statement",
    "sketch",
    "techniques",
    "citations",
    "derived_from",
    "conditional_on",
    "supersedes",
    "implications",
    "verification",
    "lean",
    "added",
    "cells",
]
ORDERS = {
    "entries": COMMON,
    "families": COMMON,
    "rules": COMMON,
    "tables": COMMON,
    "map_rules": COMMON,
    "sequences": COMMON,
    "atlases": [
        "id",
        "label",
        "kind",
        "path",
        "description",
        "bases",
        "display",
        "default_target",
        "default_base",
    ],
    "notes": [
        "id",
        "kind",
        "title",
        "text",
        "about",
        "citations",
        "verification",
    ],
    "problems": [
        "id",
        "title",
        "status",
        "statement",
        "asked",
        "remaining",
        "history",
        "about",
        "verification",
        "added",
    ],
    "errata": [
        "id",
        "kind",
        "title",
        "statement",
        "correction",
        "sources",
        "about",
        "resolution",
        "atlas_choice",
        "verification",
        "added",
    ],
    "references": [
        "id",
        "type",
        "authors",
        "title",
        "year",
        "venue",
        "volume",
        "pages",
        "arxiv",
        "doi",
        "mr",
        "url",
        "contains",
        "notation",
        "read",
        "note",
    ],
}
SUB = {
    "value": [
        "sheaf",
        "index",
        "latex",
        "plain",
        "zero",
        "generators",
        "extension",
        "bounds",
    ],
    "verification": ["level", "by", "date", "note"],
    "lean": ["status", "declaration", "file", "statement", "mathlib_targets"],
    "target": ["p", "q"],
    "source": ["a", "b"],
    "base": ["id", "requires"],
    "resolution": ["state", "text", "by"],
}
# Lists of mappings inside an item, each mapping in this key order.
SUB_LISTS = {
    "sources": ["ref", "locator", "says"],
    "about": ["atlas", "target", "source"],
}


def reorder(cm: CommentedMap, order: list[str]) -> CommentedMap:
    new = CommentedMap()
    keys = [k for k in order if k in cm] + [k for k in cm if k not in order]
    for k in keys:
        new[k] = cm[k]
        if k in cm.ca.items:
            new.ca.items[k] = cm.ca.items[k]
    new.ca.comment = cm.ca.comment
    if cm.fa.flow_style():
        new.fa.set_flow_style()
    return new


def canonical(doc: CommentedMap) -> CommentedMap:
    doc = reorder(doc, TOP)
    for key, order in ORDERS.items():
        seq = doc.get(key)
        if not seq:
            continue
        for i, item in enumerate(seq):
            if isinstance(item, CommentedMap):
                item = reorder(item, order)
                for sk, so in SUB.items():
                    if isinstance(item.get(sk), CommentedMap):
                        item[sk] = reorder(item[sk], so)
                if key == "errata":
                    for sk, so in SUB_LISTS.items():
                        xs = item.get(sk)
                        for j, x in enumerate(xs or []):
                            if isinstance(x, CommentedMap):
                                xs[j] = reorder(x, so)
                seq[i] = item
    return doc


def order_problems(doc: CommentedMap) -> list[str]:
    """Entries grouped by atlas (in the order of `atlases`), then by target, source, base, id."""
    atlas_order = [a.get("id") for a in doc.get("atlases") or []]
    out, prev = [], None
    for e in doc.get("entries") or []:
        try:
            t, s = e.get("target") or {}, e["source"]
            key = (
                atlas_order.index(e["atlas"])
                if e.get("atlas") in atlas_order
                else 99,
                tuple(sorted(t.items())),
                tuple(sorted(s.items())),
                str(e["base"]["id"]),
                e["id"],
            )
        except (KeyError, TypeError, AttributeError):
            continue
        if prev is not None and key < prev[0]:
            out.append(
                f"entry {e['id']!r} should come before {prev[1]!r} (order: atlas; target; source; base; id)"
            )
        else:
            prev = (key, e["id"])
    return out


def render(text: str) -> tuple[str, list[str]]:
    y = yaml_rt()
    doc = canonical(y.load(text))
    buf = io.StringIO()
    y.dump(doc, buf)
    return buf.getvalue(), order_problems(doc)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(
        description="canonical formatting of the atlas YAML"
    )
    ap.add_argument("atlas", type=Path)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)
    text = args.atlas.read_text(encoding="utf-8")
    new, problems = render(text)
    for p in problems:
        print(f"{args.atlas}: {p}", file=sys.stderr)
    if args.check:
        if new != text:
            diff = difflib.unified_diff(
                text.splitlines(True),
                new.splitlines(True),
                str(args.atlas),
                "canonical",
                n=1,
            )
            sys.stdout.writelines(list(diff)[:60])
            print(
                f"{args.atlas}: not canonical; run scripts/fmt_atlas.py {args.atlas}",
                file=sys.stderr,
            )
            return 1
        return 1 if problems else 0
    if new != text:
        args.atlas.write_text(new, encoding="utf-8")
        print(f"fmt_atlas: rewrote {args.atlas}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
