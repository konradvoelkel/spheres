#!/usr/bin/env python3
"""The numbers in STATUS.md and in the prose of other files, computed from data/atlas.yaml and the Lean files.

    uv run python scripts/status_numbers.py           # rewrite the numbers
    uv run python scripts/status_numbers.py --check   # exit 1 if a number is stale
    uv run python scripts/status_numbers.py --print   # print the block of STATUS.md only
    uv run python scripts/status_numbers.py --names   # every number that prose can use, with its value

Two kinds of generated text; everything around them is prose and stays as it is.

1. The block of STATUS.md between `<!-- status-numbers:begin -->` and `<!-- status-numbers:end -->`: the data in
   numbers and the count of Lean statements. Whoever changes the data or the generator regenerates it (the
   leads bot does so in its pull request), and `--check` always checks it.
2. The numbers in prose (`PROSE`): a number inside a sentence is written `<!--n:NAME-->130<!--/n-->`, a table
   between `<!-- numbers:NAME:begin -->` and `<!-- numbers:NAME:end -->`. They count the Lean statements and
   the proofs. They are written on the trunk only (`scripts/lean_bookkeeping.py`, `lean/README.md`,
   "Working in parallel"): a branch that proves a statement leaves them alone, and its check runs with
   `LANE=1`, which skips them (`--lane`).

The statements are those the generator would write (`scripts/atlas/lean.py`); a statement counts as proved when
its proof in the Lean file is not `sorry` (`lean_report.proved_keys`). Neither needs a Lean build.
"""

from __future__ import annotations

import argparse
import os
import re
import sys
from collections import Counter
from collections.abc import Iterable, Mapping, Sequence
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas import domain, lean_report
from atlas import lean as L
from atlas.loader import load_plain

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data" / "atlas.yaml"
STATUS = ROOT / "STATUS.md"
LEAN = ROOT / "lean"
BEGIN = "<!-- status-numbers:begin -->"
END = "<!-- status-numbers:end -->"
# The files whose prose holds generated numbers (kind 2 above), relative to the repository.
PROSE = ("README.md", "STATUS.md")
INLINE = re.compile(r"<!--n:(?P<name>[A-Za-z0-9_.]+)-->[^<]*<!--/n-->")
TABLE = re.compile(
    r"<!-- numbers:(?P<name>[A-Za-z0-9_.-]+):begin -->\n.*?<!-- numbers:(?P=name):end -->",
    re.S,
)
# How prose groups the atlases. Every atlas of the data is in exactly one group (a test checks it).
GROUPS = {
    "classical": ("classical_unstable", "classical_stable", "etale"),
    "groups": (
        "classical_su",
        "classical_so",
        "classical_sp",
        "classical_exceptional",
    ),
    "c2": ("c2_unstable", "c2_stable"),
    "motivic": ("motivic_unstable", "motivic_stable", "eta_periodic"),
    "motivic_groups": (
        "motivic_sl",
        "motivic_sp",
        "motivic_spin",
        "motivic_exceptional",
    ),
    "c2_groups": ("c2_su", "c2_spin", "c2_sp", "c2_exceptional"),
    "spectra": ("classical_spectra", "motivic_spectra"),
}
# The rows of the table `lean-by-atlas`, in this order; an atlas that is not named here follows under its id.
ATLAS_ROWS = (
    ("classical_unstable", "classical unstable"),
    ("classical_stable", "classical stable"),
    ("classical_so", "`SO(n)`"),
    ("classical_su", "`SU(n)`"),
    ("classical_sp", "`Sp(n)`"),
    ("classical_exceptional", "exceptional groups"),
    ("c2_stable", "`C₂` stable"),
    ("c2_unstable", "`C₂` unstable"),
    ("motivic_stable", "motivic stable"),
    ("motivic_unstable", "motivic unstable"),
    ("eta_periodic", "`η`-periodic"),
    ("motivic_sl", "split `SL_n`"),
    ("motivic_sp", "split `Sp_n`"),
    ("motivic_spin", "split `Spin_n`"),
    ("motivic_exceptional", "split exceptional groups"),
    ("c2_su", "`C₂`: `SU(n)`"),
    ("c2_spin", "`C₂`: `Spin(n)`"),
    ("c2_sp", "`C₂`: `Sp(n)`"),
    ("c2_exceptional", "`C₂`: exceptional groups"),
    ("etale", "étale"),
    ("classical_spectra", "spectra: `ko`, `ku`, `tmf`, `L_{K(1)}S`"),
    ("motivic_spectra", "motivic spectra: `kq`, `kgl`"),
)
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


# ---- the numbers in prose --------------------------------------------------------------------


def _n(n: int) -> str:
    """A count as prose writes it: 3,446."""
    return f"{n:,}"


def lean_numbers(plain: dict[str, Any], lean_dir: Path) -> dict[str, str]:
    """Every number that prose can use, by name.

    `lean.statements`, `lean.proved`, `lean.unproved`, `lean.missing` (items without a statement), `lean.open`
    (open values, with nothing to state), and each of the first four also `.ATLAS` for an atlas id and `.GROUP`
    for a group of `GROUPS`. A map rule counts for the atlas it starts from, as on the site.
    `lean.completed.statements` and `lean.completed.items`: the statements about a completion of the
    motivic sphere, and their items."""
    blocks, skipped = L.inventory(domain.build(plain), plain)
    proved = lean_report.proved_keys(lean_dir)
    counts = {
        "statements": Counter(b.atlas for b in blocks),
        "proved": Counter(b.atlas for b in blocks if b.key in proved),
        "unproved": Counter(b.atlas for b in blocks if b.key not in proved),
        "missing": Counter(s.atlas for s in L.missing(skipped)),
        "open": Counter(s.atlas for s in L.open_values(skipped)),
    }
    atlases = [a["id"] for a in plain.get("atlases") or []]
    out: dict[str, str] = {}
    for what, by in counts.items():
        out[f"lean.{what}"] = _n(sum(by.values()))
        for a in atlases:
            out[f"lean.{what}.{a}"] = _n(by[a])
        for g, members in GROUPS.items():
            out[f"lean.{what}.{g}"] = _n(sum(by[a] for a in members))
    completed = [b for b in blocks if "SphereCompletion" in b.binders]
    out["lean.completed.statements"] = _n(len(completed))
    out["lean.completed.items"] = _n(len({b.item for b in completed}))
    return out


def lean_tables(plain: dict[str, Any], lean_dir: Path) -> dict[str, str]:
    """Every table that prose can use, by name.

    `lean-by-atlas`: statements and proofs per atlas. Here the map rules are a row of their own."""
    blocks, _ = L.inventory(domain.build(plain), plain)
    proved = lean_report.proved_keys(lean_dir)
    known = [a["id"] for a in plain.get("atlases") or []]
    named = dict(ATLAS_ROWS)
    order = [a for a, _ in ATLAS_ROWS if a in known]
    order += [a for a in known if a not in named]
    rows = []
    for a in order:
        mine = [b for b in blocks if b.atlas == a and b.item_kind != "map_rule"]
        rows.append((named.get(a, a), mine))
    rows.append(
        (
            "maps between the atlases",
            [b for b in blocks if b.item_kind == "map_rule"],
        )
    )
    lines = ["| Atlas | Statements | Proved |", "|---|---|---|"]
    lines += [
        f"| {label} | {_n(len(bs))} | {_n(sum(b.key in proved for b in bs))} |"
        for label, bs in rows
    ]
    lines.append(
        f"| **all** | **{_n(len(blocks))}** | **{_n(sum(b.key in proved for b in blocks))}** |"
    )
    return {"lean-by-atlas": "\n".join(lines) + "\n"}


class UnknownName(KeyError):
    """A marker names a number or a table that this script does not compute."""


def fill(
    text: str, numbers: Mapping[str, str], tables: Mapping[str, str]
) -> str:
    """`text` with every marked number and table written anew."""

    def number(m: re.Match[str]) -> str:
        name = m.group("name")
        if name not in numbers:
            raise UnknownName(name)
        return f"<!--n:{name}-->{numbers[name]}<!--/n-->"

    def table(m: re.Match[str]) -> str:
        name = m.group("name")
        if name not in tables:
            raise UnknownName(name)
        return f"<!-- numbers:{name}:begin -->\n{tables[name]}<!-- numbers:{name}:end -->"

    return TABLE.sub(table, INLINE.sub(number, text))


def names_in(text: str) -> list[str]:
    """The names of the numbers and tables that a text marks."""
    return [
        m.group("name") for rx in (INLINE, TABLE) for m in rx.finditer(text)
    ]


def prose(
    root: Path, plain: dict[str, Any], files: Sequence[str] = PROSE
) -> dict[Path, str]:
    """The files of `files` under `root`, each with its numbers written anew."""
    numbers, tables = (
        lean_numbers(plain, root / "lean"),
        lean_tables(plain, root / "lean"),
    )
    out = {}
    for rel in files:
        path = root / rel
        try:
            out[path] = fill(path.read_text(encoding="utf-8"), numbers, tables)
        except UnknownName as ex:
            raise SystemExit(
                f"{rel}: no number or table is called {ex.args[0]} (see --names)"
            ) from None
    return out


def lane() -> bool:
    """Whether this run is a lane's (`LANE=1`): a branch that leaves the numbers in prose and the history to the
    trunk (`lean/README.md`, "Working in parallel")."""
    return os.environ.get("LANE", "") == "1"


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--print", action="store_true")
    mode.add_argument("--names", action="store_true")
    ap.add_argument(
        "--lane",
        action="store_true",
        default=lane(),
        help="leave the numbers in prose alone: only the block of STATUS.md (also LANE=1)",
    )
    ap.add_argument("--data", type=Path, default=DATA)
    ap.add_argument("--status", type=Path, default=STATUS)
    a = ap.parse_args(argv)
    plain = load_plain(a.data)
    block = render(plain)
    if a.print:
        print(block, end="")
        return 0
    if a.names:
        for name, value in sorted(lean_numbers(plain, LEAN).items()):
            print(f"{name}\t{value}")
        for name in sorted(lean_tables(plain, LEAN)):
            print(f"{name}\t(a table)")
        return 0
    new = {} if a.lane else prose(ROOT, plain)
    # STATUS.md has the block and, as one of the files of PROSE, numbers in its prose
    status = a.status.resolve()
    new[status] = splice(
        new.get(status) or a.status.read_text(encoding="utf-8"), block
    )
    stale = [
        p for p, text in new.items() if p.read_text(encoding="utf-8") != text
    ]
    if a.check:
        for p in stale:
            print(
                f"{p.name}: the numbers are stale; run uv run python scripts/status_numbers.py"
                + (
                    "" if a.lane else " (on a lane's branch: check with LANE=1)"
                ),
                file=sys.stderr,
            )
        return 1 if stale else 0
    for p in stale:
        p.write_text(new[p], encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
