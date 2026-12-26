"""Cards for the hypotheses of the conditional theorems on stable stems, so that they can be read without Lean.

    uv run python scripts/conditional_cards.py [--write | --reader FILE]

Reads research/conditional-inputs.yaml and takes the docstring and the statement of each hypothesis from the Lean files. --write puts the cards into
research/conditional-inputs.md; without an option it compares. --reader writes the cards without the results of earlier readings and without our docstrings, for a
fresh reader. A reading holds for the Lean statement it was made for: if that changes, the card says so."""

import argparse
import hashlib
import re
import sys
from pathlib import Path
from typing import Any

import yaml

ROOT = Path(__file__).resolve().parents[1]
INPUTS = ROOT / "research/conditional-inputs.yaml"
CARDS = ROOT / "research/conditional-inputs.md"
LEAN = ROOT / "lean/AtlasOfSpheres/Theory/Conditional"

DOC = r"/--((?:(?!-/).)*)-/\n"


def lean_input(where: str) -> tuple[str, str]:
    """The docstring and the statement of `File.lean#Name` or `File.lean#Structure.field`."""
    file, name = where.split("#")
    text = (LEAN / file).read_text(encoding="utf-8")
    owner, _, field = name.partition(".")
    head = re.search(
        rf"{DOC}((?:structure|def|abbrev) {re.escape(owner)}\b.*?)(?=\n\n|\Z)",
        text,
        re.S,
    )
    if not head:
        raise SystemExit(f"{where}: not found")
    doc, body = head.groups()
    if field:
        # the fields of a structure can be separated by nothing but their docstrings
        at = re.search(
            rf"{DOC}(  {re.escape(field)} :.*?)(?=\n  /--|\n  \[|\Z)",
            body,
            re.S,
        )
        if not at:
            raise SystemExit(f"{where}: no such field")
        doc, body = at.groups()
    return " ".join(doc.split()), body.rstrip()


def fingerprint(statement: str) -> str:
    return hashlib.sha256(" ".join(statement.split()).encode()).hexdigest()[:12]


def inputs() -> list[dict[str, Any]]:
    records: list[dict[str, Any]] = yaml.safe_load(
        INPUTS.read_text(encoding="utf-8")
    )["inputs"]
    ids = [r["id"] for r in records]
    assert len(set(ids)) == len(ids), "two records with one id"
    return records


def card(record: dict[str, Any], *, reader: bool) -> str:
    doc, statement = lean_input(record["lean"])
    for other in record.get("with", []):
        statement += "\n\n" + lean_input(other)[1]
    seen = fingerprint(statement)
    out = [
        f"## `{record['id']}`",
        "",
        record["claim"],
        "",
        f"- Kind: {record['kind']}",
        "- Used in: " + ", ".join(f"`{x}`" for x in record["used_in"]),
    ]
    out += [f"- Source: {s['ref']}, {s['locator']}" for s in record["sources"]]
    if not record["sources"]:
        out.append("- Source: none named; a standard fact")
    if not reader:
        reading = record.get("checked")
        if not reading:
            out.append("- **Not read again yet**")
        else:
            after = (
                f" *Since then:* {reading['after']}"
                if "after" in reading
                else ""
            )
            stale = (
                ""
                if reading["statement"] == seen
                else " **The Lean statement has changed since.**"
            )
            out.append(
                f"- Read again on {reading['date']} by {reading['by']}: **{reading['verdict']}**. {reading['note']}{after}{stale}"
            )
    out += [
        "",
        f"In Lean (`{record['lean'].replace('#', '`, `')}`, fingerprint `{seen}`):",
        "",
    ]
    out += ["```lean", statement, "```"]
    if not reader:
        out += [
            "",
            f"<details><summary>The comment in Lean</summary>\n\n{doc}\n\n</details>",
        ]
    return "\n".join(out)


def page(*, reader: bool = False) -> str:
    records = inputs()
    if reader:
        head = "# Hypotheses to check\n"
    else:
        counts: dict[str, int] = {}
        for r in records:
            verdict = (
                r["checked"]["verdict"]
                if r.get("checked")
                else "not read again"
            )
            counts[verdict] = counts.get(verdict, 0) + 1
        summary = ", ".join(f"{v} {k}" for k, v in sorted(counts.items()))
        head = f"""# The hypotheses of the conditional stems, as cards

*Written by `scripts/conditional_cards.py` from `conditional-inputs.yaml` and the Lean files; do not edit.*

The theorems in `lean/AtlasOfSpheres/Theory/Conditional/` say what follows if these {len(records)} statements hold. None is proved in Lean, so what the
theorems are worth is decided here. What such a theorem gives and does not give: [`conditional-stems.md`](conditional-stems.md).

"Read again" means: by a reader who saw the claim, the Lean statement and the source, but not our notes. The readers so far are language models; no expert has
read this. *confirmed*: the source says it. *partly*: the source says less, or a step is missing; the note says which. *not checked*: the source was not at hand.
State: {summary}.
"""
    return (
        head
        + "\n"
        + "\n\n".join(card(r, reader=reader) for r in records)
        + "\n"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--write", action="store_true")
    ap.add_argument("--reader", type=Path)
    args = ap.parse_args()
    if args.reader:
        args.reader.write_text(page(reader=True), encoding="utf-8")
        return 0
    if args.write:
        CARDS.write_text(page(), encoding="utf-8")
        return 0
    same = CARDS.exists() and CARDS.read_text(encoding="utf-8") == page()
    print(
        "the cards are up to date"
        if same
        else "run with --write: the cards are out of date"
    )
    return 0 if same else 1


if __name__ == "__main__":
    sys.exit(main())
