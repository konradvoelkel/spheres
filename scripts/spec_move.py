#!/usr/bin/env python3
"""Moves the old sections of SPEC.md into the twelve chapters, renumbers them and rewrites the citations.

Used once for v1.0.0 (research/spec-reorganization.md), and by every branch that
started before the move: run it on the branch, commit, then merge main. It needs
the old SPEC.md and stops if the move is done already. Delete it with the note.
"""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SPEC = ROOT / "SPEC.md"
DEFS = ROOT / "lean" / "DEFINITIONS.md"
LAST_OLD_HEADING = "### 13.62 "

# chapter: its title, the old section whose text opens it or the opening
# sentence, and the old sections in their new order
CHAPTERS: list[tuple[str, str, str]] = [
    (
        "What the atlas is",
        "=Purpose, goal and the family of atlases.",
        "0 13 13.1 12 11",
    ),
    (
        "Mathematical conventions",
        "1",
        "1.1 1.2 1.3 1.5 13.18 13.41 13.16 13.40 13.62 13.34 13.36 13.37 13.54 13.56 13.57",
    ),
    (
        "The data (`data/atlas.yaml`)",
        "2",
        "2.1 2.2 2.3 2.3.1 2.3.2 1.4 15.2 2.6 13.49 13.10 11a 13.33 13.39 13.7 13.13 13.17 13.59",
    ),
    (
        "How a cell gets its value",
        "=The order of the candidates, and what gives one: rules, maps, transport, localization.",
        "2.4 2.4.1 2.4.2 2.5 13.2 13.3 13.5 13.12 13.11 13.19 13.20 13.21 13.29",
    ),
    (
        "Evidence",
        (
            "=What may be claimed, and with which words: announced results, preprints, machine proofs, "
            "our own conclusions, corrections."
        ),
        "2.2.1 2.3.3 13.42 13.27 13.43 13.46 13.60 13.14",
    ),
    (
        "Ext and the stems",
        "=The tables of Ext, the bounds they give, and what may be concluded from them.",
        "13.38 13.58 13.47 13.52 13.53 13.45",
    ),
    ("Checks and contracts", "3", "3.1 3.2 3.3 15 15.1 15.3 15.4 15.7"),
    ("Lean", "5", "5.1 5.2 5.7 15.5 15.6 5.3 5.6 5.4 5.5"),
    (
        "The site (`web/`)",
        "6",
        (
            "6.1 6.2 13.48 6.3 6.4 13.9 13.8 13.24 13.15 13.28 13.4 13.22 13.23 13.31 13.50 13.35 "
            "13.44 13.61 13.30 13.32 13.51 13.55"
        ),
    ),
    (
        "The published data",
        "=The files for browsers and programs, and how to cite them.",
        "4 13.26 13.25",
    ),
    ("Contributions and moderation", "14", "14.1 14.2 14.3 14.4 14.5 14.6"),
    (
        "Repository, CI, build, deploy",
        "=Where things are, and what runs when.",
        "7 8 6.5",
    ),
]
DEFINITIONS = [f"5.1.{i}" for i in range(1, 12)]
DROPPED = ["10", "13.6", "14.0", "15.8"]

NEW: dict[str, str] = {
    old: f"D{i}" for i, old in enumerate(DEFINITIONS, start=1)
}
for c, (_, opening, olds) in enumerate(CHAPTERS, start=1):
    if not opening.startswith("="):
        NEW[opening] = str(c)
    NEW.update({o: f"{c}.{i}" for i, o in enumerate(olds.split(), start=1)})

NUM = r"\d+a?(?:\.\d+)*"
# what may stand between SPEC and its section: a closing backtick or link, a
# line break with the comment sign of the next line
GLUE = r"(?:`|\]\([^)\s]*\)|,)*(?:[ \t]*\n[ \t]*(?:#|//|--|\*)?)?[ \t]*"
ITEM = rf"§§?\s?{NUM}"
MORE = rf"(?:(?:,| and| to|–)\s*(?:§§?\s?)?(?!\d{{4}}){NUM}(?![\w%]))"
CITED = re.compile(
    rf"(?P<pre>\[?`?SPEC(?:\.md)?{GLUE})(?P<list>{ITEM}{MORE}*)|"
    rf"(?P<pre2>SPEC )(?P<word>Section )?(?P<bare>\d+\.\d+(?:\.\d+)*)"
)
LATER = re.compile(r"§(13\.(?:1[2-9]|[2-6]\d))(?![\d.]*\d)")
DEFS_NAME = "`lean/DEFINITIONS.md`"


def other(old: str) -> str:
    """The new number, or the words for a section that is gone."""
    if old in DROPPED:
        return f"(former) §{old}"
    return "§" + NEW[old]


def rewrite(m: re.Match[str]) -> str:
    """One citation with everything listed after it."""
    if m["bare"]:
        return m[0] if m["bare"] not in NEW else f"SPEC {other(m['bare'])}"
    pre, out, inside = m["pre"], "", ""
    parts = re.split(rf"((?:§§?\s?)?{NUM})", m["list"])
    for sep, item in zip(parts[::2], parts[1::2], strict=False):
        old = item.lstrip("§ \n")
        if old not in NEW and old not in DROPPED:
            print("not a section of the old SPEC:", repr(m[0]))
            return m[0]
        new = other(old)
        if new.startswith("§D"):
            out += sep + ("" if inside == "D" else DEFS_NAME + " ")
            out += "§" + new[2:]
            inside = "D"
        else:
            out += sep + ("SPEC " if inside == "D" else "") + new
            inside = "S"
    if out.startswith(DEFS_NAME):  # the first one names the other file
        line = re.search(r"\n[ \t]*(?:#|//|--|\*)?[ \t]*$", pre)
        return (line[0] if line else "") + out
    return pre + out


def cite(text: str) -> str:
    """The text of a file other than SPEC.md, with its citations rewritten."""
    held: list[str] = []

    def hold(m: re.Match[str]) -> str:
        held.append(rewrite(m))
        return f"\x00{len(held) - 1}\x00"

    text = CITED.sub(hold, text)

    def later(m: re.Match[str]) -> str:
        before = text[max(0, m.start() - 60) : m.start()]
        own = re.search(r"\.md`?\)?,? §*[\d., §andto–]*$", before)
        return m[0] if own else other(m[1])

    text = LATER.sub(later, text)
    return re.sub("\x00(\\d+)\x00", lambda m: held[int(m[1])], text)


def inner(text: str) -> str:
    """The text of a section of the SPEC: a bare § is a section of it."""

    def one(m: re.Match[str]) -> str:
        before = text[max(0, m.start() - 80) : m.start()]
        if re.search(r"\.md`?\)?,? $", before):
            return m[0]  # a section of another document
        nums = re.split(rf"({NUM})", m[0])
        if any(n not in NEW and n not in DROPPED for n in nums[1::2]):
            print("left in SPEC.md:", repr(before[-40:] + m[0]))
            return m[0]
        out = nums[0]
        for i in range(1, len(nums), 2):
            new = other(nums[i])
            if new.startswith("§D"):
                out = out.rstrip("§") + f"{DEFS_NAME} §{new[2:]}"
            else:
                out += new.lstrip("§") if nums[i] in NEW else new
            out += nums[i + 1]
        return out

    return re.sub(rf"{ITEM}{MORE}*", one, text)


def sections(text: str) -> dict[str, tuple[str, str]]:
    """Old number -> title and text."""
    out: dict[str, tuple[str, str]] = {}
    current: str | None = None
    fence = False
    for line in text.split("\n"):
        fence ^= line.startswith("```")
        head = None if fence else re.match(rf"#+ ({NUM})\.? (.*)", line)
        if head:
            current = head[1]
            out[current] = (head[2], "")
        elif current is not None:
            title, body = out[current]
            out[current] = (title, body + line + "\n")
    return {
        k: (t, re.sub(r"(\n---)?\s*$", "", "\n" + b).strip("\n"))
        for k, (t, b) in out.items()
    }


def move() -> None:
    text = SPEC.read_text()
    old = sections(text)
    expected = {*NEW, *DROPPED}
    if set(old) != expected:
        sys.exit(f"sections do not match: {set(old) ^ expected}")
    head = text[: text.index("\n---\n")].replace("§2.4.2", "§4.3").strip()
    parts = [head, "---"]
    for c, (title, opening, olds) in enumerate(CHAPTERS, start=1):
        parts.append(f"## {c}. {title}")
        intro = opening[1:] if opening.startswith("=") else old[opening][1]
        parts.append(inner(intro))
        for o in olds.split():
            parts += [f"### {NEW[o]} {inner(old[o][0])}", inner(old[o][1])]
    SPEC.write_text("\n\n".join(p for p in parts if p) + "\n")
    parts = [
        "# The definitions behind the Lean statements",
        (
            "Which definition stands for each notion, in which file, what is proved about it, and what is **not proved**. "
            "What a statement of the atlas means is in [`SPEC.md`](../SPEC.md) §8.1; a bare § is a section of the SPEC. "
            "Paths are relative to `lean/AtlasOfSpheres/`; a file without a folder is in the folder last named."
        ),
    ]
    for i, o in enumerate(DEFINITIONS, start=1):
        parts += [f"## {i}. {old[o][0]}", inner(old[o][1])]
    DEFS.write_text("\n\n".join(parts) + "\n")


# What the script cannot decide: (file, old words, new words), each found once.
# In SPEC.md also wrong references and gaps that the move uncovered.
FIXES: list[tuple[str, str, str]] = [
    (
        "SPEC.md",
        "This section says for each notion",
        DEFS_NAME + " says for each notion",
    ),
    (
        "SPEC.md",
        "stores nothing in the browser (§3.11)",
        "stores nothing in the browser (§9.4)",
    ),
    (
        "SPEC.md",
        "still know the concept (§8.7)",
        "still know the concept (§8.6)",
    ),
    ("SPEC.md", "in all weights $\\pi_4$ of", "in all weights, $\\pi_4$ of"),
    (
        "SPEC.md",
        "\nAn atlas is a record under `atlases`",
        (
            "| `motivic_spectra` (§2.9) | $\\pi_{s,w}(E)$ for $\\mathbf{kq}$ and $\\mathbf{kgl}$ | number $e$ of the spectrum, "
            "stem $s$, weight $w$ | field |\n\nAn atlas is a record under `atlases`"
        ),
    ),
    (
        "STATUS.md",
        "conventions (§1), data model (§2), the family of atlases (§13), write path (§14), contracts and Lean (§15)",
        "conventions (§2), data (§3), how a cell gets its value (§4), evidence (§5), checks (§7), Lean (§8), the site (§9), write path (§11)",
    ),
    (
        "lean/README.md",
        (
            "[`SPEC.md`](../SPEC.md) §8 | what each definition says, and what about it is *not* proved (§5.1); how a "
            "statement is read off the data (§5.7)"
        ),
        (
            "[`DEFINITIONS.md`](DEFINITIONS.md), [`SPEC.md`](../SPEC.md) §8 | what each definition says, and what about it is *not* proved; "
            "how a statement is read off the data (§8.3)"
        ),
    ),
    (
        "lean/README.md",
        "tensored with `ℤ_[p]` (§5.7:",
        "tensored with `ℤ_[p]` (§8.3:",
    ),
    ("tests/test_kinds.py", "SPEC §2.1-1.3 and §13", "SPEC §2.1-2.3 and §1.3"),
    ("docs/verification/2026-12-05.md", "§2.5–§4.11", "§2.5, §4.10 and §4.11"),
    (
        "TODO.md",
        "SPEC §7.4 M9: more derivations",
        "SPEC §8.5: more derivations",
    ),
]


def fix() -> None:
    for name, old, new in FIXES:
        path = ROOT / name
        text = path.read_text()
        if text.count(old) == 1:
            path.write_text(text.replace(old, new))
        else:
            print(f"to be done by hand in {name}: {old[:70]!r}")
    text = SPEC.read_text()  # the old table of subsections by subject
    start = text.index("The subsections stand in the order in which")
    end = text.index("### 1.3 ")
    SPEC.write_text(text[:start] + text[end:])


def main() -> None:
    if LAST_OLD_HEADING not in SPEC.read_text():
        sys.exit("SPEC.md has no old section 13.62: the move is done already")
    names = subprocess.run(
        ["git", "ls-files", "-z"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.split("\0")
    skip = {
        "SPEC.md",
        "scripts/spec_move.py",
        "research/spec-reorganization.md",
    }
    n = 0
    for name in sorted(set(names) - skip - {""}):
        path = ROOT / name
        try:
            text = path.read_bytes().decode()
        except (UnicodeDecodeError, FileNotFoundError, IsADirectoryError):
            continue
        new = cite(text)
        if name == "data/ext/README.md":
            new = re.sub(
                r"(?<!\.md` )(?<!SPEC )§(13\.\d+)", lambda m: other(m[1]), new
            )
        if new != text:
            path.write_bytes(new.encode())
            n += 1
    move()
    fix()
    print(f"spec_move: SPEC.md moved, citations rewritten in {n} files")


if __name__ == "__main__":
    main()
