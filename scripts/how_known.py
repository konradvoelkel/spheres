"""How each value is known: which rest on a computer calculation, and which on argument alone (SPEC §9.18a, /how-known/).

The data do not say it in one field. What can be said is put together from the Lean marks, from `conclusion: atlas` and the
works a value cites, and from `web/content/how-known.json`, which records by hand what a cited work or an item of ours says
about programs, and where. A value for which this is not enough is `not_recorded`; nothing is guessed."""

from __future__ import annotations

import json
import re
from collections.abc import Iterable, Iterator
from pathlib import Path
from typing import Any

RECORDS = Path(__file__).resolve().parent.parent / "web/content/how-known.json"

# in this order: where one place has the same group in several ways, the first of these counts
CLASSES = (
    "lean",
    "printed",
    "ours",
    "printed_program",
    "ours_from_program",
    "ours_program",
    "not_recorded",
)

# words in the text of an item of ours after which it needs a record: a program may stand behind the value, or may only
# have checked it or evaluated a formula
NAMES_A_PROGRAM = re.compile(
    r"\bprogram|\bcomputer|\bmachine|scripts/|\.py\b|\bdataset|/ext/|\bour (?:own )?computation|\bwe computed"
    r"|computed by us|computation (?:is|are) ours",
    re.IGNORECASE,
)


def records(path: Path = RECORDS) -> dict[str, Any]:
    doc: dict[str, Any] = json.loads(path.read_text(encoding="utf-8"))
    return doc


def item_text(item: dict[str, Any]) -> str:
    return " ".join(
        str(t or "")
        for t in (
            item.get("statement"),
            item.get("sketch"),
            (item.get("verification") or {}).get("note"),
        )
    )


def _behind(value: dict[str, Any]) -> list[str]:
    """The items a value comes from: its own, the one it was first carried from, the one a rule carried it from."""
    ids = (value["origin"]["id"], value.get("root"), value.get("via"))
    return list(dict.fromkeys(i for i in ids if i))


def _works(
    value: dict[str, Any],
    items: dict[str, dict[str, Any]],
    known: dict[str, Any],
) -> list[tuple[str, str]]:
    """(work, locator) of what a value rests on: its sources without those that only confirm or retell it, or that stand
    beside another work which has the same statement (`beside`)."""
    beside = {
        (c["ref"], c.get("locator", ""))
        for i in _behind(value)
        for c in items.get(i, {}).get("citations") or []
        if c.get("role") in ("confirmation", "exposition")
        or c["ref"] in known["beside"].get(i, {}).get("works", [])
    }
    pairs = [(s["ref"], s.get("locator", "")) for s in value["sources"]]
    return [p for p in pairs if p not in beside]


def _program(work: str, locator: str, works: dict[str, Any]) -> bool | None:
    """Whether the work rests on a program at this place; None: not recorded."""
    r = works.get(work)
    if r is None:
        return None
    return bool(r["program"]) and locator not in r.get("not_at", [])


def _ours(value: dict[str, Any], items: dict[str, dict[str, Any]]) -> list[str]:
    return [
        i
        for i in _behind(value)
        if items.get(i, {}).get("conclusion") == "atlas"
    ]


def _unsorted(
    item: str, items: dict[str, dict[str, Any]], known: dict[str, Any]
) -> bool:
    """An item of ours whose text names a program, and nobody has recorded whether its value needs it."""
    return item not in known["items"] and bool(
        NAMES_A_PROGRAM.search(item_text(items[item]))
    )


def class_of(
    value: dict[str, Any],
    items: dict[str, dict[str, Any]],
    known: dict[str, Any],
) -> str:
    if value.get("lean"):
        return "lean"
    ours = _ours(value, items)
    if any(known["items"].get(i, {}).get("program") for i in ours):
        return "ours_program"
    if any(_unsorted(i, items, known) for i in ours):
        return "not_recorded"
    uses = [
        _program(w, at, known["works"]) for w, at in _works(value, items, known)
    ]
    if any(uses):
        return "ours_from_program" if ours else "printed_program"
    if not uses or None in uses:
        return "not_recorded"
    return "ours" if ours else "printed"


def _shown(
    cell: dict[str, Any], header: dict[str, Any]
) -> Iterator[tuple[str, str, dict[str, Any]]]:
    for level in header["levels"]:
        for base in header["bases"]:
            s = (cell["shown"].get(level) or {}).get(base)
            if s:
                v = cell["values"][s["value"]]
                if v["status"] != "open_unknown":
                    yield level, base, v


def cell_class(
    cell: dict[str, Any],
    header: dict[str, Any],
    items: dict[str, dict[str, Any]],
    known: dict[str, Any],
) -> tuple[str, dict[str, Any]] | None:
    """The class of a cell and the value it is read from. The cell counts once, with its first value (levels and bases in
    the atlas's order, a whole group before a localized one); None: every value is an open one."""
    found = list(_shown(cell, header))
    if not found:
        return None
    level, base, v = min(found, key=lambda x: x[2]["localization"] is not None)
    same = [
        w
        for w in cell["values"]
        if (w["plain"], w["localization"], w["level"])
        == (v["plain"], v["localization"], level)
        and base in w["bases"]
        and w["status"] != "open_unknown"
    ]
    return min(
        ((class_of(w, items, known), w) for w in [v, *same]),
        key=lambda x: CLASSES.index(x[0]),
    )


def report(
    cells: Iterable[dict[str, Any]],
    atlases: list[dict[str, Any]],
    items: dict[str, dict[str, Any]],
    known: dict[str, Any],
) -> dict[str, Any]:
    """For the page: cells per atlas and class, and per work or item of ours how many cells its record decides;
    the examples of the records with the class that the data give them."""
    header = {a["id"]: a for a in atlases}
    counts = {a: dict.fromkeys(CLASSES, 0) for a in header}
    # what Lean checks: a group that is not 0, a group that is 0 (or a set with one element), or a localization only
    lean = {"nonzero": 0, "zero": 0, "localized": 0}
    open_cells = dict.fromkeys(header, 0)
    missing: dict[str, int] = {}
    programs: dict[str, int] = {}
    wanted = {(e["atlas"], e["cell"]) for e in known["examples"].values()}
    examples: dict[str, dict[str, Any]] = {}
    unsorted: set[str] = set()
    for c in cells:
        got = cell_class(c, header[c["atlas"]], items, known)
        if got is None:
            open_cells[c["atlas"]] += 1
            continue
        key, v = got
        counts[c["atlas"]][key] += 1
        if key == "lean":
            kind = "zero" if v.get("zero") else "nonzero"
            lean["localized" if v["localization"] else kind] += 1
        if (c["atlas"], c["id"]) in wanted:
            examples[f"{c['atlas']} {c['id']}"] = {
                "class": key,
                "group": c["group"],
                "tex": v["tex"],
                "url": c["url"],
            }
        unsorted.update(
            i for i in _ours(v, items) if _unsorted(i, items, known)
        )
        works = dict.fromkeys(_works(v, items, known))
        if key == "not_recorded":
            for w in {w for w, _ in works if w not in known["works"]}:
                missing[w] = missing.get(w, 0) + 1
        elif key in ("printed_program", "ours_from_program"):
            for w in {w for w, at in works if _program(w, at, known["works"])}:
                programs[w] = programs.get(w, 0) + 1
        elif key == "ours_program":
            for i in _behind(v):
                if known["items"].get(i, {}).get("program"):
                    programs[i] = programs.get(i, 0) + 1
    return {
        "counts": counts,
        "lean": lean,
        "open": open_cells,
        "missing": missing,
        "programs": programs,
        "examples": examples,
        "unsorted": sorted(unsorted),
    }
