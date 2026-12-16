"""The merge gate for the leads bot's pull requests (research/leads-pipeline.md §6): what CI refuses
whatever the reviewer said. Pure: it compares the changed files before and after (path -> text, None
for a file that does not exist on that side) and the PR's labels. `scripts/leads_gate.py` feeds it
from git in CI; the weekly run feeds it from its working tree before pushing.

The other required checks (`data-and-site`, `lean`: validator --strict, status numbers, Lean stub
sync, tests, site build, lake build) run for every PR anyway; this gate adds what only a bot PR needs.
"""

from __future__ import annotations

import difflib
import re
from collections.abc import Iterable, Iterator, Mapping
from typing import Any

import deal
from atlas.contrib import COLLECTIONS
from atlas.domain import LEVELS
from atlas.lean import proofs_in
from atlas.loader import to_plain, yaml_rt
from ruamel.yaml.error import YAMLError

ATLAS = "data/atlas.yaml"
VERIFICATION = "docs/VERIFICATION.md"
STATUS = "STATUS.md"
STATUS_BEGIN = "<!-- status-numbers:begin -->"
STATUS_END = "<!-- status-numbers:end -->"
_LEAN = re.compile(
    r"^lean/AtlasOfSpheres(\.lean|/Maps\.lean"
    r"|/[A-Z][A-Za-z0-9]*/(Entries|Tables|Families|Rules)\.lean"
    r"|/Unstable/[A-Za-z0-9_]+\.lean)$"
)
MAX_ITEMS = 20
MAX_ATLAS_LINES = 800
MAX_VERIFICATION_LINES = 200
APPROVED, NEEDS_HUMAN = "leads-approved", "needs-human"
DEFAULT_PROOF = "  sorry"


def allowed_path(path: str) -> bool:
    return path in (ATLAS, VERIFICATION, STATUS) or bool(_LEAN.match(path))


def is_bot_pr(
    author: str, head_repo: str, base_repo: str, branch: str, bot_login: str
) -> bool:
    """A PR the gate applies to: by the bot, from this repository, on a `leads/` branch. Every other
    PR passes the gate (it merges only by a human anyway)."""
    return (
        author == bot_login
        and head_repo == base_repo
        and branch.startswith("leads/")
    )


def _items(text: str | None) -> dict[tuple[str, str], Any]:
    if text is None:
        return {}
    plain = to_plain(yaml_rt().load(text))
    return {
        (coll, str(x["id"])): x
        for coll in COLLECTIONS
        for x in plain.get(coll) or []
        if isinstance(x, dict) and "id" in x
    }


def _level(item: Any) -> str:
    v = item.get("verification") if isinstance(item, dict) else None
    return str(v.get("level")) if isinstance(v, dict) else "unverified"


def _statement(item: Any) -> Any:
    lean = item.get("lean") if isinstance(item, dict) else None
    return lean.get("statement") if isinstance(lean, dict) else None


def _changed_lines(a: str, b: str) -> int:
    return sum(
        1
        for line in difflib.unified_diff(
            a.splitlines(), b.splitlines(), lineterm="", n=0
        )
        if line[:1] in "+-" and not line.startswith(("+++", "---"))
    )


def _status_outside(text: str) -> str:
    head, _, rest = text.partition(STATUS_BEGIN)
    _, _, tail = rest.partition(STATUS_END)
    return head + tail


def check_atlas(before: str, after: str, appended_log: str) -> list[str]:
    out: list[str] = []
    try:
        old, new = _items(before), _items(after)
    except YAMLError as ex:
        return [f"{ATLAS}: does not parse: {ex}"[:300]]
    removed = sorted(k for k in old if k not in new)
    if removed:
        out.append(
            "items removed: " + ", ".join(f"{c}/{i}" for c, i in removed[:10])
        )
    touched = sorted(k for k in new if old.get(k) != new[k])
    if len(touched) > MAX_ITEMS:
        out.append(
            f"{len(touched)} items added or changed (at most {MAX_ITEMS})"
        )
    n = _changed_lines(before, after)
    if n > MAX_ATLAS_LINES:
        out.append(f"{ATLAS}: {n} changed lines (at most {MAX_ATLAS_LINES})")
    for k in touched:
        item, was = new[k], old.get(k)
        name = f"{k[0]}/{k[1]}"
        if _statement(item) != _statement(was):
            out.append(f"{name}: lean.statement added or changed")
        lvl = _level(item)
        if lvl not in LEVELS:
            out.append(f"{name}: level {lvl!r} is not a level of the atlas")
        if (
            lvl == "citation_checked"
            and (was is None or _level(was) != "citation_checked")
            and f"`{k[1]}`" not in appended_log
        ):
            out.append(
                f"{name}: newly citation_checked but not named in the lines added to {VERIFICATION}"
            )
    return out


def check_lean(path: str, before: str | None, after: str | None) -> list[str]:
    """Human-owned proofs stay as they are; a new block starts with the generator's `sorry`. (The
    text outside the blocks is the generator's: `sync_lean_stubs.py --check` in CI.)"""
    if after is None:
        return [f"{path}: deleted"]
    old, new = proofs_in(before or ""), proofs_in(after)
    out = [f"{path}: block {k} removed" for k in sorted(set(old) - set(new))]
    out += [
        f"{path}: the human-owned proof of {k} changed"
        for k in sorted(set(old) & set(new))
        if old[k] != new[k]
    ]
    out += [
        f"{path}: new block {k} does not start with `sorry`"
        for k in sorted(set(new) - set(old))
        if new[k] != DEFAULT_PROOF
    ]
    return out


def _check_verification(
    before: str, after: str | None
) -> tuple[list[str], str]:
    """Problems of the log of checks, and the text that the PR appends to it."""
    if after is None or not after.startswith(before):
        return [f"{VERIFICATION}: lines changed or removed (append only)"], ""
    appended = after[len(before) :]
    n = appended.count("\n")
    if n <= MAX_VERIFICATION_LINES:
        return [], appended
    return [
        f"{VERIFICATION}: {n} lines added (at most {MAX_VERIFICATION_LINES})"
    ], appended


def _check_labels(labels: set[str]) -> Iterator[str]:
    if APPROVED not in labels:
        yield f"label {APPROVED} missing (the reviewer has not approved)"
    if NEEDS_HUMAN in labels:
        yield f"label {NEEDS_HUMAN} present"


@deal.ensure(
    lambda before, after, labels, result: all(
        isinstance(x, str) for x in result
    )
)
def check(
    before: Mapping[str, str | None],
    after: Mapping[str, str | None],
    labels: Iterable[str] | None,
) -> list[str]:
    """Problems of a bot PR; [] means it passes. `before`/`after` hold the changed paths only.
    `labels=None` skips the label rule (the weekly run's own check before it pushes)."""
    paths = sorted(set(before) | set(after))
    out = [
        f"{p}: not a path the bot may change"
        for p in paths
        if not allowed_path(p)
    ]
    appended = ""
    if VERIFICATION in paths:
        problems, appended = _check_verification(
            before.get(VERIFICATION) or "", after.get(VERIFICATION)
        )
        out += problems
    if STATUS in paths:
        sb, sa = before.get(STATUS), after.get(STATUS)
        if (
            sa is None
            or sb is None
            or _status_outside(sa) != _status_outside(sb)
        ):
            out.append(f"{STATUS}: changed outside the status-numbers block")
    if ATLAS in paths:
        b, a = before.get(ATLAS), after.get(ATLAS)
        if a is None or b is None:
            out.append(f"{ATLAS}: created or deleted")
        else:
            out += check_atlas(b, a, appended)
    for p in paths:
        if _LEAN.match(p):
            out += check_lean(p, before.get(p), after.get(p))
    if labels is not None:
        out += _check_labels(set(labels))
    return out
