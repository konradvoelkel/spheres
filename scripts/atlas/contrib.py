"""Apply a contribution to data/atlas.yaml (SPEC §14.2).

A contribution is a YAML document

    changes:
      - action: add          # add | replace
        collection: entries  # entries | families | tables | rules | map_rules | references | problems | errata | efforts
        item: {...}          # the whole item, as it would stand in data/atlas.yaml

`add` refuses an id that exists, `replace` one that does not. Entries are inserted at their
canonical position; everything is reformatted canonically and validated before anything is
returned. The moderation page uses this on a copy (dry run); the publisher writes the result.
"""

from __future__ import annotations

import io
import json
import tempfile
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

import deal
from ruamel.yaml.comments import CommentedMap, CommentedSeq
from ruamel.yaml.error import YAMLError

from .loader import parse_plain, yaml_rt

COLLECTIONS = (
    "entries",
    "families",
    "tables",
    "rules",
    "map_rules",
    "references",
    "problems",
    "errata",
    "efforts",
)
ACTIONS = ("add", "replace")
MAX_CHANGES = 20
# Lean source in the data is compiled by the Lean build, and Lean can run code at build time, so
# no contribution may add or change it: the maintainers write Lean statements (SPEC §14.2).
LEAN_CODE_FIELDS = ("statement",)


class ContributionError(ValueError):
    pass


@dataclass
class Result:
    text: str
    applied: list[tuple[str, str, str]] = field(
        default_factory=list
    )  # (action, collection, id)
    findings: list[dict[str, Any]] = field(
        default_factory=list
    )  # validator findings on the result

    @property
    def errors(self) -> list[dict[str, Any]]:
        return [f for f in self.findings if f["severity"] == "error"]

    @property
    def ok(self) -> bool:
        return not self.errors


def _entry_key(doc: CommentedMap, e: Any) -> tuple[Any, ...]:
    atlases = [a.get("id") for a in doc.get("atlases") or []]
    t, s = dict(e.get("target") or {}), dict(e.get("source") or {})
    return (
        atlases.index(e["atlas"]) if e.get("atlas") in atlases else 99,
        tuple(sorted(t.items())),
        tuple(sorted(s.items())),
        str((e.get("base") or {}).get("id")),
        str(e.get("id")),
    )


def parse(contribution_text: str) -> list[dict[str, Any]]:
    y = yaml_rt()
    try:
        doc = y.load(contribution_text)
    except YAMLError as ex:
        raise ContributionError(
            f"the contribution is not valid YAML: {ex}"
        ) from None
    if (
        not isinstance(doc, dict)
        or not isinstance(doc.get("changes"), list)
        or not doc["changes"]
    ):
        raise ContributionError(
            "the contribution needs a non-empty list `changes`"
        )
    if len(doc["changes"]) > MAX_CHANGES:
        raise ContributionError(
            f"at most {MAX_CHANGES} changes per contribution"
        )
    out = []
    for i, ch in enumerate(doc["changes"]):
        if not isinstance(ch, dict):
            raise ContributionError(f"changes[{i}] is not a mapping")
        if ch.get("action") not in ACTIONS:
            raise ContributionError(
                f"changes[{i}].action must be one of {ACTIONS}"
            )
        if ch.get("collection") not in COLLECTIONS:
            raise ContributionError(
                f"changes[{i}].collection must be one of {COLLECTIONS}"
            )
        item = ch.get("item")
        if not isinstance(item, CommentedMap) or not isinstance(
            item.get("id"), str
        ):
            raise ContributionError(
                f"changes[{i}].item must be a mapping with a string `id`"
            )
        out.append(ch)
    return out


def verified_items(contribution_text: str) -> list[tuple[str, str]]:
    """Items the contribution would mark above `unverified`, as (id, level). Accepting those needs
    the moderator's statement that the cited statements were read (CLAUDE.md, the one rule)."""
    out = []
    for ch in parse(contribution_text):
        v = ch["item"].get("verification")
        lvl = v.get("level") if isinstance(v, dict) else None
        if lvl and lvl != "unverified":
            out.append((str(ch["item"]["id"]), str(lvl)))
    return out


def _untouched_keep_values(atlas_text: str, result: Result) -> bool:
    """Items the contribution does not name are the same after applying it."""
    before = parse_plain(atlas_text)
    after = parse_plain(result.text)
    named = {(coll, iid) for _, coll, iid in result.applied}
    for coll in COLLECTIONS:
        old = {
            x["id"]: x
            for x in before.get(coll) or []
            if isinstance(x, dict) and "id" in x
        }
        new = {
            x["id"]: x
            for x in after.get(coll) or []
            if isinstance(x, dict) and "id" in x
        }
        for iid, item in old.items():
            if (coll, iid) not in named and new.get(iid) != item:
                return False
    return True


@deal.raises(ContributionError)
@deal.ensure(
    lambda atlas_text, contribution_text, schema_path, result: (
        _untouched_keep_values(atlas_text, result)
    )
)
def apply(atlas_text: str, contribution_text: str, schema_path: Path) -> Result:
    """Apply, reformat and validate. Never raises for validation findings; raises ContributionError
    for a malformed contribution or an add/replace that cannot apply."""
    from fmt_atlas import (  # scripts/ is on sys.path for every caller
        canonical,
        order_problems,
    )
    from validate_atlas import validate

    changes = parse(contribution_text)
    y = yaml_rt()
    doc = y.load(atlas_text)
    applied = []
    for i, ch in enumerate(changes):
        coll = ch["collection"]
        seq = doc.get(coll)
        if seq is None:
            seq = CommentedSeq()
            doc[coll] = seq
        item = ch["item"]
        idx = next(
            (
                j
                for j, x in enumerate(seq)
                if isinstance(x, dict) and x.get("id") == item["id"]
            ),
            None,
        )
        seq_old = seq[idx] if idx is not None else None
        if ch["action"] == "add":
            if idx is not None:
                raise ContributionError(
                    f"changes[{i}]: {coll} already has id {item['id']!r}; use action: replace"
                )
            pos = len(seq)
            if coll == "entries":
                key = _entry_key(doc, item)
                pos = next(
                    (j for j, x in enumerate(seq) if _entry_key(doc, x) > key),
                    len(seq),
                )
            seq.insert(pos, item)
        else:
            if idx is None:
                raise ContributionError(
                    f"changes[{i}]: {coll} has no id {item['id']!r}; use action: add"
                )
            seq[idx] = item
        old_lean = (
            (seq_old.get("lean") or {}) if isinstance(seq_old, dict) else {}
        )
        new_lean = item.get("lean") or {}
        for name in LEAN_CODE_FIELDS:
            if isinstance(new_lean, dict) and new_lean.get(name) != (
                old_lean.get(name) if isinstance(old_lean, dict) else None
            ):
                raise ContributionError(
                    f"changes[{i}]: `lean.{name}` is Lean source; contributions "
                    "cannot add or change it"
                )
        applied.append((ch["action"], coll, item["id"]))
    doc = canonical(doc)
    problems = order_problems(doc)
    if problems:
        raise ContributionError("; ".join(problems))
    buf = io.StringIO()
    y.dump(doc, buf)
    text = buf.getvalue()
    with tempfile.TemporaryDirectory() as tmp:
        f = Path(tmp) / "atlas.yaml"
        f.write_text(text, encoding="utf-8")
        found, rt, plain = validate(f, schema_path)
        from .loader import format_path, line_of

        findings = [
            {
                "code": x.code,
                "severity": x.severity,
                "message": x.message,
                "path": format_path(plain, x.path) if plain is not None else "",
                "line": line_of(rt, x.path) if rt is not None else 1,
            }
            for x in found
        ]
    return Result(text=text, applied=applied, findings=findings)


def to_json(result: Result) -> str:
    return json.dumps(
        {
            "ok": result.ok,
            "applied": result.applied,
            "findings": result.findings,
        },
        ensure_ascii=False,
    )
