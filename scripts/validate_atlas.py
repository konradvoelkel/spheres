#!/usr/bin/env python3
"""Validate data/atlas.yaml: JSON Schema, then referential, index, status, cell and Lean checks.

    uv run python scripts/validate_atlas.py data/atlas.yaml schema/atlas.schema.json [--format text|json|github] [--strict]

Exit 0 on pass, 1 on errors (or warnings with --strict), 2 on usage errors. Each finding names
file:line, a stable code (scripts/atlas/findings.py), the entry id and the field path.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))

from atlas.checks import check_all
from atlas.findings import Finding
from atlas.loader import format_path, line_of, load_rt, parse_plain
from jsonschema import Draft202012Validator
from jsonschema.exceptions import best_match
from jsonschema.validators import extend
from ruamel.yaml.error import MarkedYAMLError

# JSON Schema counts 3.0 as an integer; the programs that read the data do not.
Validator = extend(
    Draft202012Validator,
    type_checker=Draft202012Validator.TYPE_CHECKER.redefine(
        "integer", lambda _, x: isinstance(x, int) and not isinstance(x, bool)
    ),
)


def schema_findings(plain: object, schema: dict[str, Any]) -> list[Finding]:
    out = []
    v = Validator(schema)
    for err in sorted(
        v.iter_errors(plain), key=lambda e: list(map(str, e.absolute_path))
    ):
        e = best_match(err.context) if err.context else err
        path = tuple(err.absolute_path) or tuple(e.absolute_path)
        msg = e.message if len(e.message) <= 240 else e.message[:237] + "..."
        out.append(Finding("E001", msg, path))
    return out


def validate(
    yaml_path: Path, schema_path: Path
) -> tuple[list[Finding], Any, Any]:
    """The findings, the tree with the line numbers (None without a finding: nothing asks for a line then) and the
    plain data."""
    try:
        plain = parse_plain(Path(yaml_path).read_text(encoding="utf-8"))
    except MarkedYAMLError as ex:
        line = (ex.problem_mark.line + 1) if ex.problem_mark else 1
        return (
            [Finding("E002", f"{ex.problem or ex} (line {line})", ())],
            None,
            None,
        )
    schema = json.loads(Path(schema_path).read_text(encoding="utf-8"))
    found = schema_findings(plain, schema)
    if not found:
        found = check_all(plain)
    return found, load_rt(yaml_path) if found else None, plain


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("atlas", type=Path)
    ap.add_argument("schema", type=Path)
    ap.add_argument(
        "--format", choices=["text", "json", "github"], default="text"
    )
    ap.add_argument("--strict", action="store_true", help="warnings fail too")
    args = ap.parse_args(argv)
    for p in (args.atlas, args.schema):
        if not p.is_file():
            print(f"validate_atlas: no such file: {p}", file=sys.stderr)
            return 2
    found, rt, plain = validate(args.atlas, args.schema)
    rows = []
    for f in found:
        line = line_of(rt, f.path) if rt is not None else 1
        where = format_path(plain, f.path) if plain is not None else ""
        rows.append(
            {
                "file": str(args.atlas),
                "line": line,
                "code": f.code,
                "severity": f.severity,
                "path": where,
                "message": f.message,
            }
        )
    rows.sort(key=lambda r: (r["line"], r["code"]))
    if args.format == "json":
        print(json.dumps(rows, indent=2, ensure_ascii=False))
    else:
        for r in rows:
            if args.format == "github":
                kind = "error" if r["severity"] == "error" else "warning"
                print(
                    f"::{kind} file={r['file']},line={r['line']}::{r['code']} {r['path']}: {r['message']}"
                )
            else:
                print(
                    f"{r['file']}:{r['line']}: {r['code']} {r['path']}: {r['message']}"
                )
    errors = sum(r["severity"] == "error" for r in rows)
    warnings = len(rows) - errors
    if args.format != "json":
        print(
            f"validate_atlas: {errors} error(s), {warnings} warning(s)",
            file=sys.stderr,
        )
    return 1 if errors or (args.strict and warnings) else 0


if __name__ == "__main__":
    sys.exit(main())
