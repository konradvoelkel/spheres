"""The daily run (A): load the atlas and the configuration, ask the sources, match, merge,
de-duplicate, check against the schema, write the day's file atomically (§3)."""

from __future__ import annotations

import datetime as dt
import json
import os
import re
import tempfile
from collections.abc import Callable, Mapping, Sequence
from dataclasses import replace
from pathlib import Path
from typing import Any

from atlas.loader import load_rt, to_plain
from jsonschema import Draft202012Validator
from literature.names import title_key
from ruamel.yaml import YAML

from . import sources
from .match import to_lead
from .model import (
    Candidate,
    Lead,
    Run,
    SourceRun,
    dedupe,
    merge,
    parse_file,
    serialize,
)
from .net import Fetcher
from .profile import Profile, build_profile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CONFIG = HERE / "config.yaml"
SCHEMA = ROOT / "schema" / "leads.schema.json"
_DAY_FILE = re.compile(r"^(\d{4}-\d{2}-\d{2})\.jsonl$")


class LeadsError(Exception):
    """A problem with the input or the configuration (exit 2, no file written)."""


def load_config(path: Path = CONFIG) -> dict[str, Any]:
    data = YAML(typ="safe").load(path.read_text(encoding="utf-8"))
    if not isinstance(data, dict) or "arxiv" not in data:
        raise LeadsError(f"{path}: not a leads configuration")
    return data


def load_profile(repo: Path, config: Mapping[str, Any]) -> Profile:
    """The profile from a checkout of the atlas (the publisher's clone on the server)."""
    try:
        plain = to_plain(load_rt(repo / "data" / "atlas.yaml"))
        lean_files = {
            str(p.relative_to(repo)): p.read_text(encoding="utf-8")
            for p in sorted((repo / "lean").glob("AtlasOfSpheres/**/*.lean"))
        }
        lakefile = (repo / "lean" / "lakefile.toml").read_text(encoding="utf-8")
    except (OSError, ValueError) as ex:
        raise LeadsError(f"cannot read the atlas at {repo}: {ex}") from None
    return build_profile(plain, config, lean_files, lakefile)


def day_files(out_dir: Path) -> list[tuple[str, Path]]:
    if not out_dir.is_dir():
        return []
    return sorted(
        (m.group(1), p)
        for p in out_dir.iterdir()
        if (m := _DAY_FILE.match(p.name))
    )


def seen_before(out_dir: Path, date: str) -> frozenset[str]:
    """Every lead key in the files of days before `date` (the day's own file is not read, so a
    rerun of a day writes the same file)."""
    keys: set[str] = set()
    for day, p in day_files(out_dir):
        if day < date:
            for line in p.read_text(encoding="utf-8").splitlines()[1:]:
                if line.strip():
                    keys.add(json.loads(line)["key"])
    return frozenset(keys)


def schema_errors(text: str, schema_path: Path = SCHEMA) -> list[str]:
    v = Draft202012Validator(
        json.loads(schema_path.read_text(encoding="utf-8"))
    )
    out = []
    for i, line in enumerate(text.splitlines(), 1):
        for e in v.iter_errors(json.loads(line)):
            out.append(f"line {i}: {'/'.join(map(str, e.path))}: {e.message}")
    return out


def run_day(
    date: str,
    fetcher: Fetcher,
    profile: Profile,
    config: Mapping[str, Any],
    seen: frozenset[str],
) -> tuple[Run, tuple[Lead, ...]]:
    """Ask the four sources in a fixed order, then match, merge, de-duplicate."""
    found: list[Candidate] = []
    runs: dict[str, SourceRun] = {}
    collectors: list[
        tuple[str, Callable[[], tuple[list[Candidate], SourceRun]]]
    ] = [
        ("arxiv", lambda: sources.collect_arxiv(fetcher, config, date)),
        (
            "openalex",
            lambda: sources.collect_openalex(fetcher, profile, config, date),
        ),
        (
            "mathlib",
            lambda: sources.collect_mathlib(fetcher, profile, config, date),
        ),
        ("tauceti", lambda: sources.collect_tauceti(fetcher, profile, date)),
    ]
    for name, collect in collectors:
        cands, sr = collect()
        found += cands
        runs[name] = sr
    leads = [
        lead
        for c in merge(found)
        if (lead := to_lead(c, profile, config)) is not None
    ]
    kept = dedupe(
        leads,
        replace(profile.known, seen_keys=seen),
        title_key,
        int(config["min_score"]),
    )
    return Run(date=date, sources=runs, leads=len(kept)), kept


def write_atomic(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(prefix=f".{path.name}.", dir=path.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(text)
            fh.flush()
            os.fsync(fh.fileno())
        os.chmod(tmp, 0o640)
        os.replace(tmp, path)
    except BaseException:
        Path(tmp).unlink(missing_ok=True)
        raise


def check_date(date: str, today: dt.date) -> str:
    try:
        d = dt.date.fromisoformat(date)
    except ValueError:
        raise LeadsError(f"--date {date!r} is not YYYY-MM-DD") from None
    if d > today:
        raise LeadsError(f"--date {date} is in the future")
    return d.isoformat()


def daily(
    date: str,
    out_dir: Path,
    fetcher: Fetcher,
    profile: Profile,
    config: Mapping[str, Any],
) -> tuple[Run, Sequence[Lead], Path]:
    run, leads = run_day(
        date, fetcher, profile, config, seen_before(out_dir, date)
    )
    text = serialize(run, leads)
    errors = schema_errors(text)
    if errors:  # a bug: the core produced something the documented format does not allow
        raise AssertionError(
            "leads file fails its schema: " + "; ".join(errors[:5])
        )
    path = out_dir / f"{date}.jsonl"
    write_atomic(path, text)
    return run, leads, path


def read_day(path: Path) -> tuple[Run, tuple[Lead, ...]]:
    return parse_file(path.read_text(encoding="utf-8"))
