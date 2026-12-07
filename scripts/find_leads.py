#!/usr/bin/env python3
"""Daily leads for the Atlas of Spheres (research/leads-pipeline.md §3). No AI.

    uv run python scripts/find_leads.py [--date YYYY-MM-DD] --out DIR [--repo CHECKOUT]
                                        [--replay FIXTURES | --record DIR]

Asks arXiv, OpenAlex and GitHub (mathlib, TauCeti) politely, matches against the atlas, and writes
DIR/YYYY-MM-DD.jsonl (schema/leads.schema.json). Exit 0: every source answered; 1: some source failed
(the file is written, its run record says which); 2: usage or input error (no file).
"""

from __future__ import annotations

import argparse
import datetime as dt
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from leads.daily import (  # noqa: E402
    CONFIG,
    LeadsError,
    check_date,
    daily,
    load_config,
    load_profile,
)
from leads.net import Fetcher, PoliteFetcher, RecordingFetcher, ReplayFetcher  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[1])
    ap.add_argument(
        "--date", default=dt.datetime.now(dt.UTC).date().isoformat()
    )
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--repo", type=Path, default=ROOT)
    ap.add_argument("--config", type=Path, default=CONFIG)
    g = ap.add_mutually_exclusive_group()
    g.add_argument(
        "--replay", type=Path, help="answer from recorded files (no network)"
    )
    g.add_argument(
        "--record", type=Path, help="keep every answer here (live network)"
    )
    args = ap.parse_args(argv)
    try:
        date = check_date(args.date, dt.datetime.now(dt.UTC).date())
        config = load_config(args.config)
        profile = load_profile(args.repo, config)
    except LeadsError as ex:
        print(f"find_leads: {ex}", file=sys.stderr)
        return 2
    fetcher: Fetcher
    if args.replay:
        fetcher = ReplayFetcher(args.replay)
    elif args.record:
        fetcher = RecordingFetcher(PoliteFetcher(), args.record)
    else:
        fetcher = PoliteFetcher()
    run, leads, path = daily(date, args.out, fetcher, profile, config)
    for name, sr in sorted(run.sources.items()):
        state = "ok" if sr.ok else f"FAILED: {sr.error}"
        print(
            f"find_leads: {name}: {sr.requests} requests, {sr.items} items, {state}"
        )
    print(f"find_leads: {len(leads)} leads -> {path}")
    return 0 if run.ok else 1


if __name__ == "__main__":
    sys.exit(main())
