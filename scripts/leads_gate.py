#!/usr/bin/env python3
"""The merge gate for the leads bot's pull requests (research/leads-pipeline.md §6), as CI runs it.

    # in the workflow leads-gate.yml (reads the event of $GITHUB_EVENT_PATH, compares with git)
    uv run python scripts/leads_gate.py
    # locally, against two refs
    uv run python scripts/leads_gate.py --base origin/main --head HEAD --bot spheres-leads-bot \
        --author spheres-leads-bot --branch leads/2026-W50 --labels leads,leads-approved

A PR that is not the bot's (another author, a fork, a branch outside `leads/`) passes. A bot PR passes
only if `leads.gate.check` finds nothing. Exit 0 pass, 1 fail, 2 usage.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from leads.daily import CONFIG, load_config  # noqa: E402
from leads.gate import check, is_bot_pr  # noqa: E402


def git(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        ["git", *args], capture_output=True, text=True, timeout=120
    )


def show(ref: str, path: str) -> str | None:
    p = git("show", f"{ref}:{path}")
    return p.stdout if p.returncode == 0 else None


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[0])
    ap.add_argument(
        "--event", type=Path, default=os.environ.get("GITHUB_EVENT_PATH")
    )
    ap.add_argument(
        "--bot", help="the bot's login (default: the configuration's)"
    )
    ap.add_argument("--base")
    ap.add_argument("--head")
    ap.add_argument("--author", default="")
    ap.add_argument("--branch", default="")
    ap.add_argument("--labels", default="")
    a = ap.parse_args(argv)
    bot = a.bot or str(load_config(CONFIG)["weekly"]["bot_login"])
    if a.base and a.head:
        base, head = a.base, a.head
        author, branch = a.author, a.branch
        head_repo = base_repo = "local"
        labels = [x for x in a.labels.split(",") if x]
    elif a.event:
        ev = json.loads(Path(a.event).read_text(encoding="utf-8"))
        pr = ev["pull_request"]
        base, head = pr["base"]["sha"], pr["head"]["sha"]
        author = str(pr["user"]["login"])
        branch = str(pr["head"]["ref"])
        head_repo = str((pr["head"].get("repo") or {}).get("full_name") or "")
        base_repo = str(pr["base"]["repo"]["full_name"])
        labels = [str(x["name"]) for x in pr.get("labels") or []]
    else:
        print("leads_gate: no event and no --base/--head", file=sys.stderr)
        return 2
    if not is_bot_pr(author, head_repo, base_repo, branch, bot):
        print(
            f"leads_gate: not a leads bot PR ({author}, {branch}): the gate does not apply"
        )
        return 0
    mb = git("merge-base", base, head)
    if mb.returncode:
        print(
            f"leads_gate: no merge base of {base} and {head}", file=sys.stderr
        )
        return 2
    start = mb.stdout.strip()
    names = git("diff", "--name-only", start, head).stdout.split()
    before = {n: show(start, n) for n in names}
    after = {n: show(head, n) for n in names}
    problems = check(before, after, labels)
    for p in problems:
        print(f"::error::leads gate: {p}")
    print(f"leads_gate: {len(names)} files, {len(problems)} problems")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
