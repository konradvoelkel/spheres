#!/usr/bin/env python3
"""The weekly leads run (research/leads-pipeline.md §4-§5): triage, drafts, PR, review.

    # dry run: a copy of the repository, a fake Claude, a fake GitHub; nothing leaves the machine
    uv run python scripts/leads_pr.py run --dry-run --leads DIR --out DIR [--today YYYY-MM-DD]
                                          [--replay FIXTURES]

    # on the server (unit spheres-leads-pr; real Claude costs money: Konrad's word first)
    leads_pr.py run --leads /var/lib/spheres-leads --out /var/lib/spheres-leads-pr/runs \
        --clone /var/lib/spheres-leads-pr/repo --ledger /var/lib/spheres-ledger/ledger.db \
        --claude real --github real

The Anthropic key and the GitHub token are read from files (systemd credentials `leads-anthropic`
and `leads-github-token` in $CREDENTIALS_DIRECTORY, or --anthropic-key / --github-token), never from
argv or the environment, and never printed. Exit 0: done (whatever the verdict); 1: failed; 2: usage.
"""

from __future__ import annotations

import argparse
import datetime as dt
import os
import shutil
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
sys.path.insert(1, str(ROOT))

from leads.claude import Budget, anthropic_client  # noqa: E402
from leads.daily import CONFIG, LeadsError, load_config  # noqa: E402
from leads.fake import FakeClaude  # noqa: E402
from leads.github import Clone, FakeHub, Hub, HubError, RealHub  # noqa: E402
from leads.net import Fetcher, PoliteFetcher, ReplayFetcher  # noqa: E402
from leads.runner import Env, run  # noqa: E402
from leads.weekly import WeeklyError  # noqa: E402

from service.drafting import DAILY_CAP  # noqa: E402
from service.store import Ledger  # noqa: E402

# what a dry run copies of the repository (the files the run reads or writes)
TREE = (
    "data/atlas.yaml",
    "schema/atlas.schema.json",
    "web/content/conventions.md",
    "STATUS.md",
    "docs/VERIFICATION.md",
    "lean",
)
FAILED = {"failed", "gate-failed"}


def copy_tree(src: Path, dst: Path) -> None:
    if dst.exists():
        shutil.rmtree(dst)
    for rel in TREE:
        s, d = src / rel, dst / rel
        d.parent.mkdir(parents=True, exist_ok=True)
        if s.is_dir():
            shutil.copytree(
                s, d, ignore=shutil.ignore_patterns(".lake", "build", "*.olean")
            )
        elif s.exists():
            shutil.copy2(s, d)


def credential(name: str, explicit: Path | None) -> Path:
    if explicit is not None:
        return explicit
    cred = os.environ.get("CREDENTIALS_DIRECTORY")
    if cred and (Path(cred) / name).is_file():
        return Path(cred) / name
    raise LeadsError(
        f"no credential {name!r} (systemd LoadCredential or --{name.split('-', 1)[1]})"
    )


def arguments() -> argparse.ArgumentParser:
    ap = argparse.ArgumentParser(description=(__doc__ or "").splitlines()[1])
    ap.add_argument("command", choices=["run"])
    ap.add_argument(
        "--today", default=dt.datetime.now(dt.UTC).date().isoformat()
    )
    ap.add_argument("--leads", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--config", type=Path, default=CONFIG)
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument(
        "--repo", type=Path, default=ROOT, help="dry run: the checkout to copy"
    )
    ap.add_argument("--clone", type=Path, help="the bot's clone (real runs)")
    ap.add_argument(
        "--ledger",
        type=Path,
        help="the project's cost ledger, ledger.db (real runs; a dry run uses its own)",
    )
    ap.add_argument("--cap", type=float, default=DAILY_CAP)
    ap.add_argument("--claude", choices=["fake", "real"], default="fake")
    ap.add_argument("--github", choices=["dry", "real"], default="dry")
    ap.add_argument("--anthropic-key", type=Path)
    ap.add_argument("--github-token", type=Path)
    ap.add_argument(
        "--replay", type=Path, help="answer HTTP (the PDFs) from recorded files"
    )
    return ap


def refuse_contradictions(a: argparse.Namespace) -> None:
    if a.dry_run and a.github == "real":
        raise LeadsError("--dry-run never writes to GitHub")
    if a.github == "real" and a.clone is None:
        raise LeadsError("--github real needs --clone")
    if not a.dry_run and a.ledger is None:
        raise LeadsError("a real run books in the project's ledger: --ledger")


def claude(a: argparse.Namespace) -> Any:
    """What makes a client: the fake one, or the real one with its key."""
    if a.claude == "fake":
        return FakeClaude
    return anthropic_client(credential("leads-anthropic", a.anthropic_key))


def github(
    a: argparse.Namespace, weekly: dict[str, Any]
) -> tuple[Hub, Clone | None, Path]:
    """The hub, the bot's clone (real runs) and the checkout the run works in."""
    if a.github == "dry":
        copy_tree(a.repo, a.out / "tree")
        return FakeHub(), None, a.out / "tree"
    token_file = credential("leads-github-token", a.github_token)
    token = token_file.read_text(encoding="utf-8").strip()
    repository = str(weekly["repository"])
    hub = RealHub(repository, token, bot_login=str(weekly["bot_login"]))
    return hub, Clone(a.clone, repository, token), a.clone


def main(argv: list[str] | None = None) -> int:
    a = arguments().parse_args(argv)
    try:
        today = dt.date.fromisoformat(a.today)
        config = load_config(a.config)
        weekly = config["weekly"]
        refuse_contradictions(a)
        client_factory = claude(a)
        hub, clone, root = github(a, weekly)
        a.out.mkdir(parents=True, exist_ok=True)
        ledger = Ledger(a.out / "ledger.db" if a.dry_run else a.ledger)
    except (LeadsError, ValueError, OSError) as ex:
        print(f"leads_pr: {ex}", file=sys.stderr)
        return 2
    fetcher: Fetcher = ReplayFetcher(a.replay) if a.replay else PoliteFetcher()
    env = Env(
        root=root,
        leads_dir=a.leads,
        out_dir=a.out,
        today=today,
        config=config,
        client_factory=client_factory,
        budget=Budget(ledger, a.cap, float(weekly["budget_per_run"])),
        fetcher=fetcher,
        hub=hub,
        clone=clone,
    )
    try:
        report = run(env)
    except (HubError, WeeklyError) as ex:
        report = env.finish("failed", reason=str(ex)[:500])
    if isinstance(hub, FakeHub):
        env.finish(report["status"], github=hub.actions)
    print(
        f"leads_pr: {report['status']}"
        + (f", PR #{report['pr']}" if "pr" in report else "")
        + (f", approved={report['approved']}" if "approved" in report else "")
        + f", spent ${report['spent']:.2f} -> {a.out / 'report.json'}"
    )
    return 1 if report["status"] in FAILED else 0


if __name__ == "__main__":
    sys.exit(main())
