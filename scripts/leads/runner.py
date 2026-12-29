"""The weekly run (research/leads-pipeline.md §4.5, §5): idempotent, started daily by a timer.

1. An open bot PR still `leads-pending` → review it (C) and stop.
2. Else, if this ISO week has no bot PR yet and today is on or after the configured weekday → draft
   (B), push a branch, open the PR, review it (C).
3. Else nothing.

Everything that talks to the outside comes in through `Env`: the Claude client, the ledger, the
fetcher, GitHub, the clone. A dry run passes the fakes and a copy of the repository; nothing leaves.
"""

from __future__ import annotations

import datetime as dt
import json
from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from atlas import contrib

from . import gate
from .claude import OPUS, SONNET, Budget, OverBudget
from .github import (
    APPROVED,
    LEADS,
    NEEDS_HUMAN,
    PENDING,
    PR,
    Clone,
    Hub,
    HubError,
    manifest_of,
)
from .net import Fetcher, FetchError
from .review import Verdict, decide, review, review_text
from .weekly import (
    ATLAS,
    Decision,
    Paper,
    Pdf,
    Refused,
    Week,
    WeeklyError,
    apply_papers,
    changes_between,
    draft,
    enforce,
    fetch_pdf,
    iso_week,
    load_context,
    load_week,
    log_entry,
    safe,
    split_draft,
    to_read,
    tracked_files,
    triage,
    write_tree,
)

BY = f"{SONNET} (leads pipeline)"


@dataclass
class Env:
    root: Path  # the working tree: the bot's clone, or a copy in a dry run
    leads_dir: Path
    out_dir: Path  # this run's report and PR body (not in the repository)
    today: dt.date
    config: Mapping[str, Any]
    client_factory: Callable[[], Any]
    budget: Budget
    fetcher: Fetcher
    hub: Hub
    clone: Clone | None = None  # None: nothing is committed or pushed
    report: dict[str, Any] = field(default_factory=dict)
    _client: Any = None

    @property
    def client(self) -> Any:
        if self._client is None:
            self._client = self.client_factory()
        return self._client

    def finish(self, status: str, **kw: Any) -> dict[str, Any]:
        self.report.update(
            {
                "status": status,
                "date": self.today.isoformat(),
                "spent": round(self.budget.spent, 4),
                "calls": self.budget.calls,
                **kw,
            }
        )
        self.out_dir.mkdir(parents=True, exist_ok=True)
        (self.out_dir / "report.json").write_text(
            json.dumps(self.report, ensure_ascii=False, indent=1, default=str)
            + "\n",
            encoding="utf-8",
        )
        return self.report


def run(env: Env) -> dict[str, Any]:
    prs = env.hub.bot_prs()
    pending = [
        p
        for p in prs
        if p.state == "open" and PENDING in p.labels and p.verdict is None
    ]
    if pending:
        return review_existing(env, pending[0])
    week = iso_week(env.today)
    branch = f"leads/{week}"
    if any(p.branch == branch for p in prs):
        return env.finish("done-this-week", week=week)
    if env.today.isoweekday() < int(env.config["weekly"]["weekday"]):
        return env.finish("not-yet", week=week)
    return draft_and_review(env, week, branch)


# ---- B -----------------------------------------------------------------------------------------


def _draft_papers(
    env: Env, wk: Week, ids: Sequence[str]
) -> tuple[list[Paper], list[Pdf]]:
    ctx = load_context(env.root)
    by_key = {x.key: x for x in wk.papers}
    papers, pdfs = [], []
    today = env.today.isoformat()
    for aid in ids:
        lead = by_key[f"arxiv:{aid}"]
        p = Paper(lead.key, aid, lead.title)
        papers.append(p)
        try:
            pdf = fetch_pdf(env.fetcher, aid)
        except Refused:
            # the pull request is public and does not say why; the report does
            p.status, p.reason = "skipped", "not read here"
            env.report["refused"].append(lead.key)
            continue
        except (FetchError, WeeklyError) as ex:
            p.status, p.reason = "skipped", safe(f"PDF: {ex}", 300)
            continue
        p.sha256 = pdf.sha256
        try:
            ans = draft(env.budget, env.client, lead, pdf, ctx, today)
        except OverBudget as ex:
            p.status, p.reason = "skipped", safe(str(ex), 300)
            break
        if ans.refused:
            p.status, p.reason = "skipped", "the model refused"
            continue
        if not ans.complete:
            p.status, p.reason = (
                "skipped",
                f"answer incomplete ({ans.stop_reason})",
            )
            continue
        y, rows, notes = split_draft(ans.text)
        p.notes = safe(notes, 1500)
        if not y:
            p.status, p.reason = "nothing", "no change proposed"
            continue
        try:
            enf = enforce(y, rows, aid, ctx.plain, today, BY)
        except contrib.ContributionError as ex:
            p.status, p.reason = "dropped", safe(f"malformed: {ex}", 300)
            continue
        p.contribution, p.lowered, p.checked, p.rows = (
            enf.text,
            enf.lowered,
            enf.checked,
            enf.rows,
        )
        pdfs.append(pdf)
    return papers, pdfs


def manifest(
    env: Env, wk: Week, decisions: Sequence[Decision], papers: Sequence[Paper]
) -> dict[str, Any]:
    return {
        "week": wk.label,
        "date": env.today.isoformat(),
        "models": {"draft": SONNET, "review": OPUS},
        "leads": [x.key for x in wk.papers],
        "missing_days": list(wk.missing),
        "triage": [
            {"key": d.key, "decision": d.decision, "reason": d.reason}
            for d in decisions
        ],
        "papers": [p.as_json() for p in papers],
        "lean": [
            {"key": x.key, "title": safe(x.title, 200), "score": x.score}
            for x in wk.lean
        ],
        "spent_before_review": round(env.budget.spent, 4),
    }


def pr_body(m: Mapping[str, Any], papers: Sequence[Paper]) -> str:
    n = sum(len(p.applied) for p in papers)
    lines = [
        (
            f"Leads {m['week']}: {n} changes from {sum(p.status == 'applied' for p in papers)} papers, "
            "drafted by the weekly leads pipeline (`research/leads-pipeline.md`). The review follows as a "
            "comment; the gate (`leads-gate`) and the usual checks decide the merge."
        ),
        "",
        "### Papers",
        "",
        "| arXiv | status | changes | lowered to unverified | note |",
        "|---|---|---|---|---|",
    ]
    lines += [
        f"| {p.arxiv} | {p.status} | "
        + (", ".join(f"{a} {c}/`{i}`" for a, c, i in p.applied) or "-")
        + f" | {len(p.lowered)} | {safe(p.reason or p.notes, 300)} |"
        for p in papers
    ]
    lines += ["", "### Triage", ""]
    lines += [
        f"- {t['key']}: **{t['decision']}**: {safe(t['reason'], 300)}"
        for t in m["triage"]
    ]
    if m["lean"]:
        lines += ["", "### Lean: what could be downstreamed", ""]
        lines += [
            f"- {x['key']} ({x['score']}): {x['title']}" for x in m["lean"]
        ]
    if m["missing_days"]:
        lines += [
            "",
            "Days without a leads file: " + ", ".join(m["missing_days"]),
        ]
    lines += ["", f"Spent before the review: ${m['spent_before_review']:.2f}."]
    lines += [
        "",
        "```json manifest",
        json.dumps(m, ensure_ascii=False, indent=1),
        "```",
        "",
    ]
    return "\n".join(lines)


def draft_and_review(env: Env, week: str, branch: str) -> dict[str, Any]:
    if env.clone is not None:
        env.clone.start(branch)
    wk = load_week(env.leads_dir, env.today, env.config)
    env.report.update(
        {
            "week": week,
            "leads": len(wk.papers),
            "missing_days": list(wk.missing),
            "refused": list(wk.refused),
        }
    )
    if not wk.papers:
        return env.finish("no-leads")
    try:
        decisions, _ = triage(
            env.budget, env.client, wk, load_context(env.root)
        )
    except OverBudget as ex:
        return env.finish("over-budget", reason=str(ex))
    except WeeklyError as ex:
        return env.finish("failed", reason=str(ex))
    ids = to_read(decisions, int(env.config["weekly"]["max_papers"]))
    env.report["triage"] = [d.__dict__ for d in decisions]
    papers, pdfs = _draft_papers(env, wk, ids)
    base = tracked_files(env.root)
    atlas_text = apply_papers(
        base[ATLAS], papers, env.root / "schema/atlas.schema.json"
    )
    env.report["papers"] = [p.as_json() for p in papers]
    if not any(p.status == "applied" for p in papers):
        return env.finish("no-changes")
    log = log_entry(papers, week, env.today.isoformat(), BY)
    try:
        changed = write_tree(env.root, atlas_text, log)
    except WeeklyError as ex:
        return env.finish("failed", reason=str(ex))
    before, after = changes_between(base, tracked_files(env.root))
    problems = gate.check(before, after, None)
    if problems:
        return env.finish("gate-failed", problems=problems, changed=changed)
    m = manifest(env, wk, decisions, papers)
    body = pr_body(m, papers)
    env.out_dir.mkdir(parents=True, exist_ok=True)
    (env.out_dir / "pr-body.md").write_text(body, encoding="utf-8")
    n = sum(len(p.applied) for p in papers)
    title = f"Leads {week}: {n} changes from {sum(p.status == 'applied' for p in papers)} papers"
    if env.clone is not None:
        env.clone.commit_and_push(branch, changed, title)
    pr = env.hub.open_pr(branch, title, body)
    env.hub.add_labels(pr.number, [LEADS, PENDING])
    used = [
        pdf
        for pdf in pdfs
        if any(p.arxiv == pdf.arxiv and p.status == "applied" for p in papers)
    ]
    verdict = do_review(env, pr, before, after, m, used)
    return env.finish(
        "reviewed" if verdict else "review-waits",
        pr=pr.number,
        changed=changed,
        approved=bool(verdict and verdict.approve),
    )


# ---- C -----------------------------------------------------------------------------------------


def do_review(
    env: Env,
    pr: PR,
    before: Mapping[str, str | None],
    after: Mapping[str, str | None],
    m: Mapping[str, Any],
    pdfs: Sequence[Pdf],
) -> Verdict | None:
    """Review the PR and act on the verdict; None if the cap made the review wait (the label stays
    `leads-pending`, the next day retries)."""
    problems = gate.check(before, after, None)
    try:
        ans = review(
            env.budget, env.client, review_text(before, after, m), pdfs
        )
    except OverBudget as ex:
        env.report["review"] = f"waits: {ex}"
        return None
    except WeeklyError as ex:
        verdict = Verdict(False, (str(ex),))
    else:
        verdict = (
            decide(ans.text, problems)
            if ans.complete
            else Verdict(
                False,
                (f"the review's answer is incomplete ({ans.stop_reason})",),
            )
        )
    env.report["verdict"] = {
        "approve": verdict.approve,
        "reasons": list(verdict.reasons),
    }
    if verdict.approve:
        env.hub.add_labels(pr.number, [APPROVED])
        env.hub.remove_label(pr.number, PENDING)
        env.hub.comment(pr.number, verdict.markdown())
        env.hub.enable_auto_merge(pr)
    else:
        env.hub.add_labels(pr.number, [NEEDS_HUMAN])
        env.hub.remove_label(pr.number, PENDING)
        env.hub.comment(pr.number, verdict.markdown())
        env.hub.request_review(
            pr.number, str(env.config["weekly"]["reviewer_login"])
        )
    return verdict


def review_existing(env: Env, pr: PR) -> dict[str, Any]:
    """A PR whose review did not happen (the cap, an error): fetch its diff and the same PDFs again."""
    if env.clone is None:
        return env.finish(
            "failed",
            reason="an open PR needs its clone to be reviewed",
            pr=pr.number,
        )
    try:
        m = manifest_of(pr.body)
        before, after = env.clone.changed(pr.branch)
    except (HubError, ValueError) as ex:
        return env.finish("failed", reason=safe(str(ex), 300), pr=pr.number)
    pdfs = []
    for p in m.get("papers") or []:
        if p.get("status") != "applied":
            continue
        try:
            pdf = fetch_pdf(env.fetcher, str(p["arxiv"]))
        except (FetchError, WeeklyError) as ex:
            return env.finish(
                "failed", reason=safe(f"PDF: {ex}", 300), pr=pr.number
            )
        if pdf.sha256 != p.get("sha256"):
            changed = Verdict(
                False, (f"arXiv:{pdf.arxiv}: the PDF changed since the draft",)
            )
            env.hub.add_labels(pr.number, [NEEDS_HUMAN])
            env.hub.remove_label(pr.number, PENDING)
            env.hub.comment(pr.number, changed.markdown())
            return env.finish("reviewed", pr=pr.number, approved=False)
        pdfs.append(pdf)
    verdict = do_review(env, pr, before, after, m, pdfs)
    return env.finish(
        "reviewed" if verdict else "review-waits",
        pr=pr.number,
        approved=bool(verdict and verdict.approve),
    )
