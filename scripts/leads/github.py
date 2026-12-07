"""GitHub for the weekly run: the bot's pull requests (REST, GraphQL for auto-merge) and its clone
(git). A fake of both for tests and dry runs. The token comes from a credential file; it is sent in a
header (REST) or through git's environment (`GIT_CONFIG_*`), never in argv, a URL or a log line.
"""

from __future__ import annotations

import base64
import json
import os
import re
import subprocess
import urllib.error
import urllib.request
from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field, replace
from pathlib import Path
from typing import Any, Protocol

from .net import UA

API = "https://api.github.com"
PENDING, APPROVED, NEEDS_HUMAN, LEADS = (
    "leads-pending",
    "leads-approved",
    "needs-human",
    "leads",
)
BOT_NAME = "Atlas of Spheres leads bot"
_MANIFEST = re.compile(r"```json manifest\n(.*?)\n```", re.S)


class HubError(Exception):
    """GitHub refused or did not answer (the run fails; the timer retries the next day)."""


@dataclass(frozen=True)
class PR:
    number: int
    branch: str
    state: str  # open | closed
    labels: tuple[str, ...] = ()
    node_id: str = ""
    body: str = ""
    author: str = ""

    @property
    def verdict(self) -> str | None:
        for v in (APPROVED, NEEDS_HUMAN):
            if v in self.labels:
                return v
        return None


def manifest_of(body: str) -> dict[str, Any]:
    m = _MANIFEST.search(body)
    if not m:
        raise HubError("the PR body has no manifest")
    data = json.loads(m.group(1))
    if not isinstance(data, dict):
        raise HubError("the manifest is not an object")
    return data


class Hub(Protocol):
    def bot_prs(self) -> list[PR]: ...

    def open_pr(self, branch: str, title: str, body: str) -> PR: ...

    def add_labels(self, n: int, labels: Sequence[str]) -> None: ...

    def remove_label(self, n: int, label: str) -> None: ...

    def comment(self, n: int, body: str) -> None: ...

    def request_review(self, n: int, login: str) -> None: ...

    def enable_auto_merge(self, pr: PR) -> None: ...


@dataclass
class RealHub:
    repository: str  # owner/name
    token: str = field(repr=False)
    bot_login: str = ""
    base: str = "main"
    timeout: float = 60.0

    def _req(self, method: str, url: str, data: Any = None) -> Any:
        body = None if data is None else json.dumps(data).encode()
        req = urllib.request.Request(
            url,
            data=body,
            method=method,
            headers={
                "Authorization": f"Bearer {self.token}",
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
                "User-Agent": UA,
                **({"Content-Type": "application/json"} if body else {}),
            },
        )
        try:
            with urllib.request.urlopen(req, timeout=self.timeout) as r:
                raw = r.read()
        except urllib.error.HTTPError as ex:
            raise HubError(f"{method} {url}: HTTP {ex.code}") from None
        except (urllib.error.URLError, TimeoutError, OSError) as ex:
            raise HubError(f"{method} {url}: {type(ex).__name__}") from None
        return json.loads(raw) if raw else None

    def _repo(self, path: str) -> str:
        return f"{API}/repos/{self.repository}/{path}"

    def bot_prs(self) -> list[PR]:
        data = self._req(
            "GET",
            self._repo(
                "pulls?state=all&per_page=50&sort=created&direction=desc"
            ),
        )
        return [
            _pr(p)
            for p in data
            if (p.get("user") or {}).get("login") == self.bot_login
            and str((p.get("head") or {}).get("ref", "")).startswith("leads/")
        ]

    def open_pr(self, branch: str, title: str, body: str) -> PR:
        p = self._req(
            "POST",
            self._repo("pulls"),
            {"title": title, "head": branch, "base": self.base, "body": body},
        )
        return _pr(p)

    def add_labels(self, n: int, labels: Sequence[str]) -> None:
        self._req(
            "POST", self._repo(f"issues/{n}/labels"), {"labels": list(labels)}
        )

    def remove_label(self, n: int, label: str) -> None:
        try:
            self._req("DELETE", self._repo(f"issues/{n}/labels/{label}"))
        except HubError as ex:
            if "HTTP 404" not in str(ex):
                raise

    def comment(self, n: int, body: str) -> None:
        self._req("POST", self._repo(f"issues/{n}/comments"), {"body": body})

    def request_review(self, n: int, login: str) -> None:
        self._req(
            "POST",
            self._repo(f"pulls/{n}/requested_reviewers"),
            {"reviewers": [login]},
        )

    def enable_auto_merge(self, pr: PR) -> None:
        q = (
            "mutation($id: ID!) { enablePullRequestAutoMerge(input: "
            "{pullRequestId: $id, mergeMethod: SQUASH}) { clientMutationId } }"
        )
        r = self._req(
            "POST",
            f"{API}/graphql",
            {"query": q, "variables": {"id": pr.node_id}},
        )
        if not isinstance(r, dict) or r.get("errors"):
            raise HubError("enablePullRequestAutoMerge refused")


def _pr(p: Mapping[str, Any]) -> PR:
    return PR(
        number=int(p["number"]),
        branch=str(p["head"]["ref"]),
        state=str(p["state"]),
        labels=tuple(sorted(str(x["name"]) for x in p.get("labels") or [])),
        node_id=str(p.get("node_id") or ""),
        body=str(p.get("body") or ""),
        author=str((p.get("user") or {}).get("login") or ""),
    )


@dataclass
class FakeHub:
    """GitHub in memory: what a dry run or a test would have done, in `actions`."""

    prs: list[PR] = field(default_factory=list)
    actions: list[dict[str, Any]] = field(default_factory=list)
    fail_on: str = ""  # an action name that raises HubError (tests)

    def _log(self, action: str, **kw: Any) -> None:
        if action == self.fail_on:
            raise HubError(f"{action}: refused (fake)")
        self.actions.append({"action": action, **kw})

    def _set(self, n: int, **kw: Any) -> None:
        self.prs = [replace(p, **kw) if p.number == n else p for p in self.prs]

    def get(self, n: int) -> PR:
        return next(p for p in self.prs if p.number == n)

    def bot_prs(self) -> list[PR]:
        return list(self.prs)

    def open_pr(self, branch: str, title: str, body: str) -> PR:
        self._log("open_pr", branch=branch, title=title, body=body)
        pr = PR(
            len(self.prs) + 1,
            branch,
            "open",
            node_id=f"PR_{len(self.prs) + 1}",
            body=body,
        )
        self.prs.append(pr)
        return pr

    def add_labels(self, n: int, labels: Sequence[str]) -> None:
        self._log("add_labels", pr=n, labels=list(labels))
        self._set(
            n, labels=tuple(sorted(set(self.get(n).labels) | set(labels)))
        )

    def remove_label(self, n: int, label: str) -> None:
        self._log("remove_label", pr=n, label=label)
        self._set(n, labels=tuple(x for x in self.get(n).labels if x != label))

    def comment(self, n: int, body: str) -> None:
        self._log("comment", pr=n, body=body)

    def request_review(self, n: int, login: str) -> None:
        self._log("request_review", pr=n, login=login)

    def enable_auto_merge(self, pr: PR) -> None:
        self._log("enable_auto_merge", pr=pr.number)


# ---- the clone ---------------------------------------------------------------------------------


GIT_REPO_VARS = frozenset(
    {
        "GIT_DIR",
        "GIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_COMMON_DIR",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_NAMESPACE",
        "GIT_PREFIX",
        "GIT_QUARANTINE_PATH",
    }
)


def git_env(token: str | None) -> dict[str, str]:
    """git's environment: the bot identity, no prompts, and the token as an HTTP header. Variables that
    point git at another repository (a hook's GIT_DIR) are dropped: every call names its own clone."""
    env = {
        **{k: v for k, v in os.environ.items() if k not in GIT_REPO_VARS},
        "GIT_AUTHOR_NAME": BOT_NAME,
        "GIT_AUTHOR_EMAIL": "leads-bot@spheres.invalid",
        "GIT_COMMITTER_NAME": BOT_NAME,
        "GIT_COMMITTER_EMAIL": "leads-bot@spheres.invalid",
        "GIT_TERMINAL_PROMPT": "0",
    }
    if token:
        basic = base64.b64encode(f"x-access-token:{token}".encode()).decode()
        env.update(
            {
                "GIT_CONFIG_COUNT": "1",
                "GIT_CONFIG_KEY_0": "http.https://github.com/.extraheader",
                "GIT_CONFIG_VALUE_0": f"AUTHORIZATION: basic {basic}",
            }
        )
    return env


@dataclass
class Clone:
    path: Path
    repository: str
    token: str | None = field(default=None, repr=False)
    base: str = "main"

    def git(
        self, *args: str, check: bool = True
    ) -> subprocess.CompletedProcess[str]:
        p = subprocess.run(
            ["git", "-C", str(self.path), *args],
            capture_output=True,
            text=True,
            env=git_env(self.token),
            timeout=600,
        )
        if check and p.returncode:
            raise HubError(
                f"git {args[0]}: {(p.stderr or p.stdout).strip()[-500:]}"
            )
        return p

    def ensure(self) -> None:
        if not (self.path / ".git").exists():
            self.path.mkdir(parents=True, exist_ok=True)
            subprocess.run(
                [
                    "git",
                    "clone",
                    "--quiet",
                    f"https://github.com/{self.repository}.git",
                    str(self.path),
                ],
                check=True,
                capture_output=True,
                env=git_env(self.token),
                timeout=1200,
            )

    def start(self, branch: str) -> None:
        """A fresh branch from the current origin/main."""
        self.ensure()
        self.git("fetch", "--quiet", "origin", self.base)
        self.git("checkout", "--quiet", "-B", branch, f"origin/{self.base}")
        self.git("reset", "--quiet", "--hard", f"origin/{self.base}")
        self.git("clean", "-fdq")

    def commit_and_push(
        self, branch: str, files: Sequence[str], message: str
    ) -> str:
        self.git("add", "--", *files)
        self.git("commit", "--quiet", "-m", message)
        self.git(
            "push", "--quiet", "--force", "origin", f"HEAD:refs/heads/{branch}"
        )
        return self.git("rev-parse", "HEAD").stdout.strip()

    def show(self, ref: str, path: str) -> str | None:
        p = self.git("show", f"{ref}:{path}", check=False)
        return p.stdout if p.returncode == 0 else None

    def changed(
        self, branch: str
    ) -> tuple[dict[str, str | None], dict[str, str | None]]:
        """The changed files of a PR branch against its merge base with main (before, after)."""
        self.ensure()
        self.git("fetch", "--quiet", "origin", self.base, branch)
        head = f"origin/{branch}"
        base = self.git(
            "merge-base", f"origin/{self.base}", head
        ).stdout.strip()
        names = self.git("diff", "--name-only", base, head).stdout.split()
        return (
            {n: self.show(base, n) for n in names},
            {n: self.show(head, n) for n in names},
        )
