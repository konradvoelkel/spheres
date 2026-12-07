"""The publisher (SPEC §14.5, Konrad 2026-12-04: "server commits and rebuilds").

Takes accepted submissions one at a time, oldest decision first:
  1. brings its clone to origin/main (the clone is its own; local changes are discarded),
  2. applies the accepted contribution and validates the result (the moderator validated it against
     an older state; this is the check that counts),
  3. commits as "Atlas of Spheres moderation" and pushes; on a rejected push it starts over once,
  4. builds the site and puts it into the docroot (site/build-server.sh),
  5. marks the submission published with the commit, or failed with the reason (a moderator can retry).

It is also the only writer of the docroot. Konrad's own deploy (site/deploy.sh) does not upload the
site any more: it puts the Lean audit into the incoming directory and touches `incoming/rebuild`;
the publisher then rebuilds origin/main. So no deploy can roll back an accepted contribution.

    uv run python -m service.publish --state DIR --repo /srv/spheres/repo --docroot /srv/spheres/www \
        --incoming /srv/spheres/incoming [--once]

Runs as its own user, the only one holding the GitHub deploy key and write access to the docroot.
"""

from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
import time
from pathlib import Path
from typing import Any

from service.store import Store, now

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

from atlas import contrib  # noqa: E402

AUTHOR = ("Atlas of Spheres moderation", "mail@spheres.konradvoelkel.com")
SITE = "https://spheres.konradvoelkel.com"


class PublishError(Exception):
    pass


class Publisher:
    def __init__(
        self,
        store: Store,
        repo: Path,
        docroot: Path,
        branch: str = "main",
        build_cmd: list[str] | None = None,
        push: bool = True,
        incoming: Path | None = None,
        marker: Path | None = None,
    ) -> None:
        self.store, self.repo, self.docroot, self.branch = (
            store,
            Path(repo),
            Path(docroot),
            branch,
        )
        self.incoming = Path(incoming) if incoming else None
        audit = (
            [str(self.incoming / "lean-audit.json")] if self.incoming else []
        )
        self.build_cmd = (
            build_cmd
            if build_cmd is not None
            else [
                str(self.repo / "site/build-server.sh"),
                str(self.docroot),
                *audit,
            ]
        )
        self.push = push
        self.marker = (
            Path(marker) if marker else (store.path.parent / "last-rebuild")
        )

    def git(
        self, *args: str, check: bool = True
    ) -> subprocess.CompletedProcess[str]:
        env = {
            **os.environ,
            "GIT_AUTHOR_NAME": AUTHOR[0],
            "GIT_AUTHOR_EMAIL": AUTHOR[1],
            "GIT_COMMITTER_NAME": AUTHOR[0],
            "GIT_COMMITTER_EMAIL": AUTHOR[1],
            "GIT_TERMINAL_PROMPT": "0",
        }
        p = subprocess.run(
            ["git", "-C", str(self.repo), *args],
            capture_output=True,
            text=True,
            env=env,
            timeout=300,
        )
        if check and p.returncode:
            raise PublishError(
                f"git {' '.join(args)}: {(p.stderr or p.stdout).strip()[-800:]}"
            )
        return p

    def sync(self) -> None:
        # --tags: the build names its release from the last tag (git describe); a fetch of the branch alone
        # brings no new tag, and v0.2.0 went live as "v0.1.0+115" (2026-12-07).
        self.git("fetch", "--quiet", "--tags", "origin", self.branch)
        self.git("reset", "--quiet", "--hard", f"origin/{self.branch}")
        self.git(
            "clean", "-fdq"
        )  # untracked, not ignored: keeps .venv, node_modules, build/

    def commit(self, s: dict[str, Any]) -> tuple[str, list[Any]]:
        atlas = self.repo / "data/atlas.yaml"
        try:
            r = contrib.apply(
                atlas.read_text(encoding="utf-8"),
                s["final_yaml"],
                self.repo / "schema/atlas.schema.json",
            )
        except contrib.ContributionError as ex:
            raise PublishError(
                f"does not apply to the current dataset: {ex}"
            ) from None
        if not r.ok:
            raise PublishError(
                "invalid on the current dataset: "
                + "; ".join(f"{f['code']} {f['message']}" for f in r.errors)[
                    :800
                ]
            )
        atlas.write_text(r.text, encoding="utf-8")
        lean = self.regenerate_lean(r.text)
        summary = ", ".join(f"{a} {c}/{i}" for a, c, i in r.applied)
        msg = (
            f"Contribution #{s['id']}: {summary}\n\n"
            f"Submitted {s['created'][:10]}, accepted {(s['decided_at'] or '')[:10]} by moderation.\n"
            f"{SITE}/submissions/#s{s['id']}\n"
        )
        files = ["data/atlas.yaml", *lean]
        if s.get("read_note"):
            self.log_verification(s)
            files.append("docs/VERIFICATION.md")
        self.git("add", *files)
        self.git("commit", "--quiet", "-m", msg)
        return self.git("rev-parse", "HEAD").stdout.strip(), r.applied

    def regenerate_lean(self, atlas_text: str) -> list[str]:
        """Every item has a Lean statement (SPEC §15.5): new items get theirs in the same commit."""
        if not (self.repo / "lean/AtlasOfSpheres.lean").exists():
            return []
        import sync_lean_stubs
        from atlas.loader import to_plain, yaml_rt

        try:
            return sync_lean_stubs.generate(
                self.repo, to_plain(yaml_rt().load(atlas_text))
            )
        except ValueError as ex:
            raise PublishError(f"Lean stubs: {ex}"[:800]) from None

    def log_verification(self, s: dict[str, Any]) -> None:
        """The moderator ticked that the cited statements were read at their locators (the one
        rule of CLAUDE.md); what was read goes into docs/VERIFICATION.md in the same commit."""
        log = self.repo / "docs/VERIFICATION.md"
        items = ", ".join(
            f"`{i}` ({lvl})"
            for i, lvl in contrib.verified_items(s["final_yaml"])
        )
        entry = (
            f"\n## Log, {(s['decided_at'] or now())[:10]} (moderation, contribution #{s['id']})\n\n"
            f"Accepted with {items}. The moderator states that each cited statement was read at its locator:\n\n"
            + "\n".join("> " + line for line in s["read_note"].splitlines())
            + "\n"
        )
        log.parent.mkdir(parents=True, exist_ok=True)
        with log.open("a", encoding="utf-8") as fh:
            fh.write(entry)

    def build(self) -> None:
        p = subprocess.run(
            self.build_cmd,
            cwd=self.repo,
            capture_output=True,
            text=True,
            timeout=1800,
        )
        if p.returncode:
            raise PublishError(
                "build: " + (p.stderr or p.stdout).strip()[-1500:]
            )

    def process(self, s: dict[str, Any]) -> None:
        sid = s["id"]
        try:
            sha = s.get("commit_sha")
            if not sha:  # a retry after a failed build does not commit again
                for attempt in (1, 2):
                    self.sync()
                    sha, applied = self.commit(s)
                    if not self.push:
                        break
                    p = self.git(
                        "push",
                        "--quiet",
                        "origin",
                        f"HEAD:{self.branch}",
                        check=False,
                    )
                    if p.returncode == 0:
                        break
                    if attempt == 2:
                        raise PublishError(
                            "push: " + (p.stderr or p.stdout).strip()[-800:]
                        )
                self.store.update_submission(
                    sid, commit_sha=sha, applied=json.dumps(applied)
                )
            else:
                self.sync()
            self.build()
            self.store.update_submission(sid, status="published", error=None)
        except (PublishError, subprocess.TimeoutExpired, OSError) as ex:
            self.store.update_submission(
                sid, status="failed", error=f"{now()} {ex}"[:2000]
            )
        except Exception as ex:  # one bad item must not stop the publisher
            # (it would crash-loop: after a restart the same item comes first)
            self.store.update_submission(
                sid,
                status="failed",
                error=f"{now()} unexpected {type(ex).__name__}: {ex}"[:2000],
            )

    def rebuild_requested(self) -> bool:
        if not self.incoming:
            return False
        req = self.incoming / "rebuild"
        if not req.exists():
            return False
        return (
            not self.marker.exists()
            or req.stat().st_mtime > self.marker.stat().st_mtime
        )

    def rebuild(self) -> None:
        """Konrad's deploy: build origin/main as it is. The result goes to the journal, not the DB."""
        self.marker.write_text(
            now() + "\n", encoding="utf-8"
        )  # first: a failing build is not retried in a loop
        try:
            self.sync()
            self.build()
            self.marker.write_text(
                f"{now()} built {self.git('rev-parse', 'HEAD').stdout.strip()}\n",
                encoding="utf-8",
            )
            print(
                f"publish: rebuilt {self.git('rev-parse', '--short', 'HEAD').stdout.strip()}",
                file=sys.stderr,
            )
        except (PublishError, subprocess.TimeoutExpired, OSError) as ex:
            self.marker.write_text(
                f"{now()} FAILED {ex}\n"[:4000], encoding="utf-8"
            )
            print(f"publish: rebuild failed: {ex}", file=sys.stderr)

    def run_once(self) -> bool:
        s = self.store.next_accepted()
        if s:
            self.process(s)
            return True
        if self.rebuild_requested():
            self.rebuild()
            return True
        return False

    def run_forever(self, interval: float = 20.0) -> None:
        while True:
            self.store.purge_contacts()
            if not self.run_once():
                time.sleep(interval)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--state", type=Path, required=True)
    ap.add_argument("--repo", type=Path, required=True)
    ap.add_argument("--docroot", type=Path, required=True)
    ap.add_argument("--branch", default="main")
    ap.add_argument(
        "--incoming",
        type=Path,
        default=None,
        help="where deploy.sh drops lean-audit.json and `rebuild`",
    )
    ap.add_argument("--once", action="store_true")
    args = ap.parse_args(argv)
    p = Publisher(
        Store(args.state / "spheres.db"),
        args.repo,
        args.docroot,
        args.branch,
        incoming=args.incoming,
    )
    if args.once:
        while p.run_once():
            pass
        return 0
    p.run_forever()
    return 0


if __name__ == "__main__":
    sys.exit(main())
