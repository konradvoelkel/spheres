# Keeping the atlas running

How to release, deploy, go back, raise the pinned versions, and recover. How to add data or code is in [`CONTRIBUTING.md`](../CONTRIBUTING.md); what the rules are, in [`SPEC.md`](../SPEC.md).

A push to `main`, a deploy and a release need the word of the person responsible for the site (named in its Impressum), each time.

## What runs where

- **This repository** holds the data, the programs, the site's source and the Lean files. GitHub runs the checks (`.github/workflows/ci.yml`).
- **The server** holds a clone of the repository and builds the site from `origin/main` itself. Three services belong to the atlas: `spheres-web` (the form, `/api/`), `spheres-mod` (the moderation, `/mod/`) and `spheres-publish` (commits accepted
  suggestions, builds, and is the only one that writes the site's folder). A fourth, `spheres-leads`, looks for new papers once a day; a fifth, `spheres-notify`, looks every six hours and mails the moderator when a submission waits (`SPEC.md` §14.6), once its app password is in the server repository's vault (`spheres_notify_password`).
- **The server's own configuration** (web server, certificate, users, units, secrets, backup) is in a separate private repository, the *server repository*. Its role `spheres` has a README with every unit and every step. Nothing here changes the server's configuration.

## A normal change

1. Work on a branch. After a change of the data, run the commands under "The checks" in `CONTRIBUTING.md`.
2. `./check.sh` runs everything that CI runs (about two minutes; with the Lean build about ten, and the first Lean build in a checkout about an hour). Switch it on as a hook before each push, once per checkout: `git config core.hooksPath .githooks`.
3. Merge into `main` and push. The hook takes minutes, and GitHub closes an idle connection meanwhile, so keep it alive:

   ```bash
   GIT_SSH_COMMAND="ssh -o ServerAliveInterval=20 -o ServerAliveCountMax=30" git push origin main
   ```

4. Deploy (next section). A push alone does not change the site.

## Deploy

Once per checkout: copy `site/deploy.local.env.example` to `site/deploy.local.env` and fill in the server. You need an SSH key that the server accepts.

The site:

```bash
DRY_RUN=1 site/deploy.sh
```

```bash
env -u DRY_RUN site/deploy.sh
```

This only asks the server to build `origin/main`; your checkout has to be at the same commit. A few minutes later the site is new. **Check it:** the footer of every page names the commit it was built from.

The services, when `service/`, `scripts/atlas/`, `scripts/leads/` or the Python lockfile changed (the dry run lists what differs). It restarts the three services that run all the time:

```bash
DRY_RUN=1 site/deploy-app.sh
```

```bash
env -u DRY_RUN site/deploy-app.sh
```

## Go back

A failed build does no harm: the server builds beside the live site and copies only a finished tree, so the old site stays. If a bad version is live, undo it in git and deploy again:

```bash
git revert COMMIT
```

Before the site goes back to a version without `web/assets/html.js` (2026-12-28), set `spheres_trusted_types: none` in the server repository and apply it: that version writes HTML in a way that the server's header forbids, and its grids would stay as they are without JavaScript.

Then push and run `site/deploy.sh` as above (and `site/deploy-app.sh`, if the commit touched the services). Never reset `main` to an older commit: the server commits accepted suggestions to it.

## Release

A release is a tag `vMAJOR.MINOR.PATCH`; the site names the last tag in its footer.

1. Set the version in `pyproject.toml` (then `uv lock`), `package.json` (then `npm install --package-lock-only`), `lean/lakefile.toml`, and `CITATION.cff` (with `date-released`).
2. Write an entry in `web/content/news.md` in readers' terms, one in `CHANGELOG.md`, and a line in [`docs/DECISIONS.md`](DECISIONS.md).
3. Build the site. If `node web/og.mjs --check` complains, redraw the preview images with `node web/og.mjs`.
4. `LEAN=1 ./check.sh`, commit, push.
5. `git tag -a vX.Y.Z -m "..."`, `git push origin vX.Y.Z`, deploy.

## Raise the pinned versions

Every dependency is pinned. Nothing has to be raised for the site to go on working; do it for security fixes, or when something newer is needed. One kind per commit, so that it can be reverted alone.

- **Python.** Change the version in `pyproject.toml` and run `uv lock`, then `uv sync --frozen`. `service/requirements.txt` has to follow (its first lines hold the command), and `uv run python scripts/third_party.py` rewrites `THIRD_PARTY_NOTICES.md`. Then `./check.sh` and `site/deploy-app.sh`.
  The server builds with its own Python 3.13, a checkout with 3.14; the code has to run on both.
- **Node.** Change the version in `package.json` and run `npm install --package-lock-only --ignore-scripts`, then `npm ci --ignore-scripts` and `scripts/third_party.py` as above. KaTeX changes how formulas look: look at a few pages. A new Playwright needs its browser once: `npx playwright install chromium`.
- **GitHub Actions** are pinned by commit in `.github/`.
- **Lean, mathlib and TauCeti** move together: [`lean/README.md`](../lean/README.md), "Raising the pin". Plan a day; it needs 17 to 18 GB of disk for each checkout, and proofs may break.

## Renew security.txt

`/.well-known/security.txt` says where to report a security problem, and until when that holds. `npm test` fails from 60 days before that day, also in CI's nightly run. Then open both contacts in the file, see that they work (GitHub: Settings, "Private vulnerability reporting" is on), move `EXPIRES` in `web/lib/security-txt.mjs` on, to at most a year ahead, and deploy.

## When something is broken

Commands with `journalctl` or `systemctl` run on the server.

| What you see | What to do |
|---|---|
| The footer still shows the old commit ten minutes after a deploy | `journalctl -u spheres-publish -n 50`. The line `publish: rebuild failed:` gives the reason. A failed build is not tried again by itself: fix it, push, deploy again. |
| The build fails there but not here | Usually Python 3.13 against 3.14, a missing file that git ignores, or memory. `site/build-server.sh` is what the server runs. |
| The form answers with an error | `systemctl status spheres-web`, `journalctl -u spheres-web -n 50`; `/api/health` should answer `{"ok": true}`. Reading the site does not depend on it. |
| An accepted suggestion does not appear | `/mod/` shows it as failed, with the reason, and can try again. |
| A submission waits and no mail came | The mail comes with the next pass, at most six hours later; `sudo systemctl start spheres-notify` looks at once. `journalctl -u spheres-notify -n 20` says what each pass did. `mail not sent (SMTPAuthenticationError 535)`: the app password is wrong or revoked. `SMTPDataError` or `SMTPSenderRefused`: usually the mail provider does not let this login send from the sender's address. `mail sent`: look in the spam folder. |
| Try the mail without a submission | On the server: `sudo systemctl start spheres-notify-test`, then `journalctl -u spheres-notify-test -n 5`. It sends one test mail. |
| `deploy-app.sh` stops with "Connection refused" | The firewall limits new connections. Wait a minute; do not retry at once. |
| The write path has to be switched off | In the server repository: `spheres_write: false`, then its command for the roles `spheres,web,restic`. The site stays, without the form. Then set `DEPLOY_MODE=files` in `site/deploy.local.env`, build with `SPHERES_WRITE=0 site/build.sh`, and deliver with `site/deploy.sh`. |
| The disk of the server is full | The clone's `node_modules`, `.venv` and `build` can be deleted: the next build makes them again. |
| `./check.sh` fails on a fresh checkout | `site/site.local.env` is missing: copy it from `site/site.local.env.example`. |
| Tests about counts fail after a change of the data | Run the two generators under "The checks" in `CONTRIBUTING.md`. |

**The server is lost.** The site needs only this repository: any machine with `uv` and Node builds it (`README.md`, "Quick start"), and any web server can serve `dist/`; build with `SPHERES_WRITE=0`, as there is no form then. To set the server up again as it was: the server repository. The suggestions that visitors sent are only in the
service's database, which the server's backup contains; the server repository says how to restore it. The key with which the server pushes to GitHub is in no backup: a new one is made, and the old one removed on GitHub.

**This repository is lost on GitHub.** Every clone has the whole history. The server's clone is one.

## Accounts and keys

By kind, without the values. Whoever takes over needs access to each, or a replacement.

| What | Needed for | If it is lost |
|---|---|---|
| The domain and its DNS | the address of the site | the registrar |
| The server's account and the SSH key of its administrator | everything on the server | the hoster's console |
| The server repository and its vault password | setting the server up, all secrets in it | set the secrets anew |
| The GitHub account that owns this repository | merging, settings | GitHub |
| The deploy key on the server (write access to this repository) | publishing accepted suggestions | make a new one, remove the old one on GitHub |
| The password of `/mod/` | moderation | set a new one in the vault |
| The app password for sending mail, on the server | only the mails to the moderator | revoke it at the mail provider, make a new one, set it in the vault |
| The Anthropic API key of the server | only "Draft with Claude" in the moderation, at most $5 a day | without it moderation works by hand; the site and the checks need no AI |
| The key and password of the backup | restoring the database | without them the backup is worthless; keep them in two places |
| `site/site.local.env` | the Impressum; the build stops without it | write it anew from the example |

The programs that computed the tables of Ext are in public repositories of their own; [`data/ext/README.md`](../data/ext/README.md) says which, and how each table was made.
