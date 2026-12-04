# Server changes for spheres.konradvoelkel.com

| Patch | What | State |
|---|---|---|
| `0001-DNS-…` | DNS A/AAAA/MX | applied (server `6556069`), live 2026-12-04 |
| `0002-Rolle-spheres-statischer-…` | role `spheres`, static site | applied (server `0c653f8`), live 2026-12-04 |
| `0003-Rolle-spheres-Schreibweg-…` | the write path (SPEC §14) behind the switch `spheres_write` | applied (server `a648f05`) 2026-12-04, switch **off** |
| `0004-spheres-Schreibweg-in-CLAUDE.md-…` | server docs: `CLAUDE.md` row, `TODO.md` B57 | applied (server `6ac327b`) 2026-12-04 |

Every step below needs Konrad's go-ahead. Done on 2026-12-04: steps 1 and 2 of the order below (`git am` onto
server `6ed3f3c`, clean; `make check`; `make dry` and `make site TAGS=spheres` changed=0) and the site deploy,
built with `SPHERES_WRITE=0`. Next is step 3, which needs Konrad's vault entries.

## 0003 and 0004: the write path

Made on 2026-12-04 in a throwaway clone of `~/files/work/server` on top of its commit **`97d7c33`**
("spheres: Doku nachgetragen, Variablen aus dem compete-Block geholt"). Checked:

- `git am` of both patches onto a fresh clone of the live checkout at `97d7c33`: clean, and the result
  is identical to the tree that was tested. If the server repo has moved on, check with
  `git apply --check` first.
- The server repo's `make check` (syntax check and ansible-lint, profile safety): 0 failures, 0 warnings.
- With `spheres_write: false` (the default) the patch changes nothing on the server: the Caddy template
  renders byte-identical to today's (all four combinations of `spheres_domain`/`spheres_noindex`),
  `restic_excludes` and the watchdog lists evaluate to the same values, and the docroot stays with
  `admin`. So `make dry TAGS=spheres` after applying should show no changes.
- With `spheres_write: true` the rendered Caddy site passes `caddy validate` (Caddy 2.11.9, the server's
  version, from the local `caddy:2` image) and was run against `service/web.py` and `service/mod.py`
  from this repo: `/api/health` 200 without duplicate headers, `/mod`, `/mod/`, `/MOD/`, `//mod/` 401
  with `WWW-Authenticate`, 200 with the password, 70 KB to `/api/submit` 413, a stopped `spheres-web`
  502 with no ERROR line in Caddy's log, `/about/index.html` 308, `/api/index.html` not redirected. The
  three units pass `systemd-analyze verify` (only "python not executable", since there is no venv here).
- Redone the same day after `spheres-mod` moved from 127.0.0.1:4325 to a socket file: `make check` green,
  `git am` onto a fresh clone at `97d7c33` clean and identical to the tested tree, the rendered Caddy site
  passes `caddy validate`, and with `service.mod --socket` behind the `caddy:2` container `/mod`, `/mod/`,
  `/MOD/`, `//mod/` give 401, `/mod/` and `/mod/doubts` 200 with the password, a POST without the form
  token 403; the socket file is `srw-rw----`.
- The first `make dry` with the switch on would fail at the docroot `chown`, because the file module
  looks up `spheres-publish` even in check mode (reproduced locally); the role skips that step in a dry
  run while the user does not exist yet.
- Not tested: anything on the real box (users, sandbox, a real build in the publisher's sandbox, egress).

### What 0003 builds (only with `spheres_write: true`)

| Unit (user) | Does | Reads / writes | Network | Secret |
|---|---|---|---|---|
| `spheres-web` | `/api/*` on 127.0.0.1:4324 | rw `/var/lib/spheres`; reads `/srv/spheres/www/atlas.json` | `IPAddressDeny=any`, localhost only | none |
| `spheres-mod` | `/mod`, `/mod/*` on the socket file `/run/spheres-mod/mod.sock`, behind Caddy `basic_auth` | rw `/var/lib/spheres`; reads the publisher's clone via group `spheres-publish` | out (api.anthropic.com) | Anthropic key via `LoadCredential` from `/etc/spheres/anthropic` (vault) |
| `spheres-publish` | loop: commit + push accepted contributions, `site/build-server.sh`, rsync into the docroot; `incoming/rebuild` | rw state, its clone `/srv/spheres/repo`, its home `/var/lib/spheres-publish` (uv/npm caches), **the docroot** | out (github.com:22, PyPI, npm) | deploy key + GitHub host keys via `LoadCredential` from `/etc/spheres/` |

- **State**: `/var/lib/spheres`, `root:spheres` 2770 (setgid). The role creates an empty `spheres.db`
  as `root:spheres` 0660 before any service starts: SQLite would otherwise create it 0640 and the other
  two could not write (compete hit exactly that). WAL/SHM inherit the db file's mode. Not under `/srv`,
  so not in restic (see open decisions).
- **Code delivery (choice)**: the three services run from `/srv/spheres/app` + `/srv/spheres/venv`, both
  owned by `admin`, delivered by a new `site/deploy-app.sh` in this repo (compete's model). **Not** from
  the publisher's clone, because the publisher rewrites that clone on every job and runs the build in it
  with packages from npm; if `spheres-mod` (API key) or the publisher itself ran code from there, a build
  dependency could rewrite code that later runs with the key (server rule B32: whoever runs code must not
  be able to write it). Consequences:
  - after a change to `service/` or `scripts/atlas/` lands on `main`, run `site/deploy-app.sh`; it
    restarts the three units. Without it they keep running the old code (the publisher validates
    contributions with `app/scripts/atlas/contrib.py` against the clone's schema, so keep the two in step);
  - data changes need no restart: `spheres-web` reloads `atlas.json` when its mtime changes,
    `spheres-mod` reads `data/atlas.yaml` from the clone per request, the publisher builds `origin/main`.
- **Docroot ownership switch**: with the switch on, `/srv/spheres/www` and everything in it belong to
  `spheres-publish` (recursive `chown`, without following links). From then on `admin` cannot write
  there, so `site/deploy.sh` in `DEPLOY_MODE=files` fails with permission denied, by design: use
  `DEPLOY_MODE=rebuild`, which drops `lean-audit.json` into `/srv/spheres/incoming` (admin-owned, 0755)
  and touches `incoming/rebuild`. Switching back off returns the docroot to `admin`.
- **The clone**: the role only creates the empty `/srv/spheres/repo` (0750). The publisher clones
  `git@github.com:konradvoelkel/motivic-sphere-atlas.git` (branch `main`) itself on its first start
  (`ExecStartPre`), because only it can read the deploy key. Until the key is on GitHub that start fails;
  after 5 failures in 30 min the unit is `failed` and the watchdog reports it.
- **Build environment of the publisher**: `UV_PYTHON_DOWNLOADS=never`, `UV_PYTHON_PREFERENCE=only-system`
  (Debian 13's Python 3.13), `UV_NO_BUILD=1` (every package in `uv.lock` has a cp313/x86_64 or pure
  wheel, checked 2026-12-04), `npm ci --ignore-scripts` as in `site/build-server.sh`; git without system
  or global config, hooks or fsmonitor; ssh only with the deploy key and the pinned GitHub host keys.
  `Nice=10`, `CPUWeight=50`, `MemoryMax=1G` (not measured).
- **Caddy** (`spheres.caddy.j2`): CSP as before except `connect-src 'self'` and `form-action 'self'`;
  `/api/*` → 127.0.0.1:4324 with a 64 KB body limit; `/mod` and `/mod/*` → `unix//run/spheres-mod/mod.sock`
  behind `basic_auth` (hash file `/etc/caddy/spheres-mod.auth`, 0640 root:caddy), 512 KB limit, `X-Forwarded-For`
  and `Authorization` stripped, `X-Robots-Tag: noindex, nofollow` (while `spheres_noindex` is on, its
  plain `noindex` wins; both keep it out of the index); `Cache-Control: no-store` on both, the services'
  own `Cache-Control`, `X-Content-Type-Options`, `Referrer-Policy` removed so nothing is doubled.
  For `/api/*`, `X-Forwarded-For` stays as Caddy sets it (Caddy replaces a client-sent one, since the
  client is not a trusted proxy); the app trusts it only from loopback, for the in-memory rate limits the
  privacy page describes. `handle_errors` now has a catch-all route so a 502 is not logged at ERROR with
  the client address. Still no `log` block.
- **Moderation on a socket file, not a port** (as `compete-mod`): every service on the box with
  `IPAddressAllow=localhost` (compete-web, hainrich2-web, spheres-web) could reach a port directly, without
  `basic_auth`. The unit has `RuntimeDirectory=spheres-mod` (0750), `service/mod.py --socket` creates the
  file 0660, and only `caddy` joins the group `spheres-mod` (picked up at Caddy's restart by `caddy-apply`).
- **Other roles**: `restic_excludes` gains `/srv/spheres/venv` and `/srv/spheres/repo`; the watchdog's
  failed-unit list gains the three units. Both only with the switch on, and both are applied by their own
  roles: run `TAGS=spheres,web,restic`, not only `spheres`.

0004 adds the row to the server's `CLAUDE.md` table "Dienste hinter Caddy" and TODO **B57** with the open
steps and decisions.

### What Konrad does by hand

1. **Vault** (`cd ~/files/work/server/ansible && ansible-vault edit host_vars/server/vault.yml`):
   - `spheres_mod_hash`: bcrypt hash of a new password for `/mod` (login `konrad`, `spheres_mod_login`).
     Make it with `caddy hash-password` (interactive prompt), e.g. on the server
     `ssh -t <server> caddy hash-password`, or locally `docker run --rm -it caddy:2 caddy hash-password`.
     The value starts with `$2a$14$`; the role refuses to run with the switch on without it.
   - `spheres_anthropic_key`: a **separate** Anthropic API key for this server (Console → API keys),
     ideally in its own workspace with a monthly spend limit; the code caps drafts at $5/day
     (`service/drafting.py DAILY_CAP`) on top. Empty means: moderation works, "Draft with Claude" fails
     with an error on the submission.
2. **Switch**: `spheres_write: true` in `ansible/inventory.yml` next to `spheres_domain`.
3. **GitHub deploy key** (after the first `make site` with the switch on): the run prints
   "Oeffentlicher Teil des Deploy-Keys …" (`ssh-ed25519 … spheres-publish@server`); also readable with
   `ssh <server> sudo cat /etc/spheres/deploy_key.pub`. Add it at
   <https://github.com/konradvoelkel/motivic-sphere-atlas/settings/keys> → *Add deploy key*, title
   `spheres-publish@server`, **tick "Allow write access"**. Or:
   `gh repo deploy-key add deploy_key.pub --repo konradvoelkel/motivic-sphere-atlas --allow-write --title spheres-publish@server`.
   The private key never leaves the server and is in no backup; after a rebuild of the machine a new one
   is generated and the old one is removed on GitHub.

### Delivering the code: `site/deploy-app.sh`

Modelled on compete's. One SSH connection; rsyncs an allowlist (`service/` without `dev.py` and
`fake_claude.py`, `scripts/atlas/`) to `/srv/spheres/app` with the canonical `--chmod=D755,F644 --delete`;
`uv venv --allow-existing --python /usr/bin/python3 /srv/spheres/venv` and
`uv pip sync --require-hashes --no-build` from the committed `service/requirements.txt` (a test keeps it
equal to `uv export` of `uv.lock`), with `UV_PYTHON_DOWNLOADS=never`; an import check; then
`sudo systemctl restart` of `spheres-web`, `spheres-mod`, `spheres-publish`, each checked with `is-active`
and `NRestarts = 0` after 5 s. `DRY_RUN=1` shows the rsync and the units' state and changes nothing.
`site/deploy.sh` keeps `DEPLOY_MODE=files` as its default; set `DEPLOY_MODE=rebuild` in
`site/deploy.local.env` when the switch goes on (`files` then fails anyway, since `admin` no longer owns
the docroot).

### Order

1. Optional, before the switch: deploy the current site with `DEPLOY_MODE=files` as today (it is the
   last time `admin` can write the docroot). Build it with `SPHERES_WRITE=0 site/build.sh`: without the
   service the CSP still says `connect-src 'none'` and `form-action 'none'`, and `site/deploy.sh` refuses a
   tree with vote buttons and forms. Done 2026-12-04.
2. Apply and check, switch still off:
   ```bash
   cd ~/files/work/server && git am ~/files/work/__drafts/spheregroups/docs/server/0003-*.patch ~/files/work/__drafts/spheregroups/docs/server/0004-*.patch
   ```
   ```bash
   cd ~/files/work/server && make check && make dry TAGS=spheres
   ```
   Expected: no changes. (`make site TAGS=spheres` here is optional and a no-op.)
3. Vault entries (above), `spheres_write: true` in the inventory, then
   ```bash
   cd ~/files/work/server && make dry TAGS=spheres,web,restic
   ```
   Read it: users and group, `/srv/spheres/{app,venv,incoming,repo}`, `/var/lib/spheres{,-publish}`,
   `spheres.db`, `/etc/spheres/*`, the auth file (no diff shown, `diff: false`), three units, the docroot
   owner, the Caddy site, the restic excludes, the watchdog. The deploy key is not generated in a dry run.
   Then the real run:
   ```bash
   cd ~/files/work/server && make site TAGS=spheres,web,restic
   ```
   From here Caddy proxies `/api/` and `/mod/`; both answer 502 until step 5. The site still works.
4. Add the printed deploy key on GitHub with write access (above).
5. In this repo: `DRY_RUN=1 site/deploy-app.sh`, then `env -u DRY_RUN site/deploy-app.sh`. The publisher
   clones on its first start; `ssh <server> journalctl -u spheres-publish -n 30` shows it.
6. In this repo: `DEPLOY_MODE=rebuild` in `site/deploy.local.env`, then `DRY_RUN=1 site/deploy.sh` and
   `env -u DRY_RUN site/deploy.sh`. The publisher builds `origin/main` within about a minute
   (`journalctl -u spheres-publish` says `publish: rebuilt <sha>`).
7. Legal texts the same day (SPEC §14.5): the privacy page already describes the forms, votes and the
   Claude API; `~/files/work/RECHTSTEXTE.md` still has no line for spheres (B56).
8. In the server repo: add `http://127.0.0.1:4324/api/health` to `web_watchdog_urls` once it answers
   (the server's rule: the address only when something answers there), `make site TAGS=web`; then
   `bin/caddy-journal-adressen` (a new service behind Caddy that receives `X-Forwarded-For`).

### Verify

From outside:

```bash
curl -sS https://spheres.konradvoelkel.com/api/health                    # {"ok": true}
curl -sSI https://spheres.konradvoelkel.com/ | grep -i '^content-security-policy'   # ... connect-src 'self' ... form-action 'self' ...
curl -sSI https://spheres.konradvoelkel.com/api/health | grep -ci '^cache-control'  # 1 (no-store, not doubled)
curl -sS -o /dev/null -w '%{http_code}\n' https://spheres.konradvoelkel.com/mod/   # 401
curl -sSI https://spheres.konradvoelkel.com/mod/ | grep -i '^www-authenticate'       # Basic realm="restricted"
curl -sS -o /dev/null -w '%{http_code}\n' -u konrad https://spheres.konradvoelkel.com/mod/   # 200 (asks for the password)
head -c 70000 /dev/zero | curl -sS -o /dev/null -w '%{http_code}\n' --data-binary @- https://spheres.konradvoelkel.com/api/submit   # 413
curl -sS -o /dev/null -w '%{http_code} %{content_type}\n' https://spheres.konradvoelkel.com/no-such-page/   # 404 text/html
```

On the server:

```bash
systemctl is-active spheres-web spheres-mod spheres-publish
stat -c '%U:%G %a %n' /srv/spheres/www /srv/spheres/repo /var/lib/spheres /var/lib/spheres/spheres.db*   # spheres-publish 755; spheres-publish 750; root:spheres 2770; root:spheres 660 (WAL/SHM 660)
sudo journalctl -u spheres-publish -n 30
```

Then the Playwright smoke against the live origin, one test submission through the form, and in `/mod/`
one "Draft with Claude" (costs up to $1.50) and a look at `/mod/ledger`. Accepting a submission makes a
real commit on `main` of the GitHub repo and a rebuild: do that with a real contribution, or reject the
test one.

### Rollback

`spheres_write: false` in the inventory and `make site TAGS=spheres,web,restic`: the three units are
stopped and disabled, the `/mod` hash file is removed, Caddy goes back to the static site with the old
CSP, the docroot goes back to `admin`, and `DEPLOY_MODE=files` works again. Code, clone, state, the
deploy key and the API key file stay on the box.

### Open decisions (also in server TODO B57)

- **`spheres-web` has rw on the same `spheres.db`**, so a compromised web process could mark a submission
  accepted with its own YAML; the publisher's re-validation against the schema is the only check after
  that. Not fixable in the role; splitting the database (or a signed accept from `spheres-mod`) would be a
  change in `service/`.
- **The build runs inside the unit that holds the deploy key.** A malicious npm or PyPI package in the
  locked dependency set could read `$CREDENTIALS_DIRECTORY/deploy_key` during `site/build-server.sh` and
  push to the repo. Splitting the build into its own user/unit needs a change in `service/publish.py`.
- **Backups**: `spheres.db` (votes, pending submissions, the Claude ledger) is in no backup. Putting it in
  `restic_sqlite_dbs` would keep e-mail addresses longer than the six months the privacy page promises.
- **Egress** of `spheres-mod` is not limited to Anthropic's addresses (same as `hainrich2-worker`).
- **Memory limits** (web 128M, mod 512M, publisher 1G) are estimates, not measurements.
- Side note: the server repo's `detect-secrets-hook` flags the existing `rclone_sha256`/`uv_sha256` pins
  in `group_vars/all.yml` (not in `.secrets.baseline`); that is older than this patch.

## 0001 and 0002 (applied 2026-12-04)

Two patches made in a throwaway clone on 2026-12-04 from server commit `7fbd5cd`.

1. `0001-DNS-…patch`: `spheres` A/AAAA (same IPs as the sibling sites) and MX for
   `mail@spheres.konradvoelkel.com`, plus the DMARC comment that lists the sister names.
2. `0002-Rolle-spheres-…patch`: role `spheres` (copy of `assess`: rsync target dirs, DNS check,
   Caddy site with a narrow CSP, `precompressed br zstd gzip`, `/404.html` via `handle_errors`,
   no `log` block, `X-Robots-Tag noindex` while `spheres_noindex: true`), vars in
   `group_vars/all.yml`, the role in `site.yml`, `spheres_domain` in `inventory.yml`.
3. First deploy from this repo (`site/build.sh`, `DRY_RUN=1 site/deploy.sh`, then the real run) and the
   live checks (CSP, `X-Robots-Tag: noindex`, own 404 page, Playwright smoke against the live origin).
