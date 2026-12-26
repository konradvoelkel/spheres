# How the CI is cut into jobs, and why

A push without Lean changes takes about 2½ minutes on GitHub (measured 2026-12-23: 2:11 to 2:37), one with Lean changes about 4, a new pin of mathlib or TauCeti about an hour. Before 2026-12-23 every push took 13 to 20 minutes. The code is `.github/workflows/ci.yml`;
`check.sh` runs the same checks side by side on one machine.

## 1. The jobs

| Job | What | Time |
|---|---|---|
| `checks` | ruff, mypy, Lean stubs in sync, Node tests, and for pull requests `check_levels.py` | 24–37 s |
| `tests`, 2 parts | pytest | 52–95 s |
| `site` | builds the bundle and the pages, uploads them | 68–77 s |
| `browser`, 3 parts | Playwright on the uploaded site | 30–49 s |
| `data-and-site` | one name for the four above, for a ruleset | – |
| `lean` | build, axiom audit, debt report | 10 s when skipped, 3½–4 min from the cache, 17 min for a first build |

- **Lean is skipped when its inputs did not change.** `scripts/lean_key.py` makes a key from everything the job reads. A green run on `main` leaves a mark under its key; a later run with the same key stops. The skip is inside the job, so the check `lean` always reports. Only runs on `main`
  write marks, so a pull request cannot.
- **An input missing from the key is an error nobody sees at first.** So the nightly run builds everything without marks and without our own cached build. It also reads the TauCeti cache, which GitHub deletes after seven days without a reader.
- **The slowest two tests** use a small atlas, and the real one at night (`WHOLE_ATLAS=1`).
- **The data load with libyaml** (`scripts/atlas/loader.py`): 0.5 s instead of 7.

## 2. Traps

- The runner's fonts are wider than ours. Seven layout tests failed at 706 to 744 px with nothing wrong, so the limit is 780 px.
- Playwright's limit is 15 s; at 5 s a slow runner failed four tests.
- A second site without the repository's address is built beside the first (`E2E_NO_REPO=1` in `site/build.sh`), not inside a browser test, where it was slow.

## 3. Refused

| Option | Why |
|---|---|
| Self-hosted runner | any fork could run its code on the machine by a pull request |
| Larger runners | only for organizations on a paid plan |
| Container image with mathlib and Chromium | at least 3 GB to unpack, likely no faster, and a rebuild for each pin |
| Skipping what the hook already proved | trusts a claim from a laptop |
| Fewer browser tests | saves 10–15 s; they found real layout errors |
| One process per atlas | slower when tried |
| Keeping the bundle between runs | only 4 of 23 pushes change nothing it is made from |
| Browser jobs that start early and wait; four parts instead of three | about 10 s, the first is fragile |

Konrad, 2026-12-23: stop here.

## 4. Open

- Look at the first nightly run and its time.
- **A light hook** (ruff, mypy, stubs, Node tests, under 10 s) with `site/deploy.sh` refusing a commit whose run is not green. The price: `main` can be red for some minutes. Konrad decides after a week of fast, green CI.
- If pushes with Lean stay above 5 minutes: fetch the toolchain, TauCeti and mathlib side by side with steps of our own in place of `lean-action`.
