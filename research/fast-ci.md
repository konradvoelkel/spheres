# Faster checks: from 20 minutes to 2

**Status (2026-12-23): steps 1 to 5 of §6 are built (Konrad: "we should really implement the findings"); merged on 2026-12-23; a push without Lean changes takes about 2½ minutes on GitHub, one with Lean about 4 (§10).** What is
built and what differs from the plan is §9; the sections before it are the analysis as it was written, before the change. Measured from the logs of the last six
green runs on `main` (22 and 23 December 2026) and with prototypes on a 16-core desktop. "Runner" is GitHub's `ubuntu-24.04` (4 cores).
Local times are on 4 pinned cores unless said otherwise, on a machine other sessions were using, mostly one or two runs each. No CI run
was started for this note, so **every time given for a changed CI is an estimate**, and says from what.

## 1. The answer

- **Pushes that do not touch Lean: about 2 minutes is reachable.** That was 20 of the 22 pushes from 2026-12-22 02:34 UTC on. The estimate is
  85 to 125 s; pushes that change only the site are at the lower end, pushes that change the data at the upper end, with no margin.
- **Pushes that touch Lean: not on GitHub's free runners.** About 2.5 to 5 minutes for most, up to about 10 for a large merge, instead of 13 to 20.
  Fetching mathlib and TauCeti and auditing the axioms cost more than 2 minutes before our first file is compiled.
- **A new Lean, mathlib or TauCeti pin: an hour, as now** (TauCeti is built from source: 57 minutes on 2026-12-21).
- **The largest gain needs no cleverness:** the Lean job is what everyone waits for, and it rebuilds all 401 of our modules on every push.
- **The hook can fall from 3 min 26 s to 90 s** (both measured, without Lean) with every check still in it, by running the checks side by side and by option E (§4).

## 2. Where the time goes

### The Lean job (13 to 20 minutes, decides the run)

| Step | Time on the runner | Note |
|---|---|---|
| Checkout, restore TauCeti (1.41 GB) | 25 to 45 s | a third download, the rest unpacking |
| Lean toolchain | 14 to 23 s | |
| mathlib: clone the packages, build the cache tool | 38 to 54 s | |
| mathlib: download 9,227 files | 5 to 10 s | |
| mathlib: unpack | 22 to 35 s | |
| **Build our 401 modules** | **442 to 773 s** | none is cached; 1,647 to 2,907 core-seconds: runners differ by a factor of 1.8 |
| setup-uv | 18 to 30 s | 3 to 5 s in the other job |
| Axiom audit (3,653 statements) | 24 to 36 s | |
| Debt: export, then the linters on the clean areas | 144 to 244 s | in the one run split: 32 s and 115 s; the linters read every file again |

Slowest modules (mean of six runs): `Groups.ExceptionalJacobi` 78 s, `KTheory.DualQuasiIso` 58, `Steenrod.SteenrodExt` 46,
`Classical.HopfSplitting` 38, `Groups.ClassicalGroupsValues` 34, `ClassicalUnstable.Tables` 33, `Groups.ExceptionalAdjoint` 32.
16 modules take over 20 s. The longest chain of imports takes 176 s (fast runner) to 302 s (slow), so more cores alone never bring a full build below that.

### The data and site job (5 to 7 minutes)

| Step | Time on the runner |
|---|---|
| Setup until the first check | 11 to 15 s |
| ruff, mypy, stubs in sync | 13 to 18 s |
| **pytest** (1,190 tests) | **155 to 225 s** |
| Site build: bundle, then pages | 58 to 76 s (56 + 18 s in the last run) |
| Playwright: install packages, fonts and browsers | 26 to 56 s |
| Playwright: 73 tests, 2 workers | 57 to 80 s |

**pytest** uses about 420 core-seconds, and 25 tests use most of it, because each loads, resolves or validates the whole atlas again:
`test_lit::test_cell_shows_values_from_families` 53 s (it builds the site's whole bundle, which the site build then builds again),
`test_leads_pr::test_dry_run_cli…` 48, `test_service::test_publisher_commits…` 40, `test_atlas::test_atlas_validates_strict` 34,
the setups of `test_export_cells` 23, `test_progress` 22 and `test_domain` 17.

**The bundle** has two causes that are easy to remove:
1. The YAML is parsed in pure Python: 7.3 s each time, in many tests and scripts. With libyaml (C) it takes 0.34 s, and the result is the same (0 differences on the whole file).
2. Three display windows in `data/atlas.yaml` are narrower than what is shown (motivic stable 64 instead of 67, classical stable 126/127, étale 13/32).
   So `fit_windows` expands the atlas three times, about 11 s each.

With both changed the bundle takes 21 s instead of 36, and all files it writes are byte-identical.

**Playwright** is CPU-bound: with 4 workers it keeps 4 cores 96 % busy (2 workers: 70 %). The longest tests take 7 to 8 s (the grid as a map; values
read as what they are; static grids). One test builds a second whole site (about 20 s, `with PUBLIC_REPO empty`).

### Waiting

A push waits for the hook, then for CI, and a push that follows another waits for the run before it. A deploy waits for the
push. The server's own build was not measured; it gains from the faster bundle as well.

## 3. Playwright: fewer tests, or in parallel? (Konrad, 2026-12-23)

- **In parallel to the other tests: yes, but on a machine of its own.** On the same 4 cores pytest and Playwright took 166 s together and
  145 + 47 = 192 s one after the other: 26 s gained, as both want the CPU. In a job of its own it costs the others nothing, and runners are free for a public repository.
- **It is not the expensive part.** About 130 core-seconds against pytest's 420. Of its time in CI a third to a half is installing browsers and fonts.
- **Fewer tests would gain little once it is split:** three jobs of a third each run about 25 s. Halving the tests saves another 10 to 15 s.
- **What it caught:** the 30 failed runs of `main` from 7 to 17 December have 16 failed jobs with a log: 8 Lean jobs and 8 site jobs. All 8 site jobs failed in Playwright, none in pytest, and
  all on layout: seven times 706 to 744 px where 700 were allowed (three of these also had a table too wide on `/tables/`), once 4,241 px where 4,000 were. The same tests had passed locally or were not run there;
  the runner has wider fonts. None was a broken function. So the tests worth loosening are the pixel limits. The second site build belongs in the site job.

## 4. The options

"Miss" is what the option could let through, and what catches it later.

| | Option | Expected gain | Effort | Cost | Miss, and what catches it |
|---|---|---|---|---|---|
| A | **Skip the Lean job when its inputs did not change**: a job-level `if` on a key over `lean/`, the generator, the audit and debt scripts, and the Lean fields of the data. It skips only if a green run on `main` had the same key | 13–20 min → 0 for 17 of the last 22 pushes if the key takes all of `scripts/atlas/`, up to 20 if it takes only the modules the audit imports | half a day | none | an input missing from the key; the nightly full run |
| B | **Cache our own oleans**; Lake's hashes decide what to rebuild | build 442–773 s → median commit 28–47 s, 90th percentile 109–199 s (simulated from the import graph and the logged module times, 199 commits). Integrator's merges: 93–265 s, the largest 372–623 s | half a day | 0.16 GB per saved build | a wrong trace in Lake; the nightly run builds without this cache |
| C | Keep the linters' output (`build/lean-debt`, already named by the hash of the file) | 115 s and more → a few seconds (estimate) | 1 hour | small | the name does not cover imports or the pin: put the pin in the cache key; nightly |
| D | Lean setup side by side (toolchain, TauCeti, mathlib) and audit beside export | about 150–190 s → 60–75 s, and 30 s (estimate: the longest single step) | half a day | none | nothing |
| E | **libyaml, and the windows in the data** | bundle 36 → 21 s; pytest 145 → 94 s (both measured) | half a day | one dependency (PyYAML), also on the server | YAML 1.1 rules and duplicate keys: the loader needs the 1.2 rules (prototype has them) and a check for duplicates; one test compares both loaders |
| F | **Split the site job**: tests in 2 jobs, site build, Playwright in 3 jobs on the uploaded site (11 MB) | 5–7 min → 85–125 s (estimate, §5) | 1 day | none | nothing, all tests run |
| G | Playwright without `--with-deps`, headless shell only | 26–56 s → 5–10 s (from the log: the shell alone took 3 to 9 s) | 1 hour | none | needs one run on GitHub: the packages it installs are fonts and upgrades, and the pixel limits depend on fonts |
| H | Keep the bundle by the hash of data, schema, scripts and Lean files | a further 30 s for pushes that change only `web/` | 2 hours | small | an input missing from the key; nightly |
| I | **The hook's checks side by side** | 206 s → 90 s (measured on 16 cores, together with E, without Lean) | half a day | none | nothing |
| J | Light hook (ruff, mypy, stubs, `npm test`: about 6 s), CI decides | 206 s → under 10 s | 1 hour | none | `main` can be red for 2 minutes; the deploy must then ask CI |
| K | Container image with mathlib, TauCeti and Chromium | unclear: at least 3 GB to pull and unpack, likely no faster than D | 2 days, and a rebuild per pin | free if public | an old image; not recommended |
| L | Larger runners | full build 209 s on 8 cores, 176 s on 16 (simulated, fast runner) | – | $0.022 and $0.042 a minute, also for public repositories | **not available**: only organizations on a Team or Enterprise plan |
| M | Self-hosted runner (the desktop) | Lean pushes possibly under 2 min, as mathlib stays in place | 1 day | free | **security, not recommended:** any fork can open a pull request that runs its code on the machine. GitHub: such runners "should almost never be used for public repositories" |
| N | Skip in CI what the hook proved for the same tree | like A, for everything | half a day | none | trust in a claim from a laptop; `LEAN=0 git push` exists. Not recommended |
| O | Fewer Playwright tests | 10–15 s after F | 1 hour | none | a broken page; see §3 |

## 5. Recommended: A to J together

| Kind of push | Now | After (estimate) | What limits it |
|---|---|---|---|
| Site or text only | 13–20 min | 85–100 s | setup, pages, upload, then the browser jobs |
| Data or Python | 13–20 min | 115–125 s | the same with the bundle; the slower of the two test jobs takes 65–90 s |
| A few Lean files | 13–20 min | 2.5–5 min | setup 60–75 s, build, audit and export 35 s |
| A merge of Lean lanes | 13–20 min | 4–10 min | the build |
| New pin | about 1 h | about 1 h | TauCeti from source |

How the 115 s come about: setup 15, bundle 33 (56 s on the runner times 21/36), pages 18, upload 5, start of the next job 10, headless shell 5–10, a third
of the browser tests 25.

**Light hook or full hook.** With I the wait is 90 s, then 2 minutes of CI. With J it is under 10 s, then the same 2 minutes. I recommend I now, and J
once CI has stayed under 2 minutes for a week, with `site/deploy.sh` refusing a commit whose CI run is not green. Neither it nor the server's publisher asks
today: they rely on the hook.

**The promise "proved in Lean".** It stays: the marks come from `lean/proved.txt`, a change of that file or of any Lean input changes the key of A, and the job then runs
the real build, `--status-from-lean` and the axiom audit. A skipped job means that a green run on `main` checked the same inputs. For a push that touches Lean the deploy waits for the Lean job.

**The nightly run** does everything on `main`, with no skipping and without the cache of our own oleans (TauCeti's build is restored, as now). It also keeps the TauCeti cache alive: GitHub deletes a cache
that nobody read for 7 days, and with A nobody may read it for a week; the price would be an hour.

**Pull requests from forks.** Nothing changes: no secrets, a read-only token, and a cache written by a pull request belongs to that pull request, so `main` cannot
restore it. Actions stay pinned by SHA. The mark "this key was green" is written only by pushes to `main` and the nightly run.

## 6. Steps, in order

| | Step | Saves | Needs |
|---|---|---|---|
| 1 | A, with the nightly run | 8 to 13 min of CI for most pushes; the site job then decides (5–7 min) | one run on GitHub |
| 2 | E: loader and windows | 50 s of pytest on 4 cores, 15 s per bundle; in the hook, in CI and on the server | decision 2 |
| 3 | I: `check.sh` side by side | with step 2 about 2 min per push | – |
| 4 | F, G, H: split the site job | 5–7 min → about 2 min | runs on a branch |
| 5 | B, C, D: the Lean job | 13–20 min → 2.5–5 min for most Lean pushes | runs on a branch |
| 6 | J with the check in `deploy.sh` | 80 s per push | a week of fast, green CI |

Steps 1 to 3 are about two days for a person and hold most of the gain.

**Caches.** The limit is 10 GB per repository, and the store is full (10.5 GB): five TauCeti builds 6.75 GB, 124 CodeQL databases 3.67 GB, two more with every push. When it is
full, the ones not read for longest go first, so old TauCeti builds make room for B's 0.16 GB. More space would cost $0.07 per GB and month and is not needed.

## 7. Decisions for Konrad

1. **Is it enough that Lean pushes take 2.5 to 5 minutes?** Under 2 would need a machine of ours (M), which I advise against. Recommended: yes.
2. **PyYAML as a dependency, and the three windows in the data?** The étale window breaks one test, which expects a value in every cell of the window; the last column is open by design, so the test would allow it. Recommended: yes.
3. **Playwright: split it and loosen the pixel limits, or cut tests?** Recommended: split, keep the tests.
4. **Light hook later (step 6)?** It means `main` can be red for 2 minutes. Recommended: yes, after the week.
5. **May a branch start CI runs?** Steps 1, 4 and 5 can only be measured on GitHub, about ten runs in all.

## 8. What was not measured

Any changed workflow on GitHub; the pull of a container image; the server's build; an incremental Lean build (simulated only: Lake's own start-up is not in it); how the tests split over two jobs
in practice (the longest single test, 29 s locally after E, is the floor). The simulation takes a module to be rebuilt whenever something it imports changed.

Sources, read 2026-12-23: GitHub Docs on [caches](https://docs.github.com/en/actions/reference/workflows-and-actions/dependency-caching),
[limits](https://docs.github.com/en/actions/reference/limits) (20 jobs at once on a free account),
[runners](https://docs.github.com/en/actions/reference/runners/github-hosted-runners) (free for public repositories),
[larger runners](https://docs.github.com/en/actions/reference/runners/larger-runners), [prices](https://docs.github.com/en/billing/reference/actions-runner-pricing),
[required checks](https://docs.github.com/en/pull-requests/collaborating-with-pull-requests/collaborating-on-repositories-with-code-quality-features/troubleshooting-required-status-checks)
(a job skipped by `if` reports success, a workflow skipped by a path filter stays pending; `main` has no required check today) and
[security](https://docs.github.com/en/actions/reference/security/secure-use); the README of [lean-action](https://github.com/leanprover/lean-action).

## 9. What is built (2026-12-23)

| Option | Where | Measured here | Open |
|---|---|---|---|
| A | `scripts/lean_key.py`, job `lean` in `ci.yml` | of the last 23 pushes, 3 changed a file the key covers (the job takes the modules the audit imports, not all of `scripts/atlas/`) | the first run |
| B, C | the same job: `lean-own-…` cache of `lean/.lake/build` and `build/lean-debt` | nothing | how much Lake really rebuilds |
| D, in part | the audit beside the export | nothing | toolchain, TauCeti and mathlib still come one after the other: that needs its own steps in place of lean-action |
| E | `scripts/atlas/loader.py` (`load_plain`), windows in `data/atlas.yaml` | the atlas loads in 0.5 s instead of 7.3; the bundle takes 21 s instead of 36 | on the server PyYAML comes with `site/deploy-app.sh`; until then the loader falls back to ruamel |
| F, G | jobs `checks`, `tests` (2), `site`, `browser` (3), `data-and-site` | rehearsed in clean clones on 4 pinned cores: site 64 s, test parts 67 and 72 s, browser parts 16, 35 and 12 s with their start | the runner, its fonts without `--with-deps` |
| I | `check.sh` | 117 and 137 s instead of 206, all green without Lean, with another computation on the machine (the prototype took 90 s); after the fewer tests below 81 s, on a quieter machine | – |
| Pixel limits | `web/e2e/smoke.spec.mjs` | 780 px instead of 700 for what must start on the first screen (812 px on the phone, 800 on the desktop) | – |

Different from the plan:

- The skip of A is inside the job and not a job-level `if`: the job starts, computes the key, finds the mark and stops. That is one job less, and the check `lean` always reports.
- Pushes to `main` no longer wait for each other. Of the 30 minutes of the merge of 2026-12-23, 12 were spent waiting for the run before it.
- The second site build stayed in its browser test at first; that part was the slowest of the three (moved, §10).
- H (keep the bundle) is not built: worth it only if data pushes stay above 2 minutes.

**Fewer tests (Konrad, 2026-12-23).** Of 348 core-seconds of pytest ten tests took 200, and 851 of the 1,229 cases 7 together, so the number is not what costs.
The two slowest, the publisher and the weekly leads run end to end, now use the small atlas (0.3 s each instead of about 40) and the real one only at night (`WHOLE_ATLAS=1`).
Two are gone: the levels against `HEAD`, which accepted either result, and the canonical format, which the site build checks.

Not built: J (light hook, with `site/deploy.sh` asking CI), after a week of fast, green CI.

## 10. Measured on GitHub, and the second round (2026-12-23)

Without the Lean job, or with it skipped, five runs took 2 min 20 s, 2 min 34 s, 2 min 37 s and twice 2 min 27 s. The Lean job took 10 s when it skipped, and 17 minutes for the first build,
which left the mark and the cache. From that cache the job takes 3½ to 4 minutes (three runs: 211, 241 and 249 s, the second a push with a changed Lean file; in the last one 124 s of it building, 49 restoring the caches,
58 for the audit). The nightly run has not run yet.

| Job | Time |
|---|---|
| `checks` | 24 to 37 s |
| `tests`, 2 parts | 52 to 95 s |
| `site` | 68 to 77 s: bundle 35, pages 20, setup and upload the rest |
| `browser`, 3 parts | 30 to 49 s, and 59 to 75 s for the part that built a second site |

The run is as long as `site` and the slowest `browser` part. On the first push to `main` that part failed: four tests ran out of Playwright's 5 seconds. The limit is 15 now.

Second round, merged the same day, **with little gain**: 2 min 31 s and 2 min 11 s without Lean in the two runs since, against 2 min 20 s to 2 min 37 s in the five before.

- **The second site is built beside the first** (`E2E_NO_REPO=1`, `site/build.sh`): both together took 72 s here on 4 cores, one alone with the old code 69. About 25 s less were expected on GitHub.
  The tests of that `browser` part did get faster (49 to 53 s before, 37 after), but the second site had been built beside other tests, so it cost less than its own time, and starting
  the machines varies by 10 s and more from run to run.
- **The Lean line numbers come from one pass over each file** instead of a search per statement, and **the garbage collector is off** while the bundle is built (8 to 10 % less
  CPU time). `dist/` is byte for byte the same.
- `checks`: mypy keeps its cache between runs, and `check_levels.py` reads with libyaml (12 s to 0.4 here). Nobody waits for this job; it only does less.

Tried or counted and left: one process per atlas (slower), the bundle kept between runs (only 4 of 23 pushes change nothing it is made from), browser jobs that start early and wait
for the site (10 to 15 s, fragile). `test_atlas_validates_strict` (36 s on the runner) repeats what the site build validates, but with the contracts on; it matters once `site` and `browser` take less than `tests`.
Four `browser` parts instead of three (26, 37 and 19 s of tests) might save 10 s. Konrad, 2026-12-23: stop here.
