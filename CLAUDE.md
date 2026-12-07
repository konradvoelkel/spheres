# Atlas of Spheres, short "spheres" (repo `spheres`, named `motivic-sphere-atlas` until 2026-12-05)

A family of curated, citeable atlases of homotopy groups of spheres, one per homotopy theory
(motivic unstable and stable, classical unstable and stable, C₂-equivariant unstable and stable,
étale, η-periodic), joined by the maps between them (realizations, stabilization, fixed points, completion).
Values, hypotheses, literature with theorem locators, techniques; constraints carried across maps.
Static site at `spheres.konradvoelkel.com` (staging, `noindex`). Responsible: Konrad Völkel privately.
Design: `SPEC.md` §13 (schema 2).

Cross-project rules: the playbook (§5 fresh-project list, §3.10 deploy). The server is managed only from the
server repo (role `spheres`); this repo only delivers files. Their paths, and the other paths of this machine,
are in the gitignored `CLAUDE.local.md`.

## Documents

| File | Purpose |
|---|---|
| `README.md` | What the atlas is, the architecture in one paragraph, quick start, licences. |
| `SPEC.md` | The specification (v0.3) and the decisions since 2026-12-04. Section numbers are stable. |
| `DEVELOPMENT_PLAN.md` | Decisions and milestones as they stand. |
| `STATUS.md` | What exists, what is checked, what is not. Same commit as the work. Its numbers come from `scripts/status_numbers.py`. |
| `CHANGELOG.md` | Dated, important changes only. |
| `TODO.md` | Open tasks only; finished items leave it. |
| `CITATION.cff` | How to cite the atlas as a whole (a dataset; data CC BY 4.0, code MIT). |
| `THIRD_PARTY_NOTICES.md` | Third-party components and their licences, generated from the lockfiles by `scripts/third_party.py`. |
| `service/` | Write path (SPEC §14): `web` (public API), `mod` (moderation, Claude drafts), `publish` (commit and rebuild), `dev` (local). |
| `SECURITY.md` | What the site exposes and how to report a security problem. |
| `CONTRIBUTING.md` | Pull requests for data and code, and the rules for data (`.github/` has the templates and `CODEOWNERS`). |
| `research/going-public.md` | Pull requests beside the form; the audit before going public; the checklist (`[K]`: Konrad's steps). |
| `docs/VERIFICATION.md` | How an entry goes from `unverified` to `citation_checked`, and the log of checks. |
| `CLAUDE.local.md` | Local, gitignored: paths of this machine (playbook, server repo, literature cache, library) and the server notes. |
| `research/lean-paperlib-comparison.md` | PaperLib for the Lean side: what it offers and costs; Konrad's decision of 2026-12-06 (referenced, not a dependency). |
| `research/lean-tauceti-comparison.md` | TauCeti for the Lean side; Konrad's decision of 2026-12-07: a dependency, pinned to a nightly tag (SPEC §5.4), adapter `lean/AtlasOfSpheres/TauCeti.lean`. |
| `research/lean-stacks-comparison.md` | Axiom's formalized Stacks project (not a dependency, 2026-12-07), placeholder-free companions (built: SPEC §5.6, `lean/AtlasOfSpheres/Companions.lean`), the gaps of the Lean track (not decided). |
| `research/llm-benchmark.md` | The atlas as a benchmark for autoformalization (Max Völkel's idea, 2026-12-07): proposal and open questions, not decided, nothing built. |
| `.claude/agents/literature-reader.md` | The subagent that reads one paper for the literature campaign (Sonnet, effort medium). |
| `research/leads-pipeline.md` | The leads pipeline: daily leads without AI (`scripts/find_leads.py`), weekly PRs drafted and reviewed by Claude (`scripts/leads_pr.py`), the merge gate (`leads-gate`). |
| `research/literature/README.md` | Runbook of the literature campaign (`scripts/lit.py`, `/literature`, subagent `literature-reader`). Seeds, state, findings and proposals there are local and gitignored: never add them to git. |

## The one rule about the mathematics

`status` is the state of mathematics; `verification.level` is the state of this atlas. Never mark
an entry `citation_checked` without having read the cited statement at the stated locator, and
record what was read (source version, theorem number) in `docs/VERIFICATION.md`. Anything not
confirmed stays `unverified` with a reason. There is no expert-review level (Konrad, 2026-12-07): the step after
`citation_checked` is a sorry-free Lean proof on mathlib and TauCeti, shown as "proved in Lean".

## The write path

A real "Draft with Claude" costs money ($5/day cap): never run `service.dev --real-claude` or a real
draft without Konrad's word. Tests use `service/fake_claude.py` only.

## Commands

```bash
uv sync --frozen
```

```bash
uv run python scripts/validate_atlas.py data/atlas.yaml schema/atlas.schema.json
```

```bash
uv run python scripts/fmt_atlas.py data/atlas.yaml
```

```bash
uv run pytest
```

```bash
uv run python scripts/build_browser_data.py data/atlas.yaml build/atlas-bundle.json
```

```bash
npm ci --ignore-scripts && node web/build.mjs
```

Logo and preview images: `scripts/logo.py` writes the three logo SVGs; after the site build, `web/og.mjs` redraws the
committed preview images in `web/assets/og/` (`--check` fails when they are out of date, `check.sh` runs it):

```bash
uv run python scripts/logo.py && node web/og.mjs
```

```bash
uv run python scripts/sync_lean_stubs.py --check
```

Regenerate the numbers in `STATUS.md` after a change of the data or of the Lean generator (`--check` fails
if they are stale; `tests/test_status_numbers.py` runs it):

```bash
uv run python scripts/status_numbers.py
```

```bash
cd lean && lake exe cache get && lake build
```

Apply a contribution file (dry run shows the diff; `--write` changes `data/atlas.yaml`):

```bash
uv run python scripts/apply_contribution.py CONTRIBUTION.yaml
```

Leads (research/leads-pipeline.md): the daily program replayed on the synthetic fixtures, and the weekly run as a
dry run (copy of the repository, fake Claude, fake GitHub). A real weekly run costs money: never `--claude real`
without Konrad's word.

```bash
uv run python scripts/find_leads.py --date 2026-12-07 --out /tmp/leads --repo tests/fixtures/leads/repo --config tests/fixtures/leads/config.yaml --replay tests/fixtures/leads/http
```

```bash
uv run python scripts/leads_pr.py run --dry-run --leads /tmp/leads --out /tmp/leads-pr --today 2026-12-07 --replay tests/fixtures/leads/pdf
```

The write path locally (site, `/api`, `/mod` with a fake Claude; build the site first):

```bash
uv run python -m service.dev
```

Everything at once, as CI and the pre-push hook run it: `./check.sh`.

A fresh checkout or worktree needs the gitignored `site/site.local.env` (the imprint data) before it can build: copy
it from the main checkout, or from `site/site.local.env.example`.

Deploy (needs Konrad's go-ahead every time; `DRY_RUN=1` first, the real run with the variable unset).
While the server's write path is off (`DEPLOY_MODE=files`), build the tree without it first:

```bash
SPHERES_WRITE=0 site/build.sh
```

```bash
DRY_RUN=1 site/deploy.sh
```

Deploy before push (Konrad, 2026-12-06; files mode, committed data only): the fast check, then the deploy, then
the push right after it (the pre-push hook runs the full check):

```bash
site/quick-check.sh
```

```bash
DRY_RUN=1 DEPLOY_BEFORE_PUSH=1 site/deploy.sh
```

The write path's code (`service/`, `scripts/atlas/`) goes separately and restarts the three units
(same rules; only once the server patch `0003` is applied). After a dependency change, re-export
`service/requirements.txt` (command in its first lines; a test checks it) and `THIRD_PARTY_NOTICES.md`
(`uv run python scripts/third_party.py`; `tests/test_third_party.py` checks it):

```bash
DRY_RUN=1 site/deploy-app.sh
```
