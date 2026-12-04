# Unstable Motivic Homotopy Atlas (`motivic-sphere-atlas`)

A curated, citeable atlas of the unstable A^1-homotopy sheaves and groups π_{a,b}(S^{p,q}) of
motivic spheres: values, hypotheses, literature with theorem locators, techniques, and what each
result implies for classical, real, C_2-equivariant and stable homotopy. Static site at
`spheres.konradvoelkel.com` (staging, `noindex`). Responsible: Konrad Völkel privately.

Cross-project rules: `~/files/work/PLAYBOOK.md` (§5 fresh-project list, §3.10 deploy). The server
is managed only from `~/files/work/server` (role `spheres`); this repo only delivers files.

## Documents

| File | Purpose |
|---|---|
| `SPEC.md` | The specification (v0.2) and the decisions of 2026-12-04. Section numbers are stable. |
| `DEVELOPMENT_PLAN.md` | Decisions and milestones as they stand. |
| `STATUS.md` | What exists, what is checked, what is not. Same commit as the work. |
| `CHANGELOG.md` | Dated, important changes only. |
| `TODO.md` | Open tasks only; finished items leave it. |
| `docs/VERIFICATION.md` | How an entry goes from `unverified` to `citation_checked`, and the log of checks. |

## The one rule about the mathematics

`status` is the state of mathematics; `verification.level` is the state of this atlas. Never mark
an entry `citation_checked` without having read the cited statement at the stated locator, and
record what was read (source version, theorem number) in `docs/VERIFICATION.md`. Anything not
confirmed stays `unverified` with a reason. `expert_reviewed` is set by Konrad only.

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

```bash
uv run python scripts/sync_lean_stubs.py --check
```

```bash
cd lean && lake exe cache get && lake build
```

Everything at once, as CI and the pre-push hook run it: `./check.sh`.

Deploy (needs Konrad's go-ahead every time; `DRY_RUN=1` first, the real run with the variable unset):

```bash
DRY_RUN=1 site/deploy.sh
```
