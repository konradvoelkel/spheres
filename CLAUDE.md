# Atlas of Spheres, short "spheres"

Curated, citeable tables of homotopy groups of spheres and of the groups acting on them, one atlas per homotopy theory, joined by maps; a static site at `spheres.konradvoelkel.com`, and Lean statements for the items.
Responsible: Konrad Völkel. The repository is public.

This page is for agents. What people need is in the documents below; do not repeat it here.

| Read | For |
|---|---|
| `README.md` | what it is, quick start, the list of all documents |
| `CONTRIBUTING.md` | changing data or code, and every command to run afterwards |
| `docs/MAINTENANCE.md` | release, deploy, go back, raise the pins, recover |
| `SPEC.md` | the rules as they hold today; section numbers are stable, code cites them |
| `docs/DECISIONS.md` | what was chosen and why, by subject |
| `lean/README.md`, `lean/STYLE.md` | the Lean side |
| `proofs/README.md`, `research/README.md` | the proofs behind our computed values; open notes and plans |
| `data/ext/README.md` | how each table of Ext was made |

## The one rule about the mathematics

`status` is the state of mathematics; `verification.level` is the state of this atlas. Never mark an entry `citation_checked` without having read the cited statement at the stated locator, and record what was read (source version, theorem number) in
`docs/VERIFICATION.md`. Anything not confirmed stays `unverified` with a reason. There is no expert review: the step after `citation_checked` is a Lean proof without `sorry` on mathlib and TauCeti.

## Papers that refuse language models

If a paper says that language models should not read it, do not read it: not the file, not a copy, not a summary from elsewhere. The site promises this (`/about/ai/`). When you meet such a notice, stop, run `lit.py refuses ID "the notice"` and tell Konrad. `lit.py` and the weekly leads look for the notice by themselves; a PDF you open directly nobody checks but you, so look at its first page for one. Do not name such a paper or its author in a tracked file. Only Konrad decides that a notice is no refusal.

## What needs Konrad's word, every time

- A push, a deploy (`site/deploy.sh`, `site/deploy-app.sh`), a release.
- Anything that costs money: `service.dev --real-claude`, a real "Draft with Claude", `leads_pr.py --claude real`. Tests use `service/fake_claude.py`.
- Anything sent to others: mathlib, TauCeti, authors, journals.
- Long computations, and downloads of several GB.

## Rules for the documents

- `TODO.md` holds open tasks only; a finished one leaves it, and an important change gets a dated line in `CHANGELOG.md`. A decision goes to `docs/DECISIONS.md`.
- `SPEC.md` says what holds now, in the present tense. Change the rule in place; no "since", no "before", no log, and not who decided it or when (git has that). `docs/DECISIONS.md` has no dates either.
- A proof that a value rests on goes to `proofs/`, with a line in `proofs/README.md`, and stays. A new note in `research/` gets a line in `research/README.md`, and is deleted when it is done; what is still needed moves to one of the documents above first.
- Counts in prose between `<!--n:NAME-->` and `<!--/n-->` are written by `scripts/status_numbers.py`.
- `paper/` is a paused draft: kept, not linked from the site, the README or the changelog.
- `research/literature/` holds local data (seeds, state, findings) that never go into git. Nothing about this machine, no names from private mail and no keys go into a tracked file.

## Working here

- `./check.sh` is what CI and the pre-push hook run. `LEAN=0` skips the Lean build, which needs 17 to 18 GB for each checkout; its full log can reach several GB, so filter it.
- A fresh checkout or worktree needs `site/site.local.env` (from the example) before the site builds.
- Several sessions may work at once: commit each finished step, touch only your own files. A branch that adds Lean proofs beside others checks with `LANE=1 ./check.sh` (`lean/README.md`).

Local and gitignored: `CLAUDE.local.md` (paths of this machine), `QUESTIONS-FOR-KONRAD.md`, `OUTREACH.md`, `private/`.
