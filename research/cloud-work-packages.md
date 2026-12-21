# Work packages for cloud sessions

> **Proposed 2026-12-21, nothing started.** Konrad asked for work that runs entirely in the cloud: without his machine,
> without the PDFs of his library. Each package below is a self-contained brief for one cloud session. Konrad starts
> them (from the app, with the repository `konradvoelkel/spheres`); the integration stays on his machine.

## 1. What a cloud session has, and what it lacks

**Has:** a clone of `origin/main` on GitHub; network access (arXiv, GitHub with `gh` read-only, the web); enough of a
Linux box for `uv`, `npm`, Playwright with Chromium, and the Lean build. CI builds Lean on a stock `ubuntu-24.04` runner
in under 60 minutes (`.github/workflows/ci.yml`), so `lake exe cache get && lake build` fits a cloud container that has
about 15 GB free. Check `df -h /` before the first Lean build.

**Lacks:**
- Konrad's library and the literature cache, so no non-arXiv source can be read there.
- The gitignored files: `CLAUDE.local.md`, `QUESTIONS-FOR-KONRAD.md`, `private/`, the literature campaign's state,
  `site/site.local.env` (copy `site/site.local.env.example`) and `site/deploy.local.env`.
- The server and the deploy keys.
- The other sessions' unpushed commits. A cloud session starts from what is pushed.

What follows from that:
- A value needing a source that is not on arXiv stays `unverified` with a reason, or the package stops and reports.
- Downloads come from arXiv only.
- No deploy, no server change, nothing sent outside the repository (no posts, no pull requests elsewhere, no mail).

## 2. The rules every brief carries

Paste this block at the top of each brief:

> Repository `konradvoelkel/spheres`, from `origin/main`. Read `CLAUDE.md` first; its rules bind, above all "The one rule
> about the mathematics".
>
> **Setup**
> - `cp site/site.local.env.example site/site.local.env`, `uv sync --frozen`, `npm ci --ignore-scripts`, and
>   `npx playwright install --with-deps chromium` when you need the browser tests.
> - Run `./check.sh` with `LEAN=0` unless Lean is the subject.
> - Filter check output: never print a full log.
>
> **Branch and commits**
> - Work on the branch `cloud/<package>`. Commit each checked step with the trailer
>   `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.
> - Push only that branch, never `main`, and open no pull request.
>
> **What not to do**
> - Do not edit `CHANGELOG.md` or the counts in prose (`scripts/status_numbers.py`); the integrator writes those.
> - `citation_checked` only for what you read at its locator, with an entry in `docs/VERIFICATION.md`.
> - Download from arXiv only.
> - No real "Draft with Claude", no `--real-claude`, no `--claude real`.
> - Contact no one.
>
> **The hand-back:** finish with a short report covering:
> - what is done, with the branch and its last commit;
> - what you checked, and how;
> - what stayed open;
> - any question for Konrad, worded so that he can answer it.

## 3. The packages

Sizes: S is up to half a day of a session, M a day, L more. "Touches" names the files, so that packages running at the
same time stay apart.

| # | Package | Size | Touches | Needs from Konrad's machine |
|---|---|---|---|---|
| C1 | The rebase map (I1.3) | S–M | `research/rebase-map.md`, `scripts/tauceti_survey.py` | nothing |
| C2 | KMilnorWitt in roadmap C (I1.4) | S | `research/roadmaps/MilnorWittKTheory/` | lane K's hand-over note (local), pasted into the brief |
| C3 | Ext over A(1) and A(2) in Lean (I1.6) | M | `lean/…/Theory/Steenrod/`, its generator | nothing |
| C4 | Statements, first batch, without `g2_spin7_injective_at_2` (I1.2) | M–L | `scripts/atlas/lean_terms.py`, the generator, new definition files, one data entry | nothing (the G₂ item needs Mimura 1967, a library copy) |
| C5 | Lean housekeeping | S–M | the cast lemmas, `stablePiSequence`, `GrothendieckWittSheaf.lean`, `Core.lean` | nothing |
| C6 | The grid map, what is left, and speed on the phone | M–L | `web/assets/gridmap.js`, `explorer.js`, `web/site/pages/` (the new `/<atlas>/table/`) | nothing |
| C7 | Accessibility, the larger findings of the Modern Web Guidance review | M | `web/site/frame.mjs` (`foldRow`), the table builders, badges, the drawer, the CSS | the quick-fix commit pushed first |
| C8 | For machines: data files and structured data | M | `web/site/write.mjs`, `jsonld.mjs`, `pages/lean.mjs`, `/data/` | nothing |
| C9 | Public text without working notes; competing pages | M | notes in `data/atlas.yaml` (text only), `web/site/check.mjs`, `links.mjs` | nothing |
| C10 | Data from arXiv: the stable stems over ℝ and over 𝔽_q | M–L | `data/atlas.yaml` (new tables), `docs/VERIFICATION.md` | nothing |
| C11 | A second reader for the fixed points on s = 2w | M | `data/atlas.yaml` (one citation's note), `docs/VERIFICATION.md` | nothing |
| C12 | The engine onto `domain.py` (M9), its property tests, bounds without a value | L | `scripts/atlas/`, `schema/`, `tests/` | nothing |
| C13 | The efforts register | S–M | the `efforts` section of `data/atlas.yaml` | nothing |
| C14 | Figures and technique pages from what the atlas has | M | `web/content/`, `web/site/pages/`, a figure script | nothing |
| C15 | A copy anyone can keep (M14) | M | a new `scripts/` or `web/` program, the footer | nothing (attaching to a release is Konrad's) |

### C1. The rebase map (I1.3)

This is `research/interim-plan.md` §9, I1.3, as briefed there.
- Read only, with `gh` or the web: the roadmaps and open pull requests named in `interim-plan.md` §4 B1 and
  `tauceti-plan.md` §7.4.
- Write one row per general construction (the frames of `Theory/Presheaf`, `Motivic`, `Stable`, `Equivariant`,
  `Realization`, `KTheory`, `MilnorWitt`, `Morel`). Each row gives the Tau Ceti item and its status, the shape of its
  definition (∞-categorical localization, model category, algebraic), and what a rebase would have to prove.
- Extend `scripts/tauceti_survey.py` so that it refreshes the status column.
- **Done when** every frame has its row, and the survey reproduces the status from saved lists (`--offline`).

### C2. KMilnorWitt in roadmap C (I1.4)

This is `interim-plan.md` §9, I1.4.
- Read KMilnorWitt on GitHub, read-only: no clone, nothing run.
- Name it as prior formalization in the draft.
- In its §§1.4–1.5, compare the two routes to GW honestly. Keep forms as the draft's definition, and offer the
  comparison as a target.
- Check that `Suggested.lean` still compiles against Tau Ceti `main`.

This is the smallest package and the most urgent: Konrad's reply to Robin Carlier links its result. Lane K's hand-over
note is in the integrator's notes folder on Konrad's machine, not in the repository: paste it into the brief.

### C3. Ext over A(1) and A(2) in Lean (I1.6)

This is `interim-plan.md` §9, I1.6.
- Start from the existing Lean Ext statements and their generator.
- Measure the build cost before stating all 1,864 + 5,100 classes. If it is too high, state a prefix and say where the
  cost lies.
- On this branch, add the keys of new proofs to `lean/proved.txt` and check with `LANE=1 ./check.sh`; the bookkeeping is
  the integrator's.

### C4. Statements, first batch (I1.2), without the G₂ item

This is `interim-plan.md` §9, I1.2, minus `g2_spin7_injective_at_2`.
- **The six symbol items:** each theorem a definition would hide becomes a named `Prop`, with its source, taken as a
  hypothesis of the statement.
- **`ormsby_padic_hz_quotient`:** `q` is the `Nat.card` of the residue field. Add powers and `q` to the expression
  language, and rewrite the data entry.
- **The check on completed maps:** do it before any of the 15 completed map rules. If the maps need stability or a
  functorial completion, stop and report.

The G₂ item stays for Konrad's machine: its locator is Mimura 1967, Proposition 9.1, which is not on arXiv. C4 and C3
may both touch the generator: run them one after the other, or tell each the other's files.

### C5. Lean housekeeping

The "Small things left" in `TODO.md` under the refactoring item:
- one multiplicative homomorphism for each family of casts (`SpherePi.castHom`, `castHom₂`, `SpherePi.cast`,
  `spherePiCast`; `C2Pi.cast`, `C2Pi.castHom`; `sphereCast`, `sphereCongr`);
- one name for `milnorWittTheory n` and `milnorWittResidueTheory.unramifiedTheory n`;
- `stablePiSequence` against `piSequence`;
- the switch to TauCeti's `essentiallySmall_homologicalComplex`.

Also from `TODO.md`: mirror PaperLib's `adamsDenom` to kernel-check `adamsM` (`Core.lean`) for s = 4, …, 22. Read the
definition for fidelity first; use mathlib only, with an Apache-2.0 attribution.

`research/interim-plan.md` §2 lists what pauses. If a change reaches into a frame that Tau Ceti will replace, leave it
and report it.

### C6. The grid map, what is left, and speed on the phone

From `TODO.md` (M10, and "Speed on the phone"):
- Draw only the cells in view, and put the current view into the address.
- Move the static table of the default view to its own page `/<atlas>/table/`, linked from the map.
- Bring TBT on `/`, `/classical-unstable/` and `/open/classical-unstable/` under 200 ms. The levers are
  `content-visibility`, the data module in bands, the grid in chunks, and no forced layout in `measure()`.
- Measure with Playwright under CPU throttling, before and after.

The home page's window of the grid is Konrad's decision: build it behind a flag, or leave it.

### C7. Accessibility, the larger findings

This package starts after the commit with the Modern Web Guidance quick fixes is pushed: it touches the same files. The
findings are the review's of 2026-12-21; once that commit is pushed, `TODO.md` lists them.
- **Headings out of `<summary>`:** `foldRow`, 237 cases on `/maps/`, `/dissent/` and `/notes/`. Use a heading with a
  button, the content `hidden="until-found"`, and `<details>` without JavaScript.
- **Accessible names for tables:** 349 tables have none; use `aria-labelledby` pointing at the heading before them.
- **Badge details in reach:** what was read, and when, is now only in `title`. Show it in a toggletip, or in the drawer.
- **Covered content:** `inert` on what the drawer covers on narrow screens.
- **Scrolling:** `tabindex` and a visible edge for scrolling tables, `pre` and displayed formulas.
- **Phones:** narrow columns that break words, and tap targets under 24 px.

Cover each change in `web/e2e/smoke.spec.mjs`.

### C8. For machines: data files and structured data

From `TODO.md`:
- JSON for the 163 stem and classical sphere pages.
- `/lean/statements.json` with all statements; each target with its own declaration; the targets without a statement
  in a list of their own.
- Structured data of tables and atlases: version, dates, keywords, a `DataDownload` with name and size, and a
  `DataCatalog` on `/data/`.
- Scripts and styles with a hash in their names. The `immutable` header that goes with them is in the server repo, not
  here: say so in the hand-back.
- CSV and LaTeX of a grid, and table pages in Toda's n×k layout.

### C9. Public text without working notes; competing pages

From `TODO.md`:
- Take task and decision numbers, "Entered on Konrad's word", file hashes, dpi and unlinked item ids out of the data's
  notes, or rephrase them. Then add a build check that keeps them out. Change the wording only, never the mathematics.
  Where a note's meaning is unclear without its source, leave it and list it.
- Name competing pages by their source and link them to each other: Hatcher p. 339 and Toda 1962; the two Mimura–Toda
  pages; Mimura against Mimura–Mori–Oda.
- `firstAppearance`, the code part: the citation marked original, else the oldest work cited. Which work is the
  original is data work for Konrad's machine.

### C10. Data from arXiv: the stable stems over ℝ and over 𝔽_q

The M4 imports in `TODO.md`:
- Belmont–Isaksen, *ℝ-motivic stable stems* (arXiv 2001.03606).
- Wilson–Østvær, *Two-complete stable motivic stems over finite fields* (arXiv 1601.06398).

Rules:
- Transcribe tables only, never charts (rule of 2026-12-08). If a range exists only as a chart, leave it out and say
  so.
- Read every value at its locator and log it.
- A disagreement with what the atlas has becomes a Dissent entry, and the atlas follows the later source.
- Over 𝔽_q, Asok–Bachmann–Hopkins hold only after the characteristic is inverted (their Remark 2), and the atlas has no
  rule for that. Stop at the rule and report rather than invent one.

### C11. A second reader for the fixed points on s = 2w

From `TODO.md`: `dugger_isaksen_2017_split_citation` and the rule `fixed_points_split_2w`.
- For 8 ≤ w ≤ 30, read again what the earlier session left out: $\bar\sigma^2=\nu^2\kappa_1$, $\eta_4^2=0$, the two
  Ext computations, and the generators. The source is Dugger–Isaksen, arXiv 1603.09305, and the citations it names
  where they are on arXiv.
- Record what was read. A step that needs a source not on arXiv stays open, with that source named.

### C12. The engine onto `domain.py`, its tests, bounds without a value

From `TODO.md` (Code):
- SPEC §15 M9: move `model.candidates`, `resolve` and transport from the plain data onto `scripts/atlas/domain.py`.
- Then the property tests left from 2026-12-17. In `model.py`, 10 of 45 planted errors went unnoticed. In
  `sequences.py`, two cases are not built: an unproved candidate that ranks first, and different bases.
- The schema: a `proved` item may carry bounds without a value. That moves the image of J's summand family, and the
  other 14 items labelled "bound only", to `proved`.

The write path uses this code: say so in the hand-back, since it needs `site/deploy-app.sh` after the merge. Run C12
alone against C3 and C4 if they change files in `scripts/atlas/`.

### C13. The efforts register

From `TODO.md`:
- Reconfirm the 34 records marked partly unconfirmed.
- Add the four that have no https source yet: Reichert's ∞-groupoids, LFTCM 2022 Hopf, Dugger's motivic Ext and the
  Curtis–Tangora tables.
- Refresh the pull requests listed as open.

Read the web pages only; download nothing.

### C14. Figures and technique pages from what the atlas has

From `TODO.md`:
- A figure on `/notes/`: the orders of the image of J per prime against the stem, computed from the data.
- A figure on the home page: the Hopf fibration, or the stem-k diagonal of the grid.
- A classical section on Hopf fibrations that links the four notes on `/notes/`.
- `/techniques/` in teaching order (Freudenthal, Hopf, Serre, EHP, Adams, ANSS), with Toda's cells tagged EHP.

Mathematical prose cites only what the atlas already cites at a locator. Anything new (the Hurewicz page, an overview of
the spectral sequences) waits for a source.

### C15. A copy anyone can keep (M14)

From `TODO.md`:
- Per release, a zip of the built site that any static server serves from a subfolder, with relative links and the
  footer "archived copy of vX.Y.Z, commit …".
- One A4 PDF per page, and each atlas grid as a PDF on a page size computed from the grid (Playwright).
- A page "Keep a copy", linked from About and the footer.

The program writes the files. Attaching them to a release and Zenodo are Konrad's.

## 4. What stays on Konrad's machine, and why

Needs his library or a source not on arXiv:
- I1.1 (W2: the elements of stems 0–20, from Ravenel 2003 and Toda 1962).
- The G₂ item of I1.2 (Mimura 1967).
- The groups acting on spheres and the exceptional groups (Oda, Kachi, Furukawa, Mimura's Handbook chapter).
- `KadamsQ` (Mazza–Voevodsky–Weibel).
- Numerology from Ravenel's book.
- `finite_cd_level_4` (Lam, Serre).
- The rational stems over Spec ℤ (Borel, Soulé, Weibel).
- The literature campaign (its state and cache are local).

Needs Konrad's decision first: the open items in `TODO.md` under "Needs Konrad", the J-homomorphism sign (§7.2 of
`lean-refactoring.md`), the Ext pages (D1, D4–D8), and the motivic groups (G7).

Paused by the interim plan, not by the cloud: proofs on the frames Tau Ceti will replace (the C₂ and motivic items
in `TODO.md`).

Outside the repository: the server repo items, Search Console, the GitHub settings, every push to `main` and every
deploy.

Later, and alone: the Verso docstrings (V). They touch every Lean file, after the pin has moved past mathlib's switch.

## 5. Running them

**Order.**
- C2 first, since Konrad's reply to Robin Carlier links it.
- Then these can run together, because their files are apart: C1, C3, C6, C10, C12 and C13.
- C4 after C3, or beside it with the generator split between them.
- C7 after the quick-fix commit is pushed.
- C5, C8, C9, C11, C14 and C15 whenever there is room.

**Integration on Konrad's machine.** Fetch each `cloud/<package>` branch and merge it, one at a time, by its full ref
(`refs/remotes/origin/cloud/…`). After each merge:
- `uv run python scripts/fmt_atlas.py data/atlas.yaml` when the data changed;
- the full `./check.sh`;
- after Lean proofs, `scripts/lean_bookkeeping.py`;
- `node web/og.mjs` when descriptions or cells changed;
- `scripts/status_numbers.py`;
- one CHANGELOG entry per batch.

Then push and deploy, on Konrad's word.
