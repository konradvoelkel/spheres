# TODO

Open tasks only. Finished work goes to `CHANGELOG.md`. The order of work is `DEVELOPMENT_PLAN.md` §2:
M10 (the site), M11 (the repository), M12 (submissions), M13 (data, as much as possible), M14 (public, DOI); the
sections below follow it.

## M10 — Ready to show

- [ ] Konrad: the logo (`web/assets/logo.svg`, drawn by `scripts/logo.py`) and the preview images (`web/assets/og/`).
  Still to make: a raster rendering of the logo (Konrad: improved by a diffusion model, from the SVG), and from it
  `apple-touch-icon.png` (180 px) and a square avatar for the repository.
- [ ] Preview images after an accepted contribution: the server rebuilds without a browser, so a changed low-index
  cell keeps the old card until `node web/og.mjs` runs here (`check.sh` then fails until it does).
- [ ] Server (role `spheres`, server repo): `/assets/data/*` may be cached for good (`Cache-Control: public,
  max-age=31536000, immutable`): the names carry a hash of the content. Today they are revalidated like every page.
- [ ] End-to-end smoke on the `SPHERES_WRITE=0` tree as deployed (CI and `check.sh` test only the tree with the
  write path).
- [ ] At each release tag: an entry in "What's new" (`web/content/news.md`, readers' terms) and `version` and
  `date-released` in `CITATION.cff`; at `v1.0.0` the first entry loses "not yet released".
- [ ] The grid map (SPEC §13.28), what is left: draw only the cells in view; the current view in the address. The
  static HTML table of the default view (in the atlas page since M10's page size, each value also as plain text)
  moves to its own page `/<atlas>/table/`, linked from the map, for readers without JavaScript and for language
  models, beside `atlas.json`.

## M11 — Ready to publish the repository (PLAYBOOK §5.10)

- [ ] Secret scan of the whole history: gitleaks, the pinned release binary from GitHub checked against the
  release's checksums file, unpacked in the scratch directory and run over all refs (download approved 2026-12-06).
  The run of 2026-12-06 covered the history up to `a02f4c4` (empty report); run it again over all refs on the day.
- [ ] Right before going public (M14), after the scan: `git filter-repo` drops `docs/server/` and the local path
  strings from the history (decided 2026-12-06). The rehearsal of 2026-12-06 is stale: redo it on the day, after the
  session branches and worktrees are merged or dropped, with `v0.1.0` moved along and the cited commit ids remapped;
  push the result to a new repository (the old one renamed, private), with a new deploy key for the publisher
  (`research/going-public.md` §3 B).
- [ ] Pull requests (`research/going-public.md` §1; `CONTRIBUTING.md`, the templates and `CODEOWNERS` are in place):
  Konrad decides the licence of what a pull request adds (`CONTRIBUTING.md` is written for CC0 1.0 for data, as the
  form, and MIT for code).
- [ ] A CI guard for pull requests, `scripts/check_levels.py` (step in `ci.yml`, a test): fails when an item's
  `verification.level` rises between the merge base and the head.
- [ ] Release metadata still missing: `.zenodo.json` (dataset; CC BY 4.0 data, MIT code).

## M12 — Submissions

- [ ] Konrad: moderators (suggested: Konrad alone) and the go-live test draft (suggested: one, at go-live),
  questions 16 and 20.
- [ ] Write path on the staging site, switched on 2026-12-06 (server TODO B57): the live checks (page shows vote
  and submit, `/mod` login, a vote and a doubt through moderation, a test submission rejected), then one real
  "Draft with Claude" on Konrad's word (up to $1.50) and a check of `/mod/ledger`, then the Playwright smoke
  against the live origin. Konrad: review the new privacy text and Impressum line (Claude API paragraph:
  Anthropic's DPA/SCC wording).
- [ ] The Anthropic API key is hAInrich2's for now; Konrad wants a separate key for spheres eventually (server
  vault `spheres_anthropic_key`, then `make site TAGS=spheres`).
- [ ] Later (Konrad, 2026-12-06: "we can later split keys, not now"): split the site build out of the unit that
  holds the deploy key (a malicious package in the locked set could push to the repo during a build); needs a
  change in `service/publish.py` and the role. Once the repository takes pull requests, before the first outside
  code pull request is merged: a merge runs its scripts and lockfiles in that unit (`research/going-public.md` §1).
- [ ] Before going public (M14): a new `/mod` password (the current one is for staging).
- [ ] CAPTCHA or similar for submissions once spam appears (Konrad: "at some point, not now").
- [ ] Comments on statements beyond the doubt resolution (admin-only for now, SPEC §14.3).

## M13 — Data, and the rest (before going public)

Also the work that runs alongside the milestones (M9, Lean, efforts).

### Needs Konrad

- [ ] formal-conjectures (efforts `formal_conjectures_*`): contributing needs a Google CLA signed by Konrad and an issue first. Candidates: a referencing PR for `Millennium/Poincare.lean` (Behrens–Hill–Hopkins–Mahowald 2020, Isaksen–Wang–Xu 2023 as sources of `smooth_known_cases`); a new file for the Barratt–Mahowald exponents of odd spheres; the open stable stems as `@[question value]` items (ask on the #Formal-conjectures Zulip channel first whether they want value questions). Contact for both formal-conjectures and the Tau Ceti homotopy roadmaps: Paul Lezeau. Tau Ceti's roadmap job board could take "Toda's stable stems through 19, cell by cell" with atlas ids as the acceptance list. Details: the formalization register of 2026-12-05 (scratchpad, not in git).
- [ ] Papers to obtain for the literature campaign: 8 left after Konrad's batches of 2026-12-06 (Oda 1979, Tangora 1970, Smith's series, Oka 1975/1977, Thomas–Zahler 1976, Liulevicius's Memoir, Barratt–Jones–Mahowald 1983, and the lower-priority rest), in `research/literature/for-konrad-pdfs.md` (local), section B; section C maps the received files to campaign ids. No page needs Konrad's eyes: every page called "garbled" has a legible image (Mahowald's Memoir 72 Table 4.2 too; its layout, not the scan, defers lead L087).
- [ ] Isaksen–Wang–Xu's 2023 table against the 2020 survey (decisions 36–37, local sheet): stem 40 (open Dissent entry
  `iwx_stem_40_two_versions`; the 2023 value agrees with Ravenel and Kochman), and stems 84, 86, 87, which the 2023 table
  narrows (87 determined). Before entering: a check that no later paper revises 84–87.
- [ ] Problem statuses from C-25/D-18, as entered unless Konrad says otherwise: `morel_rational_witt_cohomology_conjecture` is `proved` on DFJK's word (Morel's form uses Nisnevich cohomology of $S$, theirs Zariski cohomology of $S_\mathbb{Q}$; not compared); `smooth_models_of_motivic_spheres` is `partly` as of ADF v3 (2015), later work on their Conjecture 2.3.3 not searched. DFJK's introduction (p. 9) prints the Adams weight as $(n)$, Corollary 6.2 as $(i)$: an erratum entry only if wanted.

- [ ] Lean proof campaign (`research/lean-proof-campaign.md` §5, a proposal): should Claude draft a `TauCetiRoadmap`
  pull request (Freudenthal first, named targets with atlas ids) for Konrad to open under his name; should a watch list
  matching declarations at each TauCeti tag, in CI or on demand; may the generator emit proofs for cells of a known
  shape (an exception to SPEC §5.2's "human-owned below `ATLAS-PROOF`"); should an agent work TauCeti targets, and
  with what spending cap; should TauCeti be asked for roadmaps of Toda's tables and certified computations.
- [ ] Lean gaps (`research/lean-stacks-comparison.md` §4, §6): the build order for the 170 items without a statement
  (proposed: the 42 classical localized values with mathlib, then about 54 bounds as injective/surjective
  statements, then the 4 small renderings), and whether new motivic placeholders are welcome for the remaining
  about 63 (localized sheaves, products, six symbols).

- [ ] Leads pipeline (`research/leads-pipeline.md` §12; built 2026-12-07, nothing live): a GitHub machine user and its
  fine-grained token; a separate Anthropic key; both into the server repo's vault; repository settings (allow
  auto-merge; ruleset on `main` requiring `data-and-site`, `lean`, `leads-gate`; the four labels); `weekly.bot_login`
  in `scripts/leads/config.yaml` set to the machine user's login; then `site/deploy-app.sh` and `spheres_leads: true`
  in the server inventory (role steps prepared in the server repo, committed, not applied). The first real weekly run
  only on Konrad's word (it spends about $3.50); then `spheres_leads_pr: true`.
- [ ] Leads pipeline, open decision: its ledger shares `spheres.db` with the submissions (group `spheres` can read
  e-mail addresses); split the ledger into its own database (`service/store.py`, `service/mod.py`) or accept it.

### Data

- [ ] The 2026 resolution release (effort `resolution_lean_2026`, note `beyond_char_p_inverted_and_resolution_2026`):
  watch for the human-written preprints and for an audit of the Lean definitions and axioms (`#print axioms` on the main
  theorems; whether `IsRegularSemistable`, the blowup and quasi-excellence definitions say what the overview says).
  Read the release page itself; on 2026-12-07 it sat behind a bot check, so authorship and the LLM exposition are
  known only second hand. Then move the effort on from `announced`, and look again for a source that derives integral
  characteristic-$p$ values from resolution. None does today, and Bachmann–Hopkins 2026 already remove Hopkins–Morel's $[1/p]$.
- [ ] Literature campaign: run `/literature` sessions (`research/literature/README.md`); verify proposals before applying them.
  The author crawl stops (Konrad, 2026-12-06); instead, once a month, look on arXiv (math.AT, math.AG, math.KT) for new papers on
  homotopy groups of spheres in the atlases' theories and triage them. Next look: early January 2027.
- [ ] Étale atlas: model Galois weights over finite fields.
- [ ] $C_2$-unstable atlas: first sourced values (equivariant degree; low stems).
- [ ] Maps without a source: `stab_motivic` and `underlying_c2_unstable` (definitions; read one at a locator). Not read:
  Panin–Pimenov–Röndigs, the construction of the stable complex realization that Heller–Ormsby follow.
- [ ] Import more published tables. Isaksen–Wang–Xu tabulate no $\mathbb{C}$-motivic groups (arXiv 2001.04511v3 and 2001.04247v1: Ext generators,
  differentials, hidden extensions and charts only), so their $\mathbb{C}$-motivic stems need the atlas's own reading of
  the $E_\infty$ charts, a derivation rather than a transcription: wait for the range rule (Stable-range imports, M4).
  Dugger–Isaksen's Table 1 is complete in the atlas. The $C_2$-stable rows $w=15,16$ (stems $14\leq s\leq23$) have no
  value yet: Guillou–Isaksen's charts would give the 2-completed groups (`gi_c2_stable_stems` stops at $w=14$).
- [ ] Explicit rational stems over Spec ℤ (proposal in queue package C-25): with Borel 1974 ($K_j(\mathbb{Z})\otimes\mathbb{Q}$) and Soulé 1979
  (Adams weight of the Borel classes) read at a locator, DFJK Cor. 6.2 gives $\pi_{-1,-(2k+1)}(\mathbb{1}_\mathbb{Z})\otimes\mathbb{Q}\cong\mathbb{Q}$
  for $k\geq1$ and $0$ at every other cell with $m\geq1$. Neither source is on arXiv (Weibel's K-theory handbook chapter would do).
- [ ] Enter the value the modelling of 2026-12-05 made possible, after reading its source at the locator:
  Asok–Fasel–Hopkins Theorem 5.3.3 (a rationalized family).
- [ ] Toda's Part I (1965) and Part II (1966) disagree at two 3-primary cells, $\pi_{35}(S^5)$ and $\pi_{35}(S^3)$ (open
  Dissent entry `toda_1965_1966_three_primary_stem_30_32`; the atlas keeps Part II). A modern 3-primary unstable table
  would settle it: Toda, *Unstable 3-primary homotopy groups of spheres*, Econoinformatics 29 (Himeji Dokkyo Univ.,
  2003), stems up to 80; a scan is on Ravenel's Rochester page (`otherpapers/Toda03-ocr.pdf`), not yet fetched.
- [ ] `p_adic_field` (SPEC §13.18): review the items that require `nonreal`, `cd_le_2` or `finite_cd_level_4`, then give
  the base those properties.
- [ ] ABH first stem below $r=d-3$ (15 cells opened on 2026-12-05): read Röndigs–Spitzweck–Østvær at a locator for the
  quotient $\pi_{-3,-4}f_0\mathrm{KQ}$ and enter what is known there as bounds.
- [ ] RSØ in characteristic $p$: the $\Lambda=\mathbb{Z}[1/p]$ version of the first stem (entries are over characteristic 0 now).

- [ ] Numerology (Konrad, 2026-12-06: a "why" for every number in the stable stems): still without one are the
  3-primary classes from stem 31 on (36, 37, 38, 40, 42, …; Ravenel's Table A3.4 names them), most 2-primary summands
  outside the image of J and the $\mu$ family ($\mathbb{Z}/8$ in 18, 20, 44; $\mathbb{Z}/4$ in 34, 38, 40, 60; the
  many $\mathbb{Z}/2$: Adams spectral sequence, tmf where a source says so).
- [ ] Frontier (`scripts/frontier.py`, searches in `research/literature/frontier-searches.yaml`): the first 32 cells searched were nearly all gaps of the atlas itself, not of the literature. Fix: tables whose stated range exceeds their cells (`dugger_isaksen_c_motivic_mw_stems_3_4` has no cell at (−1,−4); `dugger_isaksen_r_motivic_negative_stems` states every s < 0 but stops at weight −5); contraction families that stop after one step (π_{b+1,b}(P¹) = W for b ≥ 3, Morel 2012 Cor. 6.34, Lemma 1.48); Guillou–Isaksen 2024 Tables 12.1, 13.1, 13.2 for the C₂ cells (15,12), (16,12), (17,12) and Belmont–Isaksen 2022 for (15,8); tom Dieck, *Transformation Groups* II.4 for the C₂ self-maps of low fixed dimension. Then the next cells of the list.
- [ ] `freudenthal_range` rule: turn ABH's weak-cellular estimate (Thm 1 / 6.3.1) into a range of cells, with a reading recorded in `docs/VERIFICATION.md`.
- [ ] Check the follow-up literature for `pi1_s1_gm_open` (Asok–Wickelgren–Williams 2017 and later) and for the Spec ℤ cells (Schmidt–Strunk 2018; unstable connectivity over Dedekind bases).
- [ ] Source GW and W of ℝ and 𝔽_q at a locator (Lam), or drop those evaluations.
- [ ] Realization maps marked `unknown` (real realization of η and of the degree; stabilization maps): find statements.
- [ ] ABH Thm 7.2.2(1)–(2): read the PDF itself (text extraction garbled the indices) and add entries. The ranges look
  wrong: (1) says $d\geq0$, (3) says $d\geq2$ but its proof uses Theorem 7.2.1 ($d\geq4$); the $d=2$ cells of
  `abh_first_stem_s3` rest on (3) alone (Konrad's decision 38, local sheet).
- [ ] Stable-range imports (M4): over ℂ Isaksen–Wang–Xu, over ℝ Belmont–Isaksen, over 𝔽_q Wilson–Østvær, once the range rule exists.
- [ ] Conditional entries: none yet; add one where a source proves something conditionally.
- [ ] Errata (SPEC §13.14): the slips of the Bielefeld/NUS web table at $\pi_{25}(S^7)$ and $\pi_{17}(S^9)$ need a reference record for the page first (its year is unknown).

### From the UX reviews with twelve personas (2026-12-06 and 2026-12-07; findings in the local `UX-REVIEW-2026-12-0[67].md`)

Display (correctness first):
- [ ] Rationalized values $K^{(1)}_j\otimes\mathbb{Q}$ over a field (2,017 links from the motivic unstable atlas, and
  the cells of `dfjk_rational_stems_*` in weight −1) still print unevaluated: they vanish for $j\neq1$ since
  $H^n(k,\mathbb{Q}(1))=0$ for $n\neq1$ (π_{14,−1}(𝟙_ℂ)⊗ℚ = K_16^{(1)}(ℂ)⊗ℚ = 0). Needs a data change: a rule or an
  evaluation for the symbol `KadamsQ`, read at a locator (Mazza–Voevodsky–Weibel, Theorem 4.1, or the like). In
  higher Adams weight the vanishing for $n\leq0$ is Beilinson–Soulé, a conjecture over general fields.
- [ ] Konrad: π^s_23 now shows its summands by prime (ℤ/16⊕ℤ/8⊕ℤ/2⊕ℤ/9⊕ℤ/3⊕ℤ/5⊕ℤ/7⊕ℤ/13, eight lines in a grid cell);
  the invariant factors ℤ/65520⊕ℤ/24⊕ℤ/2, as Toda's and Ravenel's tables write it, would be three. Keep the order by
  prime, or show invariant factors where every summand is cyclic?

Finding one's way:
- [ ] Drawer: "Why this number: N notes ↓" under Source (the notes start about 2,270 px down); carry the line "Written
  by Claude from the cited passages" into the drawer's notes.
- [ ] `/notes/`: the beginner notes (stem 0, stem 1, the Hopf invariant) first, or a "Start here" box; one figure
  (orders of the image of J per prime against the stem), and one on the home page (the Hopf fibration, or the stem-k
  diagonal of the grid).
- [ ] nLab links per atlas, map and technique (the concept map of the atlases and maps is on `/maps/` and the home page).
- [ ] `/open/`: fold the open-cells tables per atlas, with a count (the page is about 179,000 px tall on a phone, the
  open cells start near 31,000 px); a "Known parts" column (2-complete, rational) beside each open cell.
- [ ] A cell opened from a link (`#cell=2_30` at 1024 px) lands under the drawer: check this again with the grid map.
- [ ] `/refs/`: "Sources not yet seen" links the heading under the poster, so the poster is cut off above; put the
  anchor on the poster, and the poster nearer the top (it comes after 174 references).
- [ ] Base buttons with long labels ("p-adic field F (finite over Qₚ)", "field k of characteristic 2", "Spec ℤ₍ₚ₎, p>5
  prime" beside "char 0", "ℂ"): short labels, the long form as tooltip.
- [ ] Narrow table columns on a phone still break words ("Moti/vic, unst/able" in `/maps/`' "From → to", `/lean/`'s
  atlas column, item pages' "Cells shown"): shorter labels or a stacked layout below 40rem.
- [ ] Grid cells' `aria-label` names base ids ("W(perfect_field)", "GW(char0_field)"): use the base's label.
- [ ] The "proved in Lean" badge on item pages is not a link to their `#lean`; `/news/`, "What the first release will
  contain", names neither `/data/` nor the Lean proofs.
- [ ] Entry pages: "In the other atlases" collapsed, one line per map (π₅₁ repeats one rule 48×).
- [ ] `/techniques/`: a classical group in teaching order (Freudenthal, Hopf, Serre, EHP, Adams, ANSS); tag Toda's
  cells EHP. Classical console: "2-primary part" is a coefficient, not a base; motivic console: "char 2".
- [ ] The cell hash is `n_i` while the drawer says "i = 14, n = 6": document it in Conventions or accept `i,n`.

Citing and data (LMFDB, Belmans):
- [ ] Copy and print: KaTeX copy-tex (pasted values are TeX), CSV/LaTeX of a grid, table pages in Toda's n×k layout;
  copying table rows takes the vote buttons along ("✓ confirm 0 ⚑ doubt 0").
- [ ] `/data/classical-*-cells.json` files classical values under `"level": "sections"` (the pages no longer say so);
  rename only with a note in the data's changelog, since readers of the JSON may rely on it.
- [ ] About credits the classical stable table to Hatcher alone, though it is checked cell by cell against Toda
  pp. 186–189 (`/classical-stable/t/toda_stable_stems/`).

Lean and AI provers:
- [ ] `/lean/statements.json` with all statements; per target its own declaration (not "… and 74 more"); targets
  without a statement or with placeholders in a list of their own.
- [ ] Open problems with two stated alternatives (stems 70, 71, 82–87) as Lean statements.

Mathematics (to read before entering):
- [ ] `/conventions/`: a section on bases (SH(S) over Spec ℤ, ℤ₍ₚ₎; finite fields; char 2), "geometric fixed points
  Φ^{C₂}", "complex realization = Betti realization" (its map table still says "fixed points" and "complex
  realization" without either word).
- [ ] `/maps/`: citations for ℙ¹-stabilization, stable complex and real realization, unstable fixed points and the
  underlying map (Morel–Voevodsky 1999, Voevodsky ICM 1998, Bachmann 2018, …), read at their locators.

Needs Konrad:
- [ ] Dissent entries that rest on the atlas's own argument (Yiğit 2021; Asok–Wickelgren–Williams Conj. 5.2.10):
  whether the authors were told (the entries say "Argument drafted by Claude; not checked by a second reader").
- [ ] The motivic unstable page's start sphere: S^{1,1} (π₁,₁(S¹,¹) in view) instead of S^{3,2} is a one-line
  `default_target` change, but it breaks existing `/motivic-unstable/#cell=` links and smoke tests that assume S^{3,2}.

### Code

- [ ] Schema, with M9: let a `proved` item carry bounds without a value, so the image of J's summand family is
  `proved` instead of an open item labelled "bound only" (and the other 14 items labelled so).
- [ ] SPEC §15 M9: derivations as Lean certificates, with the engine (`model.candidates`, `resolve`, transport) moved from the plain data onto `scripts/atlas/domain.py`.
- [ ] Lean statements still missing (SPEC §15.5): `F^A1(1)` needs a placeholder for sheaves of non-abelian groups.
- [ ] Site: the `.lean` files are not linked yet, since the repository is private (once public, link each statement to its line).
- [ ] Efforts (SPEC §13.17): reconfirm the 34 records marked partly unconfirmed; add the four the register could not source with an https URL (Reichert's ∞-groupoids, LFTCM 2022 Hopf, Dugger's motivic Ext, the Curtis–Tangora tables); refresh the open pull requests now and then.
- [ ] Computational roadmap (named on the about page, not started): mark which items rest on a machine computation
  (minimal resolutions, Ext, computer-found differentials) and which on deduction alone, and which programs could
  produce certificates for them; then a page beside `/lean/`.

- [ ] Lean, PaperLib reused without depending on it (efforts `paperlib_*`, `research/lean-paperlib-comparison.md`):
  mirror its `adamsDenom` to kernel-check `adams_m` for $s=4,\dots,22$ (mathlib only, Apache-2.0 attribution); define
  `ContainsQuadClosedSubfield` in mathlib. Each definition is read for fidelity before it is mirrored (PaperLib is
  machine-generated).
- [ ] Lean on TauCeti (SPEC §5.4, `research/lean-tauceti-comparison.md` §3c): move the nightly tag when TauCeti's
  HomotopySpheres roadmap lands Freudenthal (3A.4; then `freudenthal_iso`, `freudenthal_edge`,
  `hopf_edge_suspension_iso` and $\pi^s_0\cong\mathbb{Z}$), the stems 0–6 (9.1–9.4) or the seventh stem (9A.1), and
  prove the matching cells (about 56 by the comparison).
- [ ] Lean CI: watch the first GitHub run of the TauCeti cache, keyed on the pins and on the imports of `TauCeti.lean`
  and `Companions.lean` (a miss builds TauCeti from source within the job's 60 minutes; then a hit, or a restore of
  the same pins when only the imports changed).
- [ ] Lean, the formalized Stacks project (`research/lean-stacks-comparison.md` §1): not a dependency; re-check when
  it publishes tags and an olean cache, or shares a mathlib commit with a TauCeti tag.
- [ ] Lean: mathlib asks for the `module` keyword in importing files (warning only); adopt when stubs need `public` exports.
- [ ] Konrad: drop "CI on the owner's runner `ci-eu`" (needs the runner line in `ci-server` first): once the
  repository is public, a fork's pull request would run as root there (PLAYBOOK §3.7).
- [ ] PLAYBOOK: add this project's row to §1 and its column to §4, and a §7 entry.

## M14 — Public (after M13)

- [ ] Leave staging after M13: `STAGING=0` here and `spheres_noindex: false` in the server inventory, on Konrad's word.
  With it an `/llms.txt` that points programs and agents at `/data/` and `atlas.json` (`research/data-api.md`).
- [ ] Konrad: make the GitHub repository public and link it to Zenodo; then publish `v1.0.0` as a GitHub release
  (Zenodo archives releases, not bare tags), and the concept DOI goes into README, `CITATION.cff` and the about page.
- [ ] Right after the flip (`research/going-public.md` §3 C): Konrad switches the GitHub settings (a ruleset on `main`
  without required checks, secret scanning and push protection, Dependabot, private vulnerability reporting, approval
  of fork workflows, allowed actions with SHA pinning, label `data`, description, homepage, topics); then
  `PUBLIC_REPO` in `site/site.env` (the pull-request path on `/contribute/` and About), the repository link in the
  README's "Contributing", and `SECURITY.md` names private vulnerability reporting.
- [ ] Konrad: the announcement (where, when).
- [ ] A copy anyone can keep (Konrad, 2026-12-06), so the atlas stays citable if the site goes away: per release a zip
  of the built site that any static server serves (relative links, so it works from a subfolder; footer "archived copy
  of vX.Y.Z, commit …"; canonicals to the original), one A4 PDF per page and each atlas grid as a PDF on a page size
  computed from the grid (Playwright, locally like the preview images; attached to the release, not committed); all of
  it in the Zenodo record beside `atlas.json` and the `/data/` files. A page "Keep a copy" (linked from About and the footer): unzip and
  serve, or clone, `uv sync`, build and run `service.dev` as an editable edition. Needs the page weight first: the
  built site is 419 MB, each atlas page inlines its whole prerendered grid (start page 20 MB HTML, about 0.5 MB
  gzipped); share the grid data between pages or load it per base and level.
