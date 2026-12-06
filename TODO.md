# TODO

Open tasks only. Finished work goes to `CHANGELOG.md`. The order of work is `DEVELOPMENT_PLAN.md` §2:
M10–M12 (going public), M13 (submissions), M14 (data); the sections below follow it.

## M10 — Ready to show

- [ ] Pages of sane size: the grid data out of the HTML into one cacheable JSON per atlas (`/` is 19.6 MB, 15 MB
  of it inline `grid-data`), and `/` no longer a copy of `/classical-unstable/`; no HTML page above 2 MB.
- [ ] End-to-end smoke on the `SPHERES_WRITE=0` tree as deployed (CI and `check.sh` test only the tree with the
  write path).
- [ ] Console labels in words, or with tooltips that link to the legend on `/conventions/` ("sh", "✓*",
  "Coeff. ∧ₚ", "Highlight primary only / primary + contributory").
- [ ] An index page of the source tables (39, reachable only item by item today) and a "what's new" page from the
  CHANGELOG.
- [ ] The image of J's family shows "open / unknown" on cells whose group is known: the status belongs to the
  group, not to the summand.
- [ ] Konrad: review the seed (`expert_reviewed`), first `abh_first_stem_punctured` (quoted clause "which is an isomorphism if j ≥ d − 3"), `pi_3_2_of_s_2_1` and `hopf_iso` (consequences drawn by the atlas).
- [ ] Konrad: a first review sample beyond the seed (one table per atlas, the maps); the site says what is reviewed.

## M11 — Ready to publish the repository (PLAYBOOK §5.10)

- [ ] Secret scan of the whole history (gitleaks or similar; downloading the tool needs Konrad's word).
- [ ] Operational notes out of the repository: `docs/server/` to the server repo (or out of git); local paths
  (home directory, library, external disk) out of CLAUDE.md, SPEC, `research/literature/README.md`, the
  literature skill, `site/deploy*.sh` and `docs/VERIFICATION.md` (a library copy by title and SHA-256).
- [ ] Konrad decides: rewrite the history to drop those paths and notes, or publish it as it is.
- [ ] Konrad decides: rename the Lean library and namespace `MotivicAtlas` (with the schema's file pattern)
  before anyone cites declaration names; the server patch 0003 still pushes to `motivic-sphere-atlas.git`.
- [ ] Release metadata: `CITATION.cff`, `.zenodo.json` (dataset; CC BY 4.0 data, MIT code), third-party notices
  (KaTeX and its fonts, the locked dependencies), tags `vMAJOR.MINOR.PATCH` with the tag shown on the site.

## M12 — Public

- [ ] Leave staging after M11: `STAGING=0` here and `spheres_noindex: false` in the server inventory, on Konrad's word.
- [ ] Konrad: make the GitHub repository public and link it to Zenodo; then tag `v1.0.0`, and the DOI goes into
  README, `CITATION.cff` and the about page.
- [ ] Konrad: the announcement (where, when).

## M13 — Submissions

- [ ] Design pass with Konrad: what the "upvote/downvote" idea adds to the ✓/⚑ votes (what is voted on, what the
  counts show and where, whether votes rank open cells or the review queue, abuse limits); then build it, with tests.
- [ ] Decide: `spheres.db` in a backup or not (votes and pending submissions exist only there; a backup would keep e-mail addresses longer than the six months the privacy notice promises).
- [ ] Decide: split the site build out of the unit that holds the deploy key (a malicious package in the locked set could push to the repo during a build); needs a change in `service/publish.py` and the role.
- [ ] Write path go-live (SPEC §14; server TODO B57), in this order, each on Konrad's word: review the new privacy text and Impressum line (Claude API paragraph: Anthropic's DPA/SCC wording); vault entries `spheres_mod_hash` and `spheres_anthropic_key`, `spheres_write: true`, `make site TAGS=spheres,web,restic`, the GitHub deploy key (steps 3–4 in `docs/server/README.md`); `site/deploy-app.sh` (dry run first); `DEPLOY_MODE=rebuild` in `site/deploy.local.env` and a rebuild request; one real "Draft with Claude" on a test submission (costs up to $1.50) and a check of `/mod/ledger`; then the Playwright smoke against the live origin, plus a manual submit and vote there.
- [ ] CAPTCHA or similar for submissions once spam appears (Konrad: "at some point, not now").
- [ ] Comments on statements beyond the doubt resolution (admin-only for now, SPEC §14.3).

## M14 — Data, and the rest

Also the work that runs alongside the milestones (M9, Lean, efforts).

### Needs Konrad

- [ ] formal-conjectures (efforts `formal_conjectures_*`): contributing needs a Google CLA signed by Konrad and an issue first. Candidates: a referencing PR for `Millennium/Poincare.lean` (Behrens–Hill–Hopkins–Mahowald 2020, Isaksen–Wang–Xu 2023 as sources of `smooth_known_cases`); a new file for the Barratt–Mahowald exponents of odd spheres; the open stable stems as `@[question value]` items (ask on the #Formal-conjectures Zulip channel first whether they want value questions). Contact for both formal-conjectures and the Tau Ceti homotopy roadmaps: Paul Lezeau. Tau Ceti's roadmap job board could take "Toda's stable stems through 19, cell by cell" with atlas ids as the acceptance list. Details: the formalization register of 2026-12-05 (scratchpad, not in git).
- [ ] Papers to obtain for the literature campaign: 8 left after Konrad's batches of 2026-12-06 (Oda 1979, Tangora 1970, Smith's series, Oka 1975/1977, Thomas–Zahler 1976, Liulevicius's Memoir, Barratt–Jones–Mahowald 1983, and the lower-priority rest), in `research/literature/for-konrad-pdfs.md` (local), section B; section C maps the received files to campaign ids. No page needs Konrad's eyes: every page called "garbled" has a legible image (Mahowald's Memoir 72 Table 4.2 too; its layout, not the scan, defers lead L087).
- [ ] Problem statuses from C-25/D-18, as entered unless Konrad says otherwise: `morel_rational_witt_cohomology_conjecture` is `proved` on DFJK's word (Morel's form uses Nisnevich cohomology of $S$, theirs Zariski cohomology of $S_\mathbb{Q}$; not compared); `smooth_models_of_motivic_spheres` is `partly` as of ADF v3 (2015), later work on their Conjecture 2.3.3 not searched. DFJK's introduction (p. 9) prints the Adams weight as $(n)$, Corollary 6.2 as $(i)$: an erratum entry only if wanted.

### Data

- [ ] Literature campaign: run `/literature` sessions (`research/literature/README.md`); verify proposals before applying them.
- [ ] Étale atlas: model Galois weights over finite fields.
- [ ] $C_2$-unstable atlas: first sourced values (equivariant degree; low stems).
- [ ] Maps marked `unverified` (real realization, complex/real realization of stable stems, fixed points and underlying on the unstable side): read a source at a locator.
- [ ] Import more published tables. Isaksen–Wang–Xu tabulate no $\mathbb{C}$-motivic groups (arXiv 2001.04511v3 and 2001.04247v1: Ext generators,
  differentials, hidden extensions and charts only), so their $\mathbb{C}$-motivic stems need the atlas's own reading of
  the $E_\infty$ charts, a derivation rather than a transcription: wait for the range rule (Stable-range imports, M4).
  Dugger–Isaksen's Table 1 is complete in the atlas. The $C_2$-stable rows $w=15,16$ (stems $14\leq s\leq23$) have no
  value yet: Guillou–Isaksen's charts would give the 2-completed groups (`gi_c2_stable_stems` stops at $w=14$).
- [ ] Explicit rational stems over Spec ℤ (proposal in queue package C-25): with Borel 1974 ($K_j(\mathbb{Z})\otimes\mathbb{Q}$) and Soulé 1979
  (Adams weight of the Borel classes) read at a locator, DFJK Cor. 6.2 gives $\pi_{-1,-(2k+1)}(\mathbb{1}_\mathbb{Z})\otimes\mathbb{Q}\cong\mathbb{Q}$
  for $k\geq1$ and $0$ at every other cell with $m\geq1$. Neither source is on arXiv (Weibel's K-theory handbook chapter would do).
- [ ] Enter the values the modelling of 2026-12-05 made possible, each after reading its source at the locator:
  Ormsby 2011 (bounds over `p_adic_field`, residue characteristic odd), Asok–Fasel–Hopkins Theorem 5.3.3 (a rationalized
  family).
- [ ] `p_adic_field` (SPEC §13.18): review the items that require `nonreal`, `cd_le_2` or `finite_cd_level_4`, then give
  the base those properties.
- [ ] ABH first stem below $r=d-3$ (15 cells opened on 2026-12-05): read Röndigs–Spitzweck–Østvær at a locator for the
  quotient $\pi_{-3,-4}f_0\mathrm{KQ}$ and enter what is known there as bounds.
- [ ] RSØ in characteristic $p$: the $\Lambda=\mathbb{Z}[1/p]$ version of the first stem (entries are over characteristic 0 now).

- [ ] Numerology (Konrad, 2026-12-06: a "why" for every number in the stable stems): still without one are the
  3-primary classes from stem 31 on (36, 37, 38, 40, 42, …; Ravenel's Table A3.4 names them), most 2-primary summands
  outside the image of J and the $\mu$ family ($\mathbb{Z}/8$ in 18, 20, 44; $\mathbb{Z}/4$ in 34, 38, 40, 60; the
  many $\mathbb{Z}/2$: Adams spectral sequence, tmf where a source says so). (The image of J's status label is
  under M10.)
- [ ] Frontier (`scripts/frontier.py`, searches in `research/literature/frontier-searches.yaml`): the first 32 cells searched were nearly all gaps of the atlas itself, not of the literature. Fix: tables whose stated range exceeds their cells (`dugger_isaksen_c_motivic_mw_stems_3_4` has no cell at (−1,−4); `dugger_isaksen_r_motivic_negative_stems` states every s < 0 but stops at weight −5); contraction families that stop after one step (π_{b+1,b}(P¹) = W for b ≥ 3, Morel 2012 Cor. 6.34, Lemma 1.48); Guillou–Isaksen 2024 Tables 12.1, 13.1, 13.2 for the C₂ cells (15,12), (16,12), (17,12) and Belmont–Isaksen 2022 for (15,8); tom Dieck, *Transformation Groups* II.4 for the C₂ self-maps of low fixed dimension. Then the next cells of the list.
- [ ] `freudenthal_range` rule: turn ABH's weak-cellular estimate (Thm 1 / 6.3.1) into a range of cells, with a reading recorded in `docs/VERIFICATION.md`.
- [ ] Check the follow-up literature for `pi1_s1_gm_open` (Asok–Wickelgren–Williams 2017 and later) and for the Spec ℤ cells (Schmidt–Strunk 2018; unstable connectivity over Dedekind bases).
- [ ] Source GW and W of ℝ and 𝔽_q at a locator (Lam), or drop those evaluations.
- [ ] Realization maps marked `unknown` (real realization of η and of the degree; stabilization maps): find statements.
- [ ] ABH Thm 7.2.2(1)–(2): read the PDF itself (text extraction garbled the indices) and add entries.
- [ ] Stable-range imports (M4): over ℂ Isaksen–Wang–Xu, over ℝ Belmont–Isaksen, over 𝔽_q Wilson–Østvær, once the range rule exists.
- [ ] Conditional entries: none yet; add one where a source proves something conditionally.
- [ ] Errata (SPEC §13.14): the slips of the Bielefeld/NUS web table at $\pi_{25}(S^7)$ and $\pi_{17}(S^9)$ need a reference record for the page first (its year is unknown).

### Code

- [ ] SPEC §15 M9: derivations as Lean certificates, with the engine (`model.candidates`, `resolve`, transport) moved from the plain data onto `scripts/atlas/domain.py`.
- [ ] Lean statements still missing (SPEC §15.5): `F^A1(1)` needs a placeholder for sheaves of non-abelian groups; the Spec ℤ entries need placeholders over a base scheme.
- [ ] Site: the drawer of a cell shows no Lean statement yet (the `/lean/` page and the item pages do, SPEC §5.5); and the `.lean` files are not linked, since the repository is private.
- [ ] Efforts (SPEC §13.17): reconfirm the 34 records marked partly unconfirmed; add the four the register could not source with an https URL (Reichert's ∞-groupoids, LFTCM 2022 Hopf, Dugger's motivic Ext, the Curtis–Tangora tables); refresh the open pull requests now and then.
- [ ] Technique `adams_conjecture`: add `Adams1963` to its references (label "Adams 1963; proved by Quillen, Sullivan").

- [ ] Lean, PaperLib reused without depending on it (efforts `paperlib_*`, `research/lean-paperlib-comparison.md`):
  mirror its `adamsDenom` to kernel-check `adams_m` for $s=4,\dots,22$ (mathlib only, Apache-2.0 attribution); define
  `ContainsQuadClosedSubfield` in mathlib; a mirror of its stable stem needs a reduced suspension first. Each
  definition is read for fidelity before it is mirrored (PaperLib is machine-generated).
- [ ] Lean: mathlib asks for the `module` keyword in importing files (warning only); adopt when stubs need `public` exports.
- [ ] CI on the owner's runner `ci-eu` (needs the runner line in `ci-server` first, PLAYBOOK §3.7).
- [ ] PLAYBOOK: add this project's row to §1 and its column to §4, and a §7 entry.
