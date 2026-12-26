# TODO

Open tasks only. Finished work goes to `CHANGELOG.md`, decisions to `docs/DECISIONS.md`; the steps of a release are in
`docs/MAINTENANCE.md`. The sections follow the order of work: M10 (the site), M12 (submissions), M13 (data, as much as
possible), M14 (`v1.0.0`, DOI).

## M10 — Ready to show

- [ ] The logo improved by a diffusion model (Konrad), from the SVG; then redraw the raster icons from it
  (`web/icons.mjs`). No diffusion model is installed here: a model download needs Konrad's approval.
- [ ] Konrad: `web/assets/logo-1024.png` as the repository's avatar and social preview (GitHub settings).
- [ ] Preview images after an accepted contribution: the server rebuilds without a browser, so a changed low-index
  cell keeps the old card until `node web/og.mjs` runs here (`check.sh` then fails until it does).
- [ ] Preview images with the drawings (Konrad, 2026-12-23, for later): `web/og.mjs` draws a section's card with the area's drawing at full
  strength behind its name, for the ten areas of `web/lib/backdrops.mjs` and for Maps, whose drawing is still to be moved there; `/ext/` has no
  card of its own yet. The atlases keep their grids as cards. `--check` then has to notice a changed drawing too, and References and Ext change
  with the data: draw those from a fixed excerpt, or accept a redraw. The drawings were seen in Chromium on all ten pages, in
  Playwright's Firefox and WebKit on four, not on a Mac or an iPad.
- [ ] The grid map (SPEC §13.28), what is left: draw only the cells in view; the current view in the address. The
  static HTML table of the default view (in the atlas page since M10's page size, each value also as plain text)
  moves to its own page `/<atlas>/table/`, linked from the map, for readers without JavaScript and for language
  models, beside `atlas.json`.

### Search and phone (SEO audit of 2026-12-16, 80/100; local reports in `private/`)

- [ ] After the deploy: "Validate fix" in Search Console for the Dataset error (357 pages without `description`, Konrad).
- [ ] Search Console: 543 of 674 pages indexed on 2026-12-16, 39 of 127 stems; look again about 2026-12-30. Konrad, after the next deploy: "Request
  indexing" for the classical spheres S¹ to S⁵ and stems 1, 2, 7, 8, 10.
- [ ] Speed on the phone, the rest: `/` and `/classical-unstable/` block for about 0.6 s (a four times slowed processor; 1.3–1.5 s before the grid
  started with a corner, 2026-12-26), `/open/classical-unstable/` 0.2–0.3 s. What is left is the first layout of the table in the page and of the
  corner that replaces it, and the 6.5 MB data module (bands). Worked: TBT under 200 ms. The home page repeats 97 % of `/classical-unstable/`: a
  window of the grid there would do (Konrad decides).
- [ ] Extracted text: a superscript over a subscript (`.katex.ktx .ss`, 7,769 on 404 pages, e.g. $\pi^s_{21}$ in tables) still reads in pieces,
  since its `sup` and `sub` are blocks; `writing-mode: vertical-lr` on `.ss` joins the text but moved glyphs by up to 23 px (tried 2026-12-21).
  The single marks (`u.tx`) read whole since 2026-12-21. The 480 formulas KaTeX renders read about three times.
- [ ] `/open/` for language models: a Markdown twin linked
  from the page and `llms.txt`; `/open/classical-unstable/` (1.15 MB) split by sphere or stem range; titles of
  `open_unknown` entries that state a theorem renamed to name the group (data, Konrad's call).
- [ ] Working notes in public text, what is left (task and decision numbers, file hashes, unlinked item ids): out of the data's notes or
  rephrased, and into the pattern of `tests/test_public_notes.py`.
- [ ] Raw `$...$` in the remark after a value with several summands ("contains … — the element $v_2^{32j}\bar\kappa$ …") on about 40 pages of families.
- [ ] Technique pages Google shows for broad searches: a classical section on Hopf fibrations (link the essay `/notes/hopf-fibrations/`), the classical Hurewicz theorem, an
  overview of the spectral sequences; links between techniques.
- [ ] Toda's tables of odd-primary stems (`toda_1966_*`, `toda_1968_*`) carry no technique: the method rests on Part I of the series, not read.
  Mimura 1965 is labelled from Oda's description of it (1979, p. 49), not from the paper.
- [ ] Competing pages named by their source and linking each other: Hatcher p. 339 and Toda 1962; the two Mimura–Toda pages on the 20-stem; Mimura and
  Mimura–Mori–Oda where they cover the same cells. C₂ and motivic sphere pages overlap (the cell chooser inside `<main>`).
- [ ] Sources per row: 174 of 1,387 classical sphere rows and 51 of 127 stem rows (counted 2026-12-21) show only the works inline, since their table has several
  citations (Toda 1966; Toda 1967, 1968; Ravenel 2003; Behrens–Hill–Hopkins–Mahowald); the locators are in the Sources list. Locators per row, and Hopf 1931 as the
  first source of π₃(S²), need data saying which citation covers which row.
- [ ] Phone: the menu takes three rows; the edge shadow of a wide table is invisible at the top of a long one (a radial gradient), no keyboard access
  (`tabindex`); targets 1–3 px under 24 px.
- [ ] For machines: JSON for the 163 stem and classical sphere pages (or llms.txt sends single lookups to the pages); scripts and styles with a hash in the name, then immutable.
- [ ] Server repo (role `spheres`), not here: `immutable` with a year's max-age for the font files, a redirect for `//about/` (answers 200), HSTS
  `includeSubDomains`, `security.txt`.
- [ ] Konrad: links to the atlas: a DOI (Zenodo), then Wikidata; the nLab pages on stable and motivic homotopy groups of spheres,
  Wikipedia's "Homotopy groups of spheres", Lean Zulip (`#maths`), the TauCeti and mathlib project lists, an arXiv or survey citation.

### Accessibility (Google's Modern Web Guidance at `64a6d70`, read 2026-12-21; the quick fixes are in)

- [ ] Verification badges say what was read, and when, only in `title` (html §5): 916 on `/`, 345 on `/lean/`; out of reach for keyboard,
  touch and most screen readers. A toggletip (button and popover), or the same text in the drawer.
- [ ] Grid map on touch: `touch-action: none` on a box up to 75 % of the viewport, so a swipe there never scrolls the page; a trade with
  panning (accessibility §5).
- [ ] Drawer on phones: probably Shift+Tab reaches grid cells hidden behind it (not tested); `inert` on the covered map, or a `<dialog>` on
  narrow screens (html §6).
- [ ] Trusted Types (security): `require-trusted-types-for 'script'` with one policy for the few `innerHTML` sinks (`dom.js`, `cells.js`,
  `explorer.js`, `progress.js`), and a report endpoint; in the server repo and here.
- [ ] Smaller: heading jumps h1 → h3 on `/lean/` and `/progress/`; the global `*` reset (`02-base.css`); a px breakpoint
  (`17-logo-and-formulas.css`); `pre` and `.katex-display` scroll without `tabindex`; the zoomed-out map shows status by colour alone and no
  `forced-colors` rule exists (likely blank in Windows High Contrast, untested); five font preloads on grid pages (two or three advised); a
  screen-reader test of the hidden TeX marks (`u.tx`, `font-size: 0`).

## M12 — Submissions

Done when readers can suggest a value and report a mistake, a moderator accepts it, and it reaches the site without a terminal.

- [ ] Write path on the staging site, switched on 2026-12-06: the live checks (submit,
  `/mod` login, a test submission and a report of a mistake rejected), then the Playwright smoke
  against the live origin (no real test draft: Konrad, 2026-12-21, no longer needed). Konrad, later (2026-12-21): review the new privacy text and Impressum line (Claude API paragraph:
  Anthropic's DPA/SCC wording).
- [ ] The privacy page (`web/content/privacy.md`) could be revised: 38 suggestions from a comparison with the code
  (2026-12-23, local notes `entry-points-2026-12-23/privacy.md` and `privacy.jsonl`); nothing decided.
- [ ] The Anthropic API key is hAInrich2's for now; Konrad supplies a separate key for spheres when the project takes
  off (server vault `spheres_anthropic_key`, then `make site TAGS=spheres`).
- [ ] Later (Konrad, 2026-12-06: "we can later split keys, not now"): split the site build out of the unit that
  holds the deploy key (a malicious package in the locked set could push to the repo during a build); needs a
  change in `service/publish.py` and the role. Once the repository takes pull requests, before the first outside
  code pull request is merged: a merge runs its scripts and lockfiles in that unit. Until then no
  outside change to `scripts/`, `web/`, `service/`, `site/`, `.github/`, `pyproject.toml` or a lockfile is merged without reading every line.
- [ ] CAPTCHA or similar for submissions once spam appears (Konrad: "at some point, not now").
- [ ] Comments on statements beyond the doubt resolution (admin-only for now, SPEC §14.3).

## M13 — Data, Lean, and the rest

Done when the data work Konrad can think of is done. Also here: what runs alongside (Lean, efforts, code).

### Faster CI (`research/fast-ci.md` §4)

- [ ] Look at the first nightly run (due about 02:23 UTC): it alone builds and checks everything from scratch; its time into §1.
- [ ] After a week of fast, green CI: the light hook, with `site/deploy.sh` refusing a commit whose run is not green (Konrad decides).
- [ ] If Lean pushes stay above 5 minutes: toolchain, TauCeti and mathlib side by side in place of lean-action.

### Needs Konrad

- [ ] Leads pipeline, stages B and C (`research/leads-pipeline.md` §12; stage A live since 2026-12-21, B and C off): a
  GitHub machine user and its fine-grained token, a separate Anthropic key, both into the server vault; repository
  settings (allow auto-merge; ruleset on `main` requiring `data-and-site`, `lean`, `leads-gate`; the four labels);
  `weekly.bot_login` set to the machine user's login. Then the server role's change for the ledger (`ledger.db` into its
  own directory and group; the split itself is live), the first real weekly run only on Konrad's word
  (about $3.50), then `spheres_leads_pr: true`.
- [ ] Four open decisions on Lean statements (`research/lean-plan.md` §2): 23 (the name `complete`), 26 (the form of the statement on
  $\pi_1(\mathbb{P}^1)$), 27 (locators of `pi_1_0_of_s_2_1`), 31 (the characteristic map over ℂ and ℍ).
- [ ] Lean statements that say less than their item (`research/lean-weaker-statements.md`): whether the page gets a note such as
  "the Lean statement is weaker than the text" (field `lean.weaker`, with a test), and then the faithful statements that need no new notion
  ($\theta_5$, the 2-primary parts, the image of $J$).
- [ ] formal-conjectures (efforts `formal_conjectures_*`): contributing needs a Google CLA signed by Konrad and an issue first. Candidates: a referencing PR for `Millennium/Poincare.lean` (Behrens–Hill–Hopkins–Mahowald 2020, Isaksen–Wang–Xu 2023 as sources of `smooth_known_cases`); a new file for the Barratt–Mahowald exponents of odd spheres; the open stable stems as `@[question value]` items (ask on the #Formal-conjectures Zulip channel first whether they want value questions). Konrad talks to the maintainers of both first. Tau Ceti's roadmap job board could take "Toda's stable stems through 19, cell by cell" with atlas ids as the acceptance list.
- [ ] Reading list over all areas (`research/literature/reading-list-2026-12-23.md`, local): what to read further, to read for the first time and to obtain, each with what it would give. Next: the unstable groups
  of spheres from stem 20 on, with generators; then $\operatorname{Sp}(n)$ and $\operatorname{SU}(n)$; then the tables over ℝ and the C₂-equivariant ones. Its top says what has been read since.
- [ ] Papers to obtain for the literature campaign: `research/literature/for-konrad-pdfs.md` (local), §1 (Oka's three Hiroshima papers, open access on Project Euclid; lower priority Morel's rationalized preprint, Friedlander AM 104) and §2 (cited pre-1960 classics); §3 lists what could not be obtained.
- [ ] Problem statuses from C-25/D-18, as entered unless Konrad says otherwise: `morel_rational_witt_cohomology_conjecture` is `proved` on DFJK's word (Morel's form uses Nisnevich cohomology of $S$, theirs Zariski cohomology of $S_\mathbb{Q}$; not compared); `smooth_models_of_motivic_spheres` is `partly` as of ADF v3 (2015), later work on their Conjecture 2.3.3 not searched. DFJK's introduction (p. 9) prints the Adams weight as $(n)$, Corollary 6.2 as $(i)$: an erratum entry only if wanted.

- [ ] Lean, unstable C₂ (`Equivariant.lean`, `RepSphereSmash.lean`, `EquivariantSmash.lean`, `EquivariantHomotopy.lean`,
  `EquivariantSuspension.lean`, `EquivariantStable.lean`, `EquivariantFixedPoints.lean`, SPEC §5.1.2): that `C2StablePi` does not depend on the start of its sequence, and
  that `c2Stab` is a homomorphism for `a > b` and does not depend on the term it goes through; the underlying map of the stable stems:
  both suspensions are compared with TauCeti's up to coordinate permutations (`EquivariantUnderlying.lean`), what is open is
  the sign suspension for `b = 0` (`S^{0σ} = S⁰`, smashing with the south pole), that the two permutations act by `±1`
  on the stable stems, and with that a cocone of the underlying maps on the `ρ`-suspensions, up to signs. For the fixed-point map `c2StableFixedPoints`: that it commutes with `c2Stab` and the unstable
  `c2FixedPoints` (the same two identities, through `c2SuspensionIter` and `c2SignSuspensionIter`), and the proofs of
  `fixed_points_split`, `fixed_points_onto_2w` and `fixed_points_split_2w`.
- [ ] Lean, refactoring towards mathlib (`research/lean-plan.md` §3.3, §3.7). Konrad decides when a file of
  `research/lean-upstream.md` goes upstream. Small things left:
  - `essentiallySmall_homologicalComplex` (`GrothendieckWittSheaf.lean`), `isDistinguishedAt_of_dvd`, `prime_coe`: TauCeti has
    them, in modules that are not built in our copy of its package. The first switch is compiled, one import for about 50 lines.
  - `DualSteenrod` (`Theory/Steenrod/`): TauCeti has the same bialgebra as `MilnorHopfAlgebra (ZMod 2) 2`, with an antipode; replace ours
    (`research/lean-upstream.md`, "Since the pin of 2026-12-24").
  - Two names for one theory: `milnorWittTheory n` and `milnorWittResidueTheory.unramifiedTheory n`.
  - Casts along equal degrees exist several times: `SpherePi.castHom`, `castHom₂`, `SpherePi.cast` and `spherePiCast`; `C2Pi.cast` and
    `C2Pi.castHom`; `sphereCast` and `sphereCongr`. One multiplicative homomorphism each would do (definitions change).
  - `stablePiSequence` next to the sphere spectrum's `piSequence` (equal by `rfl`).
- [ ] Lean, motivic sheaves (`SmoothNisnevich.lean`, SPEC §5.1.4): that `Sm/k` of finite type gives the same sheaves.
- [ ] Lean, behind $\mathbf{KQ}$ (`HermitianKSpectrum.lean`): the four steps of its header that identify it with the spectrum of
  the literature. The first to try: the space of the contractible complexes is contractible.
- [ ] Lean, behind the effective cover (`EffectiveCover.lean`): that $E\to E^{lf}$ is a $\pi_{*,*}$-isomorphism, and that
  $f_0E\to E^{lf}$ is one on $\pi_{s,w}$ for $w\ge0$.
- [ ] Lean, behind `EtaPeriodicPi` (`EtaMotivic.lean`, SPEC §5.1.6): that `η` is the Hopf map (the map `η` on
  `StablePi` and the agreement of the two colimits are proved, `EtaPeriodicComparison.lean`).
- [ ] Lean, "rationally 0" done properly (Konrad, 2026-12-19): for now a sheaf of groups is "rationally 0" when every section is locally of
  finite order (decision 36 of `research/lean-plan.md`), and the cells of sheaves of pointed sets have no statement. Later a real
  rationalization of sheaves of nilpotent groups and of pointed sets (mathlib has no localization of nilpotent groups), with the present
  reading as a lemma about it.
- [ ] Lean, on hermitian K-theory: the comparisons `GW00EqGWSm` and `GW1Comparison` are Props, neither proved nor assumed; the comparison in negative degrees is later (`research/lean-k-theory-sheaves.md` §3).
- [ ] Lean, motivic homotopy theory (`MotivicHomotopy.lean`, `MotivicHomotopySet.lean`, `MotivicPoint.lean`, SPEC
  §5.1): `π_{a,b}` is a definition at all three levels (`a ≥ b` sets, `a ≥ b + 1` groups, `a ≥ b + 2` abelian), and
  the set level is the underlying sheaf of sets of the group level.
  Open, in the order of what a statement needs first:
  the comparison of the abelian level with the other two (the presheaves of groups are commutative for `a ≥ b + 2`,
  `isCommPresheaf_motivicPiPresheaf`; the abelian level is still the sheaf of the abelianizations);
  functoriality of the three sheaf levels of `π_{a,b}` in `X` (the presheaves of groups are functorial,
  `MotivicNaturality.lean`; the presheaves of sets are not yet), and base change of spaces along `S' ⟶ S` (the
  spheres are pulled back from `Spec ℤ` by construction, not by a lemma);
  the base point of the set level (a sheaf of pointed sets);
  for the point (`MotivicPoint.lean`: the presheaves for `a ≥ b + 1` are trivial and the abelian sheaf is zero): the
  degrees `a = b` (that homotopic maps agree on `π₀`, and the end of the long exact sequence of the homotopy fibre),
  and that its sheaves of groups and of sets are trivial as sheaves.
  What the definition rests on and is not formalized: the weak equivalences and the model structure (Nisnevich-local,
  then `𝔸¹`-local; that `R X` is a fibrant replacement and `[S^s ∧ V₊, X] = π_s(R X(V))`), the homotopy category
  (mathlib's localization; the ∞-category by TauCeti's localization of quasicategories; the stable one is defined,
  see the next item), that the homotopy fibre of
  `Z(𝔾_m × −) ⟶ Z` is the derived `𝔾_m`-loops (behind the kernel formula; the splitting of its long exact sequence is
  proved, `MotivicLoopsPi.lean`), that the maps over all of the site have the same injective objects as the
  small set of representatives, and that the sheaves on `SmFtSite` (finite type) and on all of `Sm/k` agree (cover
  density).
- [ ] Lean, behind the realizations (`RealizationMaps.lean`, `StableRealization.lean`, `StableC2Realization.lean`, SPEC §5.1.9): that they are the maps of a realization functor on the homotopy categories,
  with the signs; their naturality; that the stable ones commute with the stabilizations (the complex one up to a sign).
- [ ] Lean, behind the `ℓ`-completed spheres (`BousfieldKan.lean`): that the completion is a Kan complex, and the
  cosimplicial identities of the resolution (the definition does not use them).
  For the real `stab_motivic` (`MotivicStabilization.lean`): that the simplicial and the `𝔾_m`-suspension commute,
  so that the stabilization does not depend on the sphere `S^{2M,M}` it goes through; a map out of the group level
  `a = b + 1`.
- [ ] Lean, behind the definition of the stable motivic homotopy sheaf `StablePi` (SPEC §5.1.6;
  `MotivicStable.lean`, the colimit of `π_{s+2n, w+n}(S^{2n,n})` along the suspension maps). Not formalized: that
  the colimit does not depend on the start; for `SH(S)` (`MotivicSpectrum.lean`, the localization of the spectra at
  the `π_{*,*}`-isomorphisms): small hom-sets, its structure (triangulated, monoidal, `Σ^{s,w}`) and
  `π_{s,w}(E) = [Σ^{s,w} 𝟙, E]` in it. To read, not yet checked against a locator: that the stable equivalences of
  `ℙ¹`-spectra are the `π_{*,*}`-isomorphisms (Jardine, *Motivic symmetric spectra*), which the definition rests on.
  Not needed for the definition, open as a comparison: the generating maps over all of the site have the same
  injective objects as those over the representatives (isomorphic squares give isomorphic generators), and the left
  Kan extension of a generating map along `𝔾_m × −` is the generating map over `𝔾_m × U`; together they say that the
  `J` closed under `𝔾_m × −` has the same injective objects as the generating maps.
- [ ] Lean, the items without a statement and the open proofs, in an order and with the routes: `research/lean-plan.md` §3.

### Data

Decided on 2026-12-08 (Konrad delegated the data items): what is unclear in a source is an `unclear` Dissent entry in
the atlas, not an item here.

- [ ] The 2026 resolution release (effort `resolution_lean_2026`, note `beyond_char_p_inverted_and_resolution_2026`):
  watch for the human-written preprints and an audit of the Lean definitions and axioms; then move the effort on from
  `announced` and look again for a source deriving integral characteristic-$p$ values from resolution. Checked
  2026-12-11: the release page still sits behind a bot check, no preprint on arXiv, no public record of a con-leche
  run on the GitHub mirror. Konrad to decide whether the kernel-checked comparator statements change the rule of
  2026-12-07.
- [ ] New literature: until the weekly stage of the leads pipeline runs, go through the daily leads by hand (read up to
  2026-12-25) and hand what is relevant to the literature campaign.
- [ ] Baer 2026 (arXiv 2609.23984; SPEC §2.3.2), what is left: the 127 groups for $n\geq36$ (the window reaches them since 2026-12-25; 83 of them have a value from Thomeier, with the same order); the groups behind the orders, where a source gives them
  (first the joint work with Balderrama, Belmont and Isaksen that the paper announces for the metastable groups).
- [ ] Near-stable groups after Thomeier (`thomeier_near_stable_orders_38_87`), what is left: the groups behind the 51 orders. For $r\equiv3$ and $7$ mod 8 his theorems give them where $[\nu_{r-2},\iota_{r-2}]$ is not divisible by 2; a source for that condition has to be read.
- [ ] Toda 2003 at 3, what is left: the extensions behind the 61 orders in `toda_2003_3_primary_orders_58_78`; four groups in the stems 76 and 77 ($S^5$ depends on a case
  that he leaves open, on $S^7$ the extension is open); the cells $(5,79)$ and $(17,77)$, where table 6.5 and Theorem 6.4 differ.
- [ ] $C_2$-unstable atlas, beyond the equivariant degree (in since 2026-12-08): low stems. An arXiv search
  (2026-12-08) found no further unstable values; tom Dieck II.4 gives none for $p-q\leq1$.
- [ ] Explicit rational stems over Spec ℤ (proposal C-25): DFJK Cor. 6.2 with Borel 1974 and Soulé 1979 gives
  $\pi_{-1,-(2k+1)}(\mathbb{1}_\mathbb{Z})\otimes\mathbb{Q}\cong\mathbb{Q}$ for $k\geq1$ and $0$ elsewhere with $m\geq1$.
  Needs a source that is not on arXiv (Weibel's handbook chapter on the K-theory of rings of integers, or Borel and
  Soulé): a download for Konrad's approval.
- [ ] `p_adic_field`: the property `finite_cd_level_4` needs a source at a locator (Lam, or Serre's *Galois
  Cohomology*; neither on arXiv). `cd_le_2` and `nonreal` are in since 2026-12-08.
- [ ] Numerology (Konrad, 2026-12-06: a "why" for every number in the stable stems): still without one are most
  2-primary summands outside the image of J and the $\mu$ family from stem 30 on ($\mathbb{Z}/8$ in 44; $\mathbb{Z}/4$ in 34,
  38, 40, 60; the many $\mathbb{Z}/2$: Adams spectral sequence, tmf where a source says so). The 3-primary classes of
  stems 31–80 have their note since 2026-12-08.
- [ ] Generators (SPEC §13.52, §13.53), what is left: the unstable groups at 3 from stem 46 on (Toda 2003, Theorems 5.4 to 6.4), and at 2 in stem 33 from $S^{10}$ on, where the groups are not known;
  the stable stems from 61 on (the data of Isaksen, Wang and Xu reach stem 95), and 30 to 60 by our own computation; which combinations of $\kappa_1$, $\{q\}$ and $\eta_5$ the elements $\overline{\nu\bar\kappa}$ and $\bar{\bar\sigma}$ of Miyauchi and Mukai are (stem 32); the motivic stems.
- [ ] Hornbostel's question on motivic nilpotence (Question 2.1; `/open/`): does the motivic Kahn–Priddy theorem of Balderrama (arXiv 2604.12679) bear on it? His way asks for an unstable one.
- [ ] Check the suspected misprints on the local list (`research/literature/suspected-misprints.md`, not in git) on the page; enter what holds as errata.
- [ ] Optional: compare the $d_2$ of the data set Zenodo 8021736 (`d2.csv`) with our own differentials; so far only the number of classes it leaves is used.
- [ ] Bendersky–Davis 1992 (2-primary $v_1$-periodic homotopy of $\operatorname{SU}(n)$): only Theorem 1.1 was looked at, nothing entered. The atlas has no place for $v_1$-periodic groups; they could stand as an essay, or as a check of the 2-primary groups of $\operatorname{SU}(n)$.
- [ ] Harris 1961, (1) to (3): the odd parts of $\pi_i(\operatorname{SO}(2m+1))$ where the atlas has only $\operatorname{Sp}(m)$ or the reverse. As a map rule this needs a base for the groups away from 2.
- [ ] Over ℝ (SPEC §13.58). Open: the stable groups over ℝ in coweights 8 to 11 from stem 14 on (no $C_2$-equivariant values are known to us there). Tried 2026-12-26: in none of the stems 14 to 25 is the group forced by the degrees of the classes alone. It needs the Adams $d_2$ and $d_3$ of
  Tables 12 and 13 on all of Ext, so products in Ext over ℝ beyond those with $h_0$ and $h_1$, then Tables 14 to 16.
- [ ] Gant–Williams (2510.10033, Corollary 3.2 and p. 8): the integral motivic stems with $s\geq1$, $w\geq-1$ are the same over every algebraically closed field of characteristic $0$. A base rule carries completed
  values only (E095); let it carry integral ones where a source says so.
- [ ] Frontier (`scripts/frontier.py`): the next cells of the list (the atlas-internal gaps of the first 32 are closed,
  2026-12-08; the negative stems over ℂ are in by Gheorghe–Isaksen, `gheorghe_isaksen_negative_stems`).
- [ ] Stable-range imports (M4): over ℝ Belmont–Isaksen, over 𝔽_q Wilson–Østvær. The range rule
  (`abh_p1_freudenthal_iso`) holds in characteristic 0; over 𝔽_q ABH hold only after inverting the characteristic
  (Remark 2), for which there is no rule yet.

Not doing (decided 2026-12-08): ℂ-motivic stems read off Isaksen–Wang–Xu's charts, and the $C_2$-stable rows $w=15,16$
read off Guillou–Isaksen's charts (the atlas transcribes tables; it does not read charts); a value for
$\W(\mathbb{F}_q)$ (it depends on $q\bmod4$; the note `witt_ring_of_finite_fields` gives both cases); "conditional
entries" as a task (one is added when a source proves something conditionally); the étale atlas's Galois weights
over finite fields until after v1.0.

### From the UX reviews with twelve personas (2026-12-06 and 2026-12-07; findings in the local `private/archive/UX-REVIEW-2026-12-0[67].md`)

Display (correctness first):
- [ ] Over Spec ℤ the family `dfjk_rational_stems_spec_z` prints the unevaluated $K^{(1)}_j\otimes\mathbb{Q}$ in weight −1; over fields the
  cells show $0$. A $0$ over Spec ℤ needs a source of its own (weight 1 motivic cohomology of $\mathbb{Z}$).

Finding one's way:
- [ ] A figure on the home page (the Hopf fibration, or the stem-k diagonal of the grid).
- [ ] The history (`web/content/essays/history.md`, `research/history-lens.md`): Konrad reads the reworked draft; sources still to get for it are listed in the lens.
- [ ] The essays on `/notes/` have a figure only for the image of J. The Hopf fibrations (linked circles) and the K3 argument would gain most from one.
- [ ] nLab links per atlas, map and technique (the concept map of the atlases and maps is on `/maps/` and the home page).
- [ ] `/open/` and its pages per atlas: the lists of open groups as tables (Konrad, 2026-12-23: later). Columns: group, what is known (the
  2-complete, odd and rational parts, the order or its range), what is missing in one phrase (such as "whether $2\cdot[h_1f_2]=0$" for stem 85),
  source. It replaces the lists on `/open/groups/` and, on `/open/classical-stable/`, the column "What the other atlases
  say", which said "nothing yet" in 28 of 29 rows on 2026-12-23. The list of open stable stems lacks 94, 101, 109, 110, 117, 124 and 127, because it is
  made from entries with status `open_unknown`: list every stem of the window without an integral group.
- [ ] Narrow table columns on a phone still break words ("Moti/vic, unst/able" in `/maps/`' "From → to", `/lean/`'s
  atlas column, item pages' "Cells shown"): shorter labels or a stacked layout below 40rem.
- [ ] `/techniques/`: a classical group in teaching order (Freudenthal, Hopf, Serre, EHP, Adams, ANSS). Classical console: "2-primary part" is a coefficient, not a base; motivic console: "char 2".

Citing and data (LMFDB, Belmans):
- [ ] Copy and print: CSV/LaTeX of a grid, table pages in Toda's n×k layout (copied formulas paste as TeX since
  2026-12-21).
- [ ] `/data/classical-*-cells.json` files classical values under `"level": "sections"` (the pages no longer say so);
  rename only with a note in the data's changelog, since readers of the JSON may rely on it.

Lean and AI provers:
- [ ] The stable J-homomorphism: it is defined in Lean (`stableJHom`, `Theory/Groups/JStableHom.lean`), but the generator does not know it.
  Connect it, and the rules `j_so_injective` and `j_so_surjective` get statements (their proofs are Adams' theorems).
- [ ] `/lean/statements.json` with all statements.
- [ ] Open problems with two stated alternatives (stems 70, 71, 82–87) as Lean statements.

Mathematics (to read before entering):
- [ ] `c2_stable_pi_15_8`: a locator for the Bott class of $8+8\sigma$ in $C_2$-equivariant KO-theory and $\psi^3$ on it, and a
  second reading of the charts and of the order $8$ of the corrected $\rho\eta_4$.

Needs Konrad:
- [ ] The groups acting on spheres, what is left (SPEC §13.34). In: $\operatorname{SO}(n)$ to degree 29 at 2 (Yang et al.; integrally to 25),
  SU(3), SU(4), Sp(2) to degree 27 integrally and to 36 at 2. Open: (1) $\pi_{29}(\operatorname{SO}(n))$ for $7\leq n\leq14$ is open in the source; $\pi_{28}(\operatorname{SO}(11))$ is one of two
  groups (entry `yang_2026_so_28_n11`). (2) The $3$-component of $\pi_{29}(\operatorname{SO}(n))$ for $7\leq n\leq12$: by Harris it comes from
  $\pi_{29}(\operatorname{Sp}(m))$, $m=3,4,5$; for $m=3,4$ it is a quotient of $\pi_{29}(\operatorname{Sp}(2);3)=\mathbb{Z}/9$, for $m=5$ of order $1$ or $3$, for $m=6$ it is $0$. Davis's formula for the $v_1$-periodic groups of $\operatorname{SU}(n)$ (Proc. London Math. Soc. 1991; no copy, so from memory) would give $\mathbb{Z}/9$, $\mathbb{Z}/9$ and $0$. (4) No table at hand
  for $\operatorname{SU}(n)$, $n\geq5$, and $\operatorname{Sp}(n)$, $n\geq3$, in degrees 24 to 29 beyond the formulas for $\pi_{2n+r}$, $r\leq6$, and $\pi_{4n+r}$, $r\leq8$ (Mimura–Toda, Homotopy groups of symplectic groups, 1964, would give $\operatorname{Sp}(n)$ to degree 23; no copy) (stable ranges: $\operatorname{Sp}(n)$ is stable below $4n+2$; $\operatorname{SU}(n)$ below $2n$). (5) Kachi 1968 (Shinshu), the proofs, Oda 1978 and Furukawa 1978 outside degree 26, the proofs were not read; Mimura–Toda 1970 confirms the components at $p\geq5$ of $G_2$ and $F_4$ (cited); its proof on p. 326 has a false step that does not touch Theorem 4.2 (Dissent `mimura_toda_1970_thm_4_2_spin_step`).
- [ ] The exceptional groups, what is left (SPEC §13.37). In: $G_2$, $F_4$ to degree 23 integrally ($\pi_{22}(F_4)=\mathbb{Z}/27$), the 2-primary parts of $E_6$, $E_7$, $E_8$ to degrees 22, 25, 28 (Kachi 1968),
  the 3-primary parts of $G_2$ to $E_8$ to degrees 36, 34, 34, 33, 36 (Kachi–Mimura 1999, base `three_primary`), the components at the primes $p\geq5$ of $F_4$ and $E_6$ to degrees 33 and 31 (Mimura–Toda 1970, base `p_geq_5`), at the primes $p\geq11$ of $E_7$ and $E_8$ to degrees 41 and 81 (base `p_geq_11`, Konrad, 2026-12-21; $\pi_{74}(E_8)$ left out, erratum `mimura_toda_1970_table_6_e8_degree_74`). Open: the 2-primary parts of $\pi_{24}$, $\pi_{27}$ of $G_2$ (not stated in Yang et al.; degrees 25, 26 and 28 are in),
  everything of $F_4$ above 23 at 2 and at primes $\geq5$ above 33, integral groups of $E_6$ above 22 (the 2-primary parts stop there), of $E_7$, $E_8$ above the first ones (they need the components at 5 and 7, where neither group is quasi $p$-regular: Mimura's Handbook chapter,
  p. 973, has only the splittings there), the table of Kachi–Mimura prints 0 for $\pi_{11}(E_6:3)$,
  $\pi_{15}(E_6:3)$, entered as $\mathbb{Z}_3$ (erratum `kachi_mimura_1999_e6_degrees_11_15`; no finite summand, by the atlas's own argument from $E_6\simeq_{(3)}F_4\times B_2(9,17)$); $\pi_{26}(E_7:3)$ is "9 or 3" in the paper.
  Lean: all five groups are defined (`ExceptionalGroups.lean`), proved are only the groups of $G_2$ and $F_4$ in degrees 1 to 5, with the fibre sequence $\operatorname{SU}(3)\to G_2\to S^6$ and the action of $F_4$ on $\mathbb{OP}^2$ (that the stabilizer is $\operatorname{Spin}(9)$ is not proved); for $E_7$ and $E_8$ the identities behind the definitions (Yokota's Lemma 4.1.1, the Jacobi identity of $\mathfrak{e}_8^{\mathbb{C}}$) are proved, some further facts only checked numerically (`research/lean-plan.md` §2, D9). Not all of these maps are stated or proved yet
  ($G_2\to S^6$, $\operatorname{SU}(3)\to G_2$, $G_2\to\operatorname{SO}(7)$, $\operatorname{Spin}(9)\to F_4$).
- [ ] The motivic groups (G7), what stays open after the atlases of SPEC §13.54 and §13.56: the maps behind the first unstable sheaves of $\operatorname{Spin}_n$: $\GWsh^0_m\to\mathbf{I}^m$ or $\KMW_m/2$ for odd $n$ (Wendt suspects $0$), and into $\KMW_m\oplus\KMW_{m+1}$ for even $n$; in Lean, $F_4$ to $E_8$, the stable groups and the maps (`research/motivic-groups.md` §4);
  the misprint in Proposition 3.15 of Asok–Fasel (1204.4538v3), once the journal version is compared. On the $C_2$ floor (§13.57): the stable $\operatorname{Sp}$ and $\operatorname{Spin}$ in positive weight, $\pi_{1+2\sigma}$ of the exceptional groups, both without a source; in Lean, $\operatorname{Spin}(n)$, the exceptional groups and the maps.
  J from $\operatorname{SO}(n)$ is from memory, not to be entered.
- [ ] Pages for the steps of a computation (`research/ext-and-spectra-plan.md` §5). In: Ext classical, over $\mathbb{C}$ and over $\mathbb{R}$.
  Open: P6 (differentials and extensions over $\mathbb{C}$ to stem 22), what is left of P7 ($\mathbb{R}$), P8 ($BP_*BP$) and P9 ($C_2$). In Lean over $\mathbb{C}$:
  the weight grading of the statement (it is the ungraded module), and the products $h_i\cdot$ in Lean.
- [ ] The spectra $ko$, $ku$, $tmf$, the $K(1)$-local sphere as one row per prime, $kgl$ and $kq$ (SPEC §13.40; `research/ext-and-spectra-plan.md` §7, W5 to W8): nothing is built. Elements over ℂ and in the stems 61 to 90: §6 there, W9 and W10.
- [ ] Ext in Lean beyond t ≤ 30 (over ℂ, classical, modulo τ): the fast check (`MotivicBitCheck.lean`) stops at 30 because it encodes ξ₁ to ξ₄ only. Next: a fifth variable, rows by weight and
  only modulo τ, one proof per degree; from t = 34 on `pairCheck` must allow units with a higher power of τ. The plan and the measurements are in `research/verified-programs.md` §7.
- [ ] Bounds for the stems 91 to 176 (`research/stem-bounds.md`; tmf is in): the next step towards groups, for instance lower bounds from the Hurewicz image of tmf (Behrens–Mahowald–Quigley 2020) in the stems 128 to 176.
- [ ] The stems 94 to 127 one by one, from the data set of Lin, Wang and Xu (ranges: `/ext/large/#ranges`): what is open in stem 93 are three questions on multiplication by 2; in 94, 98, 101,
  104, 105 and 123 one factor 2 of the order, each one differential (`research/stems-beyond-90.md`, "One open factor 2"). Settle them, and for the 3-primary part beyond stem 106 (upper bounds to stem 158: `research/odd-primes.md` §3, shown on `/ext/odd/3/`). The tables of `/ext/odd/` are from runs of up to 11 minutes (`data/ext/README.md`); the runs of an hour and 32 GB per prime are to be done when the machine is free. Open there for Konrad (§4): the bounds as cells, Table A3.5 to stem 1000 as entries, two entries for `/corrections/`, publishing `oddnov`.
- [ ] The push for new stems, `research/stems-push.md`: 85, 93, 109 and 110 are in the atlas as concluded here (ours, unrefereed). Open: stem 94, argued with no known gap, entering waits for Konrad (§6); stem 86, one hidden 2-extension, proposed next step our own Ext of $C2\wedge C2$ (§5); 98 and 105 conditional on one hidden extension each (§6); 101, 104, 108 (§6); stem 273 at 3, an `oddnov` run to $t\le80$ to ask for (§7).
- [ ] From Ext to the stems by rules (`research/stems-procedure.md` §7, rows 3 to 5): the full Leibniz rule with all classical $d_2$ (needs a longer product table, a run to ask for), differentials from hidden extensions in $C\tau$,
  extensions as facts that rule E reads (`research/tau-extensions.md` §7), what the extensions beyond stem 90 say about the stems. The arguments there and rule F (§5) need a reader, and rule F a source over $\mathbb{C}$ for $2\theta_4=0$.
- [ ] The general engine for several spectra (`research/several-spectra-plan.md`): stages 0 to 3 built, the engine is the reference; of stage 4 the cofibre of σ is computed and left out of the standard run for now (§12). The rest waits for Konrad.
- [ ] Lean: `fixed_points_split` ($s>2w$) by the section $F(t,u,v)=f(t,u)\wedge f(t,v)$, additive because $t$ is shared (sharing more coordinates gives
  the smaller weights; needed at one stage past Freudenthal's range only), and `fixed_points_onto_2w` by $f\wedge f$ in the same file. To build:
  $S^n\wedge S^n$ with the swap as $S^{2n,n}$, and the degree of the diagonal on fixed points.
- [ ] Mahowald 1967, Table 4.1 at $k=15$, $n\equiv8$ (`gi_bi_two_extension_stem_15_coweight_7`, open): only the atlas's argument speaks against the printed group.
  A published source or a proof in Lean would settle it.
- [ ] Dissent entries that rest on the atlas's own argument (Yiğit 2021; Asok–Wickelgren–Williams Conj. 5.2.10; Bachmann 2021
  Example 1.2; Ormsby–Østvær §8.10; Toda 2003 at $(9,56)$): whether to tell the authors.
- [ ] The motivic unstable page's start sphere: S^{1,1} (π₁,₁(S¹,¹) in view) instead of S^{3,2} is a one-line
  `default_target` change, but it breaks existing `/motivic-unstable/#cell=` links and smoke tests that assume S^{3,2}.
  Konrad, 2026-12-21: not now.

### Ideas, undecided (study of 2026-12-23)

- [ ] A stem's page answers "why": links to the notes about the stem, and one line for each other theory (ℂ, ℝ, $C_2$). The generators are in.
- [ ] A measured error rate: draw 100 shown values at random; a second reader sees only the cell and the locator; publish the sample and the rate on `/about/`.
- [ ] A search box that understands `pi_23(S^9)` and "20-stem"; a message for a cell address that cannot be read.
- [ ] `/data/cells.json`: a field for "recent preprint, proofs not checked" and one for "proved in Lean"; `factors` and `order` for finitely generated groups; one flat CSV.
- [ ] `v1.0.0` as a promise: addresses and cell names stay, a changed value leaves a dated trace, the data files of each release can be downloaded. This would not need the DOI; Konrad decides what the number means.
- [ ] A field `covers` on a citation (the ranges are in prose now), so that a cell shows the one locator that applies.
- [ ] The filter by technique: one label per table, or drop the filter. On 2026-12-23, 996 of 7,653 values of the classical unstable atlas had a label and none of the 1,918 of the group atlases.
- [ ] A page that compares the orders of the stems with OEIS A048648: 81 of 83 agree; it differs at 70 and 71, where it has the table that Burklund, Isaksen and Xu call incorrect (erratum `iwx_2023_stems_70_71`).
- [ ] What falls if a source falls: for each work the cells that rest on it, through rules and maps too.
- [ ] A page of the atlas's own mistakes, linked from `/corrections/`.
- [ ] The étale atlas into the classical one: 300 of its 332 values were the classical ones carried over by completion (2026-12-23).
- [ ] Marks "seen by $KO$" and "seen by $tmf$" on the stable stems (after W5 of `research/ext-and-spectra-plan.md`); K, KQ and KW of the atlas's bases as one table; $\Theta_n$ from the stems, the image of $J$ and the Kervaire invariant.
- [ ] Delete the section on check times in `web/content/about.md` (lines 54 to 58: "about five minutes", "about 570 tests"): it is out of date, `research/fast-ci.md` has the measured times.

### Code

- [ ] The instructions of the Claude draft (`service/drafting.py`) name six collections where `scripts/atlas/contrib.py` accepts nine, and promise the
  complete dataset where an excerpt follows. After the change `site/deploy-app.sh`.
- [ ] The old specification said that a `proved` entry may not be `conditional_on` a `conjecture`; no check does this. Build it or drop the wish.
- [ ] Sphere stories (second step): a Lean statement for "S⁷ ≃ the unit octonions" (and S³ ≃ unit quaternions, S¹ ≃ unit
  complex numbers) as a `formalization_target`; more stories (S⁶: almost complex structure from the octonions, Borel–Serre, and the open question
  of a complex structure, no source in the library yet; S⁵ = SU(3)/SU(2); S⁹ and others only with a source worth
  citing; other constructions of S³ and S⁷); a checklist of which spheres have a story, and a build warning for classical sphere pages
  without one; stories on the motivic and C₂ sphere pages (`about` with a target already validates, the paged pages do not
  render it yet); the two unverified notes (S¹, S⁷) wait for the Hopf-fibration and Hopf-construction passages; an
  octonion reference (Baez, "The octonions") is not in the library.
- [ ] Schema, with M9: let a `proved` item carry bounds without a value, so the image of J's summand family is
  `proved` instead of an open item labelled "bound only" (and the other 14 items labelled so).
- [ ] SPEC §15 M9: derivations as Lean certificates, with the engine (`model.candidates`, `resolve`, transport) moved from the plain data onto `scripts/atlas/domain.py`.
- [ ] Property tests, what is left of the round of 2026-12-17: `model.py` (10 of 45 planted errors unnoticed: the transport and completion engine and
  `resolve`; wait for the engine on `domain.py`, M9 above, and test it there); in `sequences.py` an unproved candidate that ranks before a proved one
  (`_read` skips it) and a sequence whose first atlas has other bases than its second (`bases`), neither built; the example tests of
  `tests/test_lean_render.py` stay (they fix the exact text of the Lean files).
- [ ] Efforts (SPEC §13.17): reconfirm the 34 records marked partly unconfirmed; add the four the register could not source with an https URL (Reichert's ∞-groupoids, LFTCM 2022 Hopf, Dugger's motivic Ext, the Curtis–Tangora tables); refresh the open pull requests now and then.
- [ ] Computational roadmap (named on the about page, not started): mark which items rest on a machine computation
  (minimal resolutions, Ext, computer-found differentials) and which on deduction alone, and which programs could
  produce certificates for them; then a page beside `/lean/`.

- [ ] Lean, PaperLib reused without depending on it (efforts `paperlib_*`):
  mirror its `adamsDenom` to kernel-check the values of `adamsM` (`Core.lean`) for $s=4,\dots,22$ (mathlib only,
  Apache-2.0 attribution).
  Each definition is read for fidelity before it is mirrored (PaperLib is
  machine-generated).
- [ ] Lean upstream (Konrad, 2026-12-10): offer `Equivariant.lean`, `RepSphereSmash.lean`,
  `EquivariantSmash.lean`, `EquivariantHomotopy.lean`, `EquivariantSuspension.lean` and `EquivariantStable.lean` to TauCeti, later to mathlib; first their conventions (file layout, naming, `module`, docs) and whether the based
  equivariant mapping space belongs in `Topology/Homotopy/Equivariant`.
- [ ] Lean on TauCeti (SPEC §5.4): move the nightly tag when TauCeti's
  HomotopySpheres roadmap lands the stems 1–6 (9.1–9.4) or the seventh stem (9A.1), and prove the matching cells. If it lands Freudenthal (3A.4), compare with `Freudenthal.lean` and keep one proof.
- [ ] `scripts/tauceti_survey.py` sees GitHub's pull requests only; let it read the commits between two tags too (`research/lean-plan.md` §6).
- [ ] Lean, the formalized Stacks project: not a dependency; re-check when
  it publishes tags and an olean cache, or shares a mathlib commit with a TauCeti tag.
- [ ] Lean: mathlib asks for the `module` keyword in importing files (warning only); adopt when stubs need `public` exports.

### The proof paper (paused)

- [ ] Resume the draft in `paper/` when Konrad says so; first question: what would make it useful for human readers. What is open is in `paper/README.md`.

## M14 — `v1.0.0`, with a DOI (after M13)

Done when the repository is linked to Zenodo, the tag is out and the release is announced.

- [ ] Konrad: the GitHub settings still missing on 2026-12-16: a ruleset on `main` (no force push, no
  deletion; no required checks), push protection for secrets, approval of fork workflows, SHA pinning for actions, the label `data`
  that the "Data" issue template sets, more topics. On already: secret scanning, Dependabot's security updates, private vulnerability reporting.
- [ ] Konrad: the announcement (where, when).
- [ ] A copy anyone can keep (Konrad, 2026-12-06), so the atlas stays citable if the site goes away: per release a zip
  of the built site that any static server serves (relative links, so it works from a subfolder; footer "archived copy
  of vX.Y.Z, commit …"; canonicals to the original), one A4 PDF per page and each atlas grid as a PDF on a page size
  computed from the grid (Playwright, locally like the preview images; attached to the release, not committed); all of
  it in the Zenodo record beside `atlas.json` and the `/data/` files. A page "Keep a copy" (linked from About and the footer): unzip and
  serve, or clone, `uv sync`, build and run `service.dev` as an editable edition. The built site is 172 MB, its largest
  page 1.8 MB (2026-12-07; the build stops above 2 MB).

## Postponed indefinitely (Konrad, 2026-12-21)

Not to be started or offered until Konrad brings one up again.

- [ ] One short mail to each author of an open Dissent entry (question 31).
- [ ] Konrad: link the repository to Zenodo (before: `.zenodo.json`, a dataset, CC BY 4.0 for the data and Apache 2.0 for the code, or the
  decision that `CITATION.cff` is enough); then publish `v1.0.0` as a GitHub release (Zenodo archives releases, not bare tags); the concept DOI
  goes into README, `CITATION.cff` and the about page; the first entry of `/news/` loses "not yet released".
