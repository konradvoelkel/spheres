# TODO

Open tasks only. Finished work goes to `CHANGELOG.md`. The order of work is `DEVELOPMENT_PLAN.md` §2:
M10 (the site), M12 (submissions), M13 (data, as much as possible), M14 (public, DOI); the sections below follow it.

## Every release (tag `vMAJOR.MINOR.PATCH`)

- [ ] Version in `pyproject.toml` (then `uv lock`), `package.json` (then `npm install --package-lock-only`),
  `lean/lakefile.toml` and `CITATION.cff` (with `date-released`); an entry in `web/content/news.md`, in readers' terms; a line in
  `DEVELOPMENT_PLAN.md` §1; the full check and the Lean build; tag, push, deploy.
- [ ] After the push also `site/deploy-app.sh`, when `service/`, `scripts/atlas/`, `scripts/leads/` or the lockfile changed (its dry run shows it).

## M10 — Ready to show

- [ ] The logo improved by a diffusion model (Konrad), from the SVG; then redraw the raster icons from it
  (`web/icons.mjs`). No diffusion model is installed here: a model download needs Konrad's approval.
- [ ] Konrad: `web/assets/logo-1024.png` as the repository's avatar and social preview (GitHub settings).
- [ ] Preview images after an accepted contribution: the server rebuilds without a browser, so a changed low-index
  cell keeps the old card until `node web/og.mjs` runs here (`check.sh` then fails until it does).
- [ ] Preview images with the drawings (Konrad, 2026-12-23, for later): `web/og.mjs` draws a section's card with the area's drawing at full
  strength behind its name, for the ten areas of `web/lib/backdrops.mjs` and for Maps, whose drawing is still to be moved there; `/ext/` has no
  card of its own yet. The atlases keep their grids as cards. `--check` then has to notice a changed drawing too, and References and Ext change
  with the data: draw those from a fixed excerpt, or accept a redraw. Plan: `research/visual-identity.md` §3.
- [ ] The grid map (SPEC §13.28), what is left: draw only the cells in view; the current view in the address. The
  static HTML table of the default view (in the atlas page since M10's page size, each value also as plain text)
  moves to its own page `/<atlas>/table/`, linked from the map, for readers without JavaScript and for language
  models, beside `atlas.json`.

### Search and phone (SEO audit of 2026-12-16, 80/100; local reports in `private/`)

- [ ] Structured data of tables and atlases: version, dates, keywords, a DataDownload with name and size; a DataCatalog on `/data/`. After the
  deploy: "Validate fix" in Search Console for the Dataset error (357 pages without `description`, Konrad).
- [ ] Search Console: 543 of 674 pages indexed on 2026-12-16, 39 of 127 stems; look again about 2026-12-30. Konrad, after the next deploy: "Request
  indexing" for the classical spheres S¹ to S⁵ and stems 1, 2, 7, 8, 10.
- [ ] Speed on the phone: `/` and `/classical-unstable/` (TBT 870–1,860 ms; `measure()` in `gridmap.js` forces a layout, the 6.5 MB data module,
  20,000 elements), `/open/classical-unstable/` (34,000 elements): `content-visibility`, the module in bands, the grid in chunks. Worked: TBT
  under 200 ms. The home page repeats 97 % of `/classical-unstable/`: a window of the grid there would do (Konrad decides).
- [ ] Extracted text: a superscript over a subscript (`.katex.ktx .ss`, 7,769 on 404 pages, e.g. $\pi^s_{21}$ in tables) still reads in pieces,
  since its `sup` and `sub` are blocks; `writing-mode: vertical-lr` on `.ss` joins the text but moved glyphs by up to 23 px (tried 2026-12-21).
  The single marks (`u.tx`) read whole since 2026-12-21. The 480 formulas KaTeX renders read about three times.
- [ ] `/open/` for language models (`research/open-problems-review-2026-12-22.md` §3, items 5–7): a Markdown twin linked
  from the page and `llms.txt`; `/open/classical-unstable/` (1.15 MB) split by sphere or stem range; titles of
  `open_unknown` entries that state a theorem renamed to name the group (data, Konrad's call).
- [ ] Working notes in public text, what is left (task and decision numbers, file hashes, unlinked item ids): out of the data's notes or
  rephrased, and into the pattern of `tests/test_public_notes.py`.
- [ ] Raw `$...$` in the remark after a value with several summands ("contains … — the element $v_2^{32j}\bar\kappa$ …") on about 40 pages of families.
- [ ] Technique pages Google shows for broad searches: a classical section on Hopf fibrations (link the essay `/notes/hopf-fibrations/`), the classical Hurewicz theorem, an
  overview of the spectral sequences; links between techniques.
- [ ] Techniques without a worked example (13 of 33): $\mathbb{A}^1$-connectivity, Hurewicz and coverings, symplectic sequences, $\mathbb{P}^1$-Freudenthal, the motivic
  EHP and J, strictly invariant sheaves, equivariant Freudenthal, bo-resolution, the Adams conjecture, chromatic, Goodwillie. Each needs a source read at a locator.
- [ ] Toda's tables of odd-primary stems (`toda_1966_*`, `toda_1968_*`) carry no technique: the method rests on Part I of the series, not read.
  Mimura 1965 is labelled from Oda's description of it (1979, p. 49), not from the paper.
- [ ] Competing pages named by their source and linking each other: Hatcher p. 339 and Toda 1962; the two Mimura–Toda pages on the 20-stem; Mimura and
  Mimura–Mori–Oda where they cover the same cells. C₂ and motivic sphere pages overlap (the cell chooser inside `<main>`).
- [ ] Sources named first: `firstAppearance` of an item is the citation marked original, else the oldest work cited; where the data mark a
  textbook original (π₆₁ˢ names Ravenel 2003, Hopf's theorem Hatcher; stem pages 0–19 name Hatcher, not Toda 1962; π₃(S²) not Hopf 1931),
  name the first source (data work). Locators: the data has them; 174 of 1,387 classical sphere rows and 51 of 127 stem rows
  (counted 2026-12-21) show only the works inline, since their table has several citations (Toda 1966; Toda 1967, 1968;
  Ravenel 2003; Behrens–Hill–Hopkins–Mahowald) and the locators are in the Sources list. Per-row locators need data saying
  which citation covers which row.
- [ ] Phone: the menu takes three rows; the edge shadow of a wide table is invisible at the top of a long one (a radial gradient), no keyboard access
  (`tabindex`); targets 1–3 px under 24 px.
- [ ] For machines: JSON for the 163 stem and classical sphere pages (or llms.txt sends single lookups to the pages); scripts and styles with a hash in the name, then immutable.
- [ ] Server repo (role `spheres`), not here: `immutable` with a year's max-age for the font files, a redirect for `//about/` (answers 200), HSTS
  `includeSubDomains`, `security.txt`.
- [ ] Konrad: links to the atlas: a DOI (Zenodo), then Wikidata; the nLab pages on stable and motivic homotopy groups of spheres,
  Wikipedia's "Homotopy groups of spheres", Lean Zulip (`#maths`), the TauCeti and mathlib project lists, an arXiv or survey citation.

### Accessibility (Google's Modern Web Guidance at `64a6d70`, read 2026-12-21; the quick fixes are in)

- [ ] Headings inside `<summary>` (accessibility, accordion): those of `foldRow` (`frame.mjs`), 7 on `/maps/`, 62 on the pages of the maps, the
  rest on `/refs/` and `/dissent/`; JAWS and TalkBack drop them from the outline. `<h3><button aria-expanded>` with the body `hidden="until-found"`, `<details>`
  kept without JavaScript.
- [ ] Tables without a name (accessibility §Tables): 349 of 844 on 316 pages (20 of 21 on `/lean/`); `aria-labelledby` to the heading above,
  in the shared table builders.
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

- [ ] Write path on the staging site, switched on 2026-12-06 (server TODO B57): the live checks (submit,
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
  code pull request is merged: a merge runs its scripts and lockfiles in that unit (`research/archive/going-public.md` §1).
- [ ] CAPTCHA or similar for submissions once spam appears (Konrad: "at some point, not now").
- [ ] Comments on statements beyond the doubt resolution (admin-only for now, SPEC §14.3).

## M13 — Data, Lean, and the rest

Also the work that runs alongside the milestones (M9, Lean, efforts).

### Faster CI (`research/fast-ci.md` §10)

- [ ] Look at the first nightly run (due about 02:23 UTC): it alone builds and checks everything from scratch; its time into §10.
- [ ] After a week of fast, green CI: the light hook, with `site/deploy.sh` refusing a commit whose run is not green (Konrad decides).
- [ ] If Lean pushes stay above 5 minutes: toolchain, TauCeti and mathlib side by side in place of lean-action.

### Needs Konrad

- [ ] Leads pipeline, stages B and C (`research/leads-pipeline.md` §12; stage A live since 2026-12-21, B and C off): a
  GitHub machine user and its fine-grained token, a separate Anthropic key, both into the server vault; repository
  settings (allow auto-merge; ruleset on `main` requiring `data-and-site`, `lean`, `leads-gate`; the four labels);
  `weekly.bot_login` set to the machine user's login. Then the server role's change for the ledger (`ledger.db` into its
  own directory and group; the split itself is live), the first real weekly run only on Konrad's word
  (about $3.50), then `spheres_leads_pr: true`.
- [ ] Lean statements that say less than their item (`research/lean-weaker-statements.md`): whether the page gets a note such as
  "the Lean statement is weaker than the text" (field `lean.weaker`, with a test), and then the faithful statements that need no new notion
  ($\theta_5$, the 2-primary parts, the image of $J$).
- [ ] formal-conjectures (efforts `formal_conjectures_*`): contributing needs a Google CLA signed by Konrad and an issue first. Candidates: a referencing PR for `Millennium/Poincare.lean` (Behrens–Hill–Hopkins–Mahowald 2020, Isaksen–Wang–Xu 2023 as sources of `smooth_known_cases`); a new file for the Barratt–Mahowald exponents of odd spheres; the open stable stems as `@[question value]` items (ask on the #Formal-conjectures Zulip channel first whether they want value questions). Konrad talks to the maintainers of both first. Tau Ceti's roadmap job board could take "Toda's stable stems through 19, cell by cell" with atlas ids as the acceptance list.
- [ ] Reading list over all areas (`research/literature/reading-list-2026-12-23.md`, local): what to read further, to read for the first time and to obtain, each with what it would give. Next: the unstable groups
  of spheres from stem 20 on, with generators; then $\operatorname{Sp}(n)$ and $\operatorname{SU}(n)$; then the tables over ℝ and the C₂-equivariant ones. Its top says what has been read since.
- [ ] Papers to obtain for the literature campaign: `research/literature/for-konrad-pdfs.md` (local), §1 (Oka's three Hiroshima papers, open access on Project Euclid; lower priority Morel's rationalized preprint, Mimura's
  Handbook chapter, Friedlander AM 104) and §2 (cited pre-1960 classics); §3 lists what could not be obtained.
- [ ] Problem statuses from C-25/D-18, as entered unless Konrad says otherwise: `morel_rational_witt_cohomology_conjecture` is `proved` on DFJK's word (Morel's form uses Nisnevich cohomology of $S$, theirs Zariski cohomology of $S_\mathbb{Q}$; not compared); `smooth_models_of_motivic_spheres` is `partly` as of ADF v3 (2015), later work on their Conjecture 2.3.3 not searched. DFJK's introduction (p. 9) prints the Adams weight as $(n)$, Corollary 6.2 as $(i)$: an erratum entry only if wanted.

- [ ] Lean, unstable C₂ (`Equivariant.lean`, `RepSphereSmash.lean`, `EquivariantSmash.lean`, `EquivariantHomotopy.lean`,
  `EquivariantSuspension.lean`, `EquivariantStable.lean`, `EquivariantFixedPoints.lean`, SPEC §5.1): that `C2StablePi` does not depend on the start of its sequence, and
  that `c2Stab` is a homomorphism for `a > b` and does not depend on the term it goes through; the underlying map of the stable stems:
  both suspensions are compared with TauCeti's up to coordinate permutations (`EquivariantUnderlying.lean`), what is open is
  the sign suspension for `b = 0` (`S^{0σ} = S⁰`, smashing with the south pole), that the two permutations act by `±1`
  on the stable stems, and with that a cocone of the underlying maps on the `ρ`-suspensions, up to signs. For the fixed-point map `c2StableFixedPoints`: that it commutes with `c2Stab` and the unstable
  `c2FixedPoints` (the same two identities, through `c2SuspensionIter` and `c2SignSuspensionIter`), and the proofs of
  `fixed_points_split`, `fixed_points_onto_2w` and `fixed_points_split_2w`.
- [ ] Lean, refactoring towards mathlib (`research/lean-refactoring.md`; the clean-up K1–K8 is done): Konrad decides its
  §7.2 (one orientation of the realization maps; changes signs), §7.3 (`GW_1`), §7.5 (the redesign of §4.8), and when a file
  of `research/lean-upstream.md` goes upstream (with the licence of its header). Small things left:
  - `essentiallySmall_homologicalComplex` (`GrothendieckWittSheaf.lean`), `isDistinguishedAt_of_dvd`, `prime_coe`: TauCeti has
    them, in modules that are not built in our copy of its package. The first switch is compiled, one import for about 50 lines.
  - Two names for one theory: `milnorWittTheory n` and `milnorWittResidueTheory.unramifiedTheory n`.
  - Casts along equal degrees exist several times: `SpherePi.castHom`, `castHom₂`, `SpherePi.cast` and `spherePiCast`; `C2Pi.cast` and
    `C2Pi.castHom`; `sphereCast` and `sphereCongr`. One multiplicative homomorphism each would do (definitions change).
  - `stablePiSequence` next to the sphere spectrum's `piSequence` (equal by `rfl`).
- [ ] Lean, motivic sheaves (`SmoothNisnevich.lean`, SPEC §5.1): that `Sm/k` of finite type gives the same sheaves.
- [ ] Lean, behind $\mathbf{KQ}$ (`HermitianKSpectrum.lean`): the four steps of its header that identify it with the spectrum of
  the literature. The first to try: the space of the contractible complexes is contractible.
- [ ] Lean, behind the effective cover (`EffectiveCover.lean`): that $E\to E^{lf}$ is a $\pi_{*,*}$-isomorphism, and that
  $f_0E\to E^{lf}$ is one on $\pi_{s,w}$ for $w\ge0$.
- [ ] Lean, behind `EtaPeriodicPi` (`EtaMotivic.lean`, SPEC §5.1, the thirtieth part): that `η` is the Hopf map (the map `η` on
  `StablePi` and the agreement of the two colimits are proved, `EtaPeriodicComparison.lean`).
- [ ] Lean, "rationally 0" done properly (Konrad, 2026-12-19): for now a sheaf of groups is "rationally 0" when every section is locally of
  finite order (decision 36 of `research/lean-track-plan.md`), and the cells of sheaves of pointed sets have no statement. Later a real
  rationalization of sheaves of nilpotent groups and of pointed sets (mathlib has no localization of nilpotent groups), with the present
  reading as a lemma about it.
- [ ] Lean, after milestone 3 (`research/archive/lean-milestone-3-work-packages.md`; 3.2–3.5 are built). Comparisons that are Props, neither proved nor assumed: `GW00EqGWSm`, `GW1Comparison`. 3.6 (negative degrees) is later.
- [ ] Lean, the map rule `abh_p1_freudenthal_iso` has no statement since π_{a,b} has levels (SPEC §5.1): its range
  reaches a = b, a sheaf of sets. The set level is a definition now; what is missing is the stabilization on it (a
  map of sheaves of sets into the underlying sets of `StablePi`, and the same on the group level `a = b + 1`), or a
  statement on the abelian part of the range only.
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
  and that its sheaves of groups and of sets are trivial as sheaves; then a first value that is not trivial (for
  example `π_{0,0}` or `π_{1,1}` of `𝔾_m`).
  What the definition rests on and is not formalized: the weak equivalences and the model structure (Nisnevich-local,
  then `𝔸¹`-local; that `R X` is a fibrant replacement and `[S^s ∧ V₊, X] = π_s(R X(V))`), the homotopy category
  (mathlib's localization; the ∞-category by TauCeti's localization of quasicategories; the stable one is defined,
  see the next item), that the homotopy fibre of
  `Z(𝔾_m × −) ⟶ Z` is the derived `𝔾_m`-loops (behind the kernel formula; the splitting of its long exact sequence is
  proved, SPEC §5.1, the ninth part), that the maps over all of the site have the same injective objects as the
  small set of representatives, and that the sheaves on `SmFtSite` (finite type) and on all of `Sm/k` agree (cover
  density).
- [ ] Lean, behind the realizations (`RealizationMaps.lean`, `StableRealization.lean`, `StableC2Realization.lean`, SPEC §5.1,
  the thirty-first and thirty-second part): that they are the maps of a realization functor on the homotopy categories,
  with the signs; their naturality; that the stable ones commute with the stabilizations (the complex one up to a sign).
- [ ] Lean, behind the `ℓ`-completed spheres (`BousfieldKan.lean`): that the completion is a Kan complex, and the
  cosimplicial identities of the resolution (the definition does not use them).
  For the real `stab_motivic` (`MotivicStabilization.lean`): that the simplicial and the `𝔾_m`-suspension commute,
  so that the stabilization does not depend on the sphere `S^{2M,M}` it goes through; a map out of the group level
  `a = b + 1`.
- [ ] Lean, behind the definition of the stable motivic homotopy sheaf `StablePi` (SPEC §5.1, the seventh part;
  `MotivicStable.lean`, the colimit of `π_{s+2n, w+n}(S^{2n,n})` along the suspension maps). Not formalized: that
  the colimit does not depend on the start; for `SH(S)` (`MotivicSpectrum.lean`, the localization of the spectra at
  the `π_{*,*}`-isomorphisms): small hom-sets, its structure (triangulated, monoidal, `Σ^{s,w}`) and
  `π_{s,w}(E) = [Σ^{s,w} 𝟙, E]` in it. To read, not yet checked against a locator: that the stable equivalences of
  `ℙ¹`-spectra are the `π_{*,*}`-isomorphisms (Jardine, *Motivic symmetric spectra*), which the definition rests on.
  Not needed for the definition, open as a comparison: the generating maps over all of the site have the same
  injective objects as those over the representatives (isomorphic squares give isomorphic generators), and the left
  Kan extension of a generating map along `𝔾_m × −` is the generating map over `𝔾_m × U`; together they say that the
  `J` closed under `𝔾_m × −` has the same injective objects as the generating maps.
- [ ] Lean gaps (`research/archive/lean-stacks-comparison.md` §4, §6; SPEC §5.7): 65 motivic items without a statement; the packages
  M5–M9 in `research/lean-next-steps.md` §3 are open, and of M4 the items that wait for `cd k ≤ 2` and for the rational Adams eigenspaces of K-theory.
- [ ] Lean, first proofs after v0.5.0 (`research/lean-next-steps.md`; E1–E5 and Freudenthal's theorem are done):
  Blakers–Massey (§5), the smash powers of `𝔾ₘ` and the simplicial circle (§6, V4, V5).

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
  the file of 2026-12-21) and hand what is relevant to the literature campaign.
- [ ] Du 2026 (arXiv 2612.28733), not entered: the Witt layers $L_s/L_{s+1}$ and $(C_2)_{-(2i+s)}\simeq\W/2\W$ (Theorem 5.14), the
  transcendence degrees of Corollary 4.8 and the finite quotients of §6 (no cells). Characteristic 2 stays open (`pi1_s1_gm_open`).
- [ ] Baer 2026 (arXiv 2609.23984; SPEC §2.3.2), what is left: the 127 groups for $n\geq36$, which need a larger window (`n_max` is 35); the groups behind the orders, where a source gives them
  (first the joint work with Balderrama, Belmont and Isaksen that the paper announces for the metastable groups); 14 ranges that counting along the EHP sequence narrows, our own argument, not
  entered until it has a second reading.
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
- [ ] Generators (SPEC §13.52, §13.53), what is left: the unstable groups at
  odd primes, and at 2 from stem 32 on (Oda 1979 for $n\leq8$ in stems 32 and 33, Miyauchi and Mukai for stem 32) (check them as in `tests/test_unstable_elements.py`); the stable stems from 30 on, where some differentials are open in the ledger and hidden extensions become frequent; the motivic stems.
- [ ] The same: from stem 22 on the unstable tables end in stable elements with Mimura's and Oda's names ($\varepsilon\kappa$, $\bar\rho$, $\phi$, $\delta$, $\bar\mu\sigma$, $\varepsilon\bar\kappa$, …). Say with a source which combination of the
  generators on the pages of the stems each one is (`node web/build.mjs` keeps them apart, `web/site/elements.mjs`, `FOREIGN`).
- [ ] Bendersky–Davis 1992 (2-primary $v_1$-periodic homotopy of $\operatorname{SU}(n)$): only Theorem 1.1 was looked at, nothing entered. The atlas has no place for $v_1$-periodic groups; they could stand as an essay, or as a check of the 2-primary groups of $\operatorname{SU}(n)$.
- [ ] Harris 1961, (1) to (3): the odd parts of $\pi_i(\operatorname{SO}(2m+1))$ where the atlas has only $\operatorname{Sp}(m)$ or the reverse. As a map rule this needs a base for the groups away from 2.
- [ ] Over ℝ (SPEC §13.58): compute Ext over ℝ from our table over ℂ by the ρ-Bockstein spectral sequence and check Tables 4, 5, 7 and 8 of Belmont–Isaksen against it.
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
- [ ] The stable J-homomorphism $\pi_i(\operatorname{SO})\to\pi^s_i$ in Lean (the two rules `j_so_injective`, `j_so_surjective`): the map out of
  the colimit `SOStablePi i` needs `jHom (n+1)` after the inclusion `SO(n) → SO(n+1)` equal to `jHom n` followed by the suspension,
  up to a sign that Konrad would have to choose (`research/lean-refactoring.md` §7.2); the statements are Adams' theorems.
- [ ] `/lean/statements.json` with all statements.
- [ ] Open problems with two stated alternatives (stems 70, 71, 82–87) as Lean statements.

Mathematics (to read before entering):
- [ ] `/maps/`: citations for ℙ¹-stabilization, stable complex and real realization, unstable fixed points and the
  underlying map (Morel–Voevodsky 1999, Voevodsky ICM 1998, Bachmann 2018, …), read at their locators.
- [ ] `c2_stable_pi_15_8`: a locator for the Bott class of $8+8\sigma$ in $C_2$-equivariant KO-theory and $\psi^3$ on it, and a
  second reading of the charts and of the order $8$ of the corrected $\rho\eta_4$.

Needs Konrad:
- [ ] The groups acting on spheres, what is left (SPEC §13.34; `research/new-atlases-plan.md` §3.6). In: $\operatorname{SO}(n)$ to degree 29 at 2 (Yang et al.; integrally to 25),
  SU(3), SU(4), Sp(2) to degree 27 integrally and to 36 at 2. Open: (1) $\pi_{29}(\operatorname{SO}(n))$ for $7\leq n\leq14$ is open in the source; $\pi_{28}(\operatorname{SO}(11))$ is one of two
  groups (entry `yang_2026_so_28_n11`). (2) The $3$-component of $\pi_{29}(\operatorname{SO}(n))$ for $n\leq14$: it comes from
  $\pi_{29}(\operatorname{Sp}(m))$, $m\leq6$, where the exact sequences leave several orders; the integral groups in degrees 26 to 28 are in (table `so_degrees_26_to_29_integral`). (4) No table at hand
  for $\operatorname{SU}(n)$, $n\geq5$, and $\operatorname{Sp}(n)$, $n\geq3$, in degrees 24 to 29 (stable ranges: $\operatorname{Sp}(n)$ is stable below $4n+2$; $\operatorname{SU}(n)$ below $2n$); $\pi_{28}(\operatorname{SU}(3))$ integrally (is the
  $3$-part, of order 9, cyclic?) and degree 29 of SU(3), SU(4), Sp(2) (the $3$-parts). (5) Kachi 1968 (Shinshu), the proofs, Oda 1978 and Furukawa 1978 outside degree 26, the proofs were not read; Mimura–Toda 1970 confirms the components at $p\geq5$ of $G_2$ and $F_4$ (cited); its proof on p. 326 has a false step that does not touch Theorem 4.2 (Dissent `mimura_toda_1970_thm_4_2_spin_step`).
- [ ] The exceptional groups, what is left (SPEC §13.37). In: $G_2$, $F_4$ to degree 23 integrally ($\pi_{22}(F_4)=\mathbb{Z}/27$), the 2-primary parts of $E_6$, $E_7$, $E_8$ to degrees 22, 25, 28 (Kachi 1968),
  the 3-primary parts of $G_2$ to $E_8$ to degrees 36, 34, 34, 33, 36 (Kachi–Mimura 1999, base `three_primary`), the components at the primes $p\geq5$ of $F_4$ and $E_6$ to degrees 33 and 31 (Mimura–Toda 1970, base `p_geq_5`), at the primes $p\geq11$ of $E_7$ and $E_8$ to degrees 41 and 81 (base `p_geq_11`, Konrad, 2026-12-21; $\pi_{74}(E_8)$ left out, erratum `mimura_toda_1970_table_6_e8_degree_74`). Open: the 2-primary parts of $\pi_{24}$, $\pi_{27}$ of $G_2$ (not stated in Yang et al.; degrees 25, 26 and 28 are in),
  everything of $F_4$ above 23 at 2 and at primes $\geq5$ above 33, integral groups of $E_6$ above 22 (the 2-primary parts stop there), of $E_7$, $E_8$ above the first ones (they need the components at 5 and 7, where neither group is quasi $p$-regular: no source at hand; Mimura's Handbook chapter
  has tables), the table of Kachi–Mimura prints 0 for $\pi_{11}(E_6:3)$,
  $\pi_{15}(E_6:3)$, entered as $\mathbb{Z}_3$ (erratum `kachi_mimura_1999_e6_degrees_11_15`; no finite summand, by the atlas's own argument from $E_6\simeq_{(3)}F_4\times B_2(9,17)$); $\pi_{26}(E_7:3)$ is "9 or 3" in the paper.
  Lean: all five groups are defined (`ExceptionalGroups.lean`), nothing about them is proved (not even that they are compact and connected); for $E_7$ and $E_8$ the identities behind the definitions (Yokota's Lemma 4.1.1, the Jacobi identity of $\mathfrak{e}_8^{\mathbb{C}}$) are checked only numerically (`lean/numerics/yokota_check.py`); open are these identities in Lean and the four maps
  ($G_2\to S^6$, $\operatorname{SU}(3)\to G_2$, $G_2\to\operatorname{SO}(7)$, $\operatorname{Spin}(9)\to F_4$).
- [ ] The motivic groups (G7), what stays open after the atlases of SPEC §13.54 and §13.56: the first unstable sheaf of $\operatorname{Spin}_n$ for even $n$, and the map $\GWsh^0_m\to\mathbf{I}^m$ or $\KMW_m/2$ behind the sheaf $\mathbf{D}_m$ for odd $n$ (Wendt suspects $0$); in Lean, $F_4$ to $E_8$, the stable groups and the maps (`research/motivic-groups.md` §6);
  the misprint in Proposition 3.15 of Asok–Fasel (1204.4538v3), once the journal version is compared. On the $C_2$ floor (§13.57): the stable $\operatorname{Sp}$ and $\operatorname{Spin}$ in positive weight, $\pi_{1+2\sigma}$ of the exceptional groups, both without a source; in Lean, $\operatorname{Spin}(n)$, the exceptional groups and the maps.
  J from $\operatorname{SO}(n)$ is from memory, not to be entered.
- [ ] Pages for the steps of a computation (`research/ext-pages-plan.md`, with a proposed change of the specification): Ext classical, over
  $\mathbb{C}$, $\mathbb{R}$, $C_2$ and over $BP_*BP$, then differentials and extensions. All decided 2026-12-21 (D5 in `research/interim-plan.md` §8, question 14: ℝ first, once its data is found outside charts).
  Open: P6 (differentials and extensions to stem 22), then P7–P9. In Lean over $\mathbb{C}$:
  the weight grading of the statement (it is the ungraded module), and the products $h_i\cdot$ in Lean.
- [ ] Ext in Lean beyond t ≤ 30 (over ℂ, classical, modulo τ): the fast check (`MotivicBitCheck.lean`) stops at 30 because it encodes ξ₁ to ξ₄ only. Next: a fifth variable, rows by weight and
  only modulo τ, one proof per degree; from t = 34 on `pairCheck` must allow units with a higher power of τ. The plan and the measurements are in `research/verified-programs.md` §7.
- [ ] Bounds for the stems 91 to 158 (`research/stem-bounds.md` §5): comparison with tmf, the next step towards groups.
- [ ] The stems 94 to 127 one by one, from the data set of Lin, Wang and Xu (ranges: `/ext/large/#ranges`): what is open in stem 93 are three questions on multiplication by 2; in 94, 98, 101,
  104, 105 and 123 one factor 2 of the order, each one differential (`research/stems-beyond-90.md`, "One open factor 2"). Settle them, and for the 3-primary part beyond stem 106 (upper bounds to stem 158: `research/odd-primes.md` §3, shown on `/ext/odd/3/`). The tables of `/ext/odd/` are from runs of at most 4 minutes; the runs of an hour and 32 GB per prime are to be done when the machine is free. Open there for Konrad (§4): the bounds as cells, Table A3.5 to stem 1000 as entries, two entries for `/dissent/`, publishing `oddnov`.
- [ ] From Ext to the stems by rules (`research/stems-procedure.md` §7, rows 3 to 5): the full Leibniz rule with all classical $d_2$ (needs a longer product table, a run to ask for), differentials from hidden extensions in $C\tau$,
  extensions as facts that rule E reads (`research/tau-extensions.md` §7), what the extensions beyond stem 90 say about the stems. The arguments there and rule F (§5) need a reader, and rule F a source over $\mathbb{C}$ for $2\theta_4=0$.
- [ ] Later (Konrad, 2026-12-24): a general engine for several spectra, `research/several-spectra-plan.md`; first read arXiv 2412.10876. When to begin is in its §2.
- [ ] Parked (Konrad, 2026-12-16: not now): a page on the K(1)-local sphere and the $v_1$-periodic part of each stem,
  `research/k1-local-page.md`.
- [ ] The fixed point map on $s=2w$ (problem `c2_fixed_points_split_diagonal`, rule `fixed_points_split_2w`): a second reader for what the
  second Claude session left out for $8\leq w\leq30$ ($\bar\sigma^2=\nu^2\kappa_1$, $\eta_4^2=0$, the two Ext computations, the generators); open from $w=31$. Best candidate found for a failure: $w=45$, where the
  square of $\{\Delta h_1g\}$ is nonzero in $\pi_{90}(\mathrm{tmf})$; not computed.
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

### Code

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

- [ ] Lean, PaperLib reused without depending on it (efforts `paperlib_*`, `research/archive/lean-paperlib-comparison.md`):
  mirror its `adamsDenom` to kernel-check the values of `adamsM` (`Core.lean`) for $s=4,\dots,22$ (mathlib only,
  Apache-2.0 attribution).
  Each definition is read for fidelity before it is mirrored (PaperLib is
  machine-generated).
- [ ] Lean upstream (Konrad, 2026-12-10, `DEVELOPMENT_PLAN.md`): offer `Equivariant.lean`, `RepSphereSmash.lean`,
  `EquivariantSmash.lean`, `EquivariantHomotopy.lean`, `EquivariantSuspension.lean` and `EquivariantStable.lean` to TauCeti, later to mathlib; first their conventions (file layout, naming, `module`, docs) and whether the based
  equivariant mapping space belongs in `Topology/Homotopy/Equivariant`.
- [ ] Lean on TauCeti (SPEC §5.4, `research/archive/lean-tauceti-comparison.md` §3c): move the nightly tag when TauCeti's
  HomotopySpheres roadmap lands the stems 1–6 (9.1–9.4) or the seventh stem (9A.1), and prove the matching cells. If it lands Freudenthal (3A.4), compare with `Freudenthal.lean` and keep one proof.
- [ ] Lean, the formalized Stacks project (`research/archive/lean-stacks-comparison.md` §1): not a dependency; re-check when
  it publishes tags and an olean cache, or shares a mathlib commit with a TauCeti tag.
- [ ] Lean: mathlib asks for the `module` keyword in importing files (warning only); adopt when stubs need `public` exports.

### The proof paper (`paper/README.md`)

- [ ] Sketches of our own conclusions, to be proved in full (the `gap` in `paper/graph/` says what is open): `c2s:split`, `c2s:pi-15-8`, `c2s:weight-12`, `com:toda-65`.
- [ ] Rule H (`com:rule-h`) is a sketch: the facts on the synthetic sphere of the $\mathbb C$-motivic Adams spectral sequence have no source yet, or need a proof.
- [ ] Next, in the order of use: proofs instead of citations for the rational stems, the exponents, Bott periodicity and the $e$-invariant; then the motivic stable stems.
- [ ] Konrad: whether the PDF goes on the site.

## M14 — `v1.0.0`, with a DOI (after M13)

- [ ] Konrad: the GitHub settings still missing on 2026-12-16 (`research/archive/going-public.md` §2.6): a ruleset on `main` (no force push, no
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
