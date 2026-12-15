# TODO

Open tasks only. Finished work goes to `CHANGELOG.md`. The order of work is `DEVELOPMENT_PLAN.md` §2:
M10 (the site), M11 (the repository), M12 (submissions), M13 (data, as much as possible), M14 (public, DOI); the
sections below follow it.

## M10 — Ready to show

- [ ] The logo improved by a diffusion model (Konrad), from the SVG; then redraw the raster icons from it
  (`web/icons.mjs`). No diffusion model is installed here: a model download needs Konrad's approval.
- [ ] Konrad: `web/assets/logo-1024.png` as the repository's avatar and social preview (GitHub settings).
- [ ] Preview images after an accepted contribution: the server rebuilds without a browser, so a changed low-index
  cell keeps the old card until `node web/og.mjs` runs here (`check.sh` then fails until it does).
- [ ] Server (role `spheres`, server repo): `/assets/data/*` may be cached for good (`Cache-Control: public,
  max-age=31536000, immutable`): the names carry a hash of the content. Today they are revalidated like every page
  (`no-cache` on every response, SEO audit 2026-12-07). Prepared in the server repo (39dbd93), waiting for its push and
  the playbook run on Konrad's word.
- [ ] End-to-end smoke on the `SPHERES_WRITE=0` tree as deployed (CI and `check.sh` test only the tree with the
  write path).
- [ ] At each release tag: an entry in "What's new" (`web/content/news.md`, readers' terms) and `version` and
  `date-released` in `CITATION.cff`; at `v1.0.0` the first entry loses "not yet released".
- [ ] The grid map (SPEC §13.28), what is left: draw only the cells in view; the current view in the address. The
  static HTML table of the default view (in the atlas page since M10's page size, each value also as plain text)
  moves to its own page `/<atlas>/table/`, linked from the map, for readers without JavaScript and for language
  models, beside `atlas.json`.

### Search (SEO audit 2026-12-07, second round: 83/100; local report `private/SEO-AUDIT-2026-12-07.md`)

- [ ] Main-thread time on `/` and `/classical-unstable/` (Lighthouse TBT 550–680 ms; `gridmap.js` 439 ms, about
  16k DOM nodes, 2,600 buttons, which also fill an agent's accessibility-tree cap): build the grid in chunks
  (`scheduler.yield`), delegated handlers, a roving tabindex. Worked: TBT under 200 ms on mobile.
- [ ] `firstAppearance` of an item is the citation marked original, else the oldest work cited; where the data
  mark a textbook original (π₆₁ˢ names Ravenel 2003, Hopf's theorem Hatcher), name the first source instead (data work).
- [ ] Phone: wide tables clipped with no scroll cue (`/classical-unstable/s/10/`, `/lean/`); tap targets under 24 px;
  the main navigation wraps to three rows.
- [ ] Extracted text: the 434 formulas KaTeX renders carry their MathML and TeX annotation into extracted text (each
  reads about three times); 33 titles are still over 70 characters (long qualifiers kept to tell items apart, 3 over 90).
- [ ] Smaller: the Mimura and Mimura–Mori–Oda table pages that cover the same cells do not link each other; stem pages
  0–19 name Hatcher in their first sentence (the original is Toda 1962); π₃(S²) cites Hatcher, not Hopf 1931, and does
  not link `classical_hopf_iso`; `//about/` answers 200 instead of a redirect; HSTS without `includeSubDomains`; no
  `security.txt`; the home page's JSON alternate is the classical unstable cells, not `/data/cells.json`.
- [ ] Full audit 2026-12-09 (81/100; local report `private/seo-audit-2026-12-09/`), left open from its plan: stem titles with
  the value and the "61-stem" form, set once in the generator; the two pairs of competing table pages (Hatcher p. 339 and
  Toda 1962; the two Mimura–Toda 20-stem pages) named by source and linked to each other; sitemap `lastmod` from content
  changes only (340 of 655 carry the build date); `.tablewrap` containment (`/classical-unstable/t/toda_unstable_table/`
  scrolls sideways at 390 px) and a scroll cue; nav of three rows on a phone; `/favicon.ico`, a manifest, theme-color,
  twitter:image; public text with internal ids, audit notes, "τηϵand", empty `h2.drawer-title` on 130 pages, 38
  descriptions over 160; motivic and C₂ sphere pages overlap (the cell chooser inside `<main>`); locators in the
  classical sphere rows from stem 6 up; thin technique pages; Datasets with version, dates and keywords, a DataCatalog
  on `/data/`, DataDownload with name and size; "Also written" on the motivic and C₂ sphere pages.
- [ ] Server repo (role `spheres`), not here: `immutable` with a year's max-age for the hashed data and font files, an
  ETag on `/atlas.json` and `/data/cells.json`, `//about/` redirect, HSTS `includeSubDomains`, `security.txt`.
- [ ] Search Console, about 2026-12-16: of 16 URLs inspected on 2026-12-09, 9 were indexed, 2 discovered and 5 unknown
  (`/refs/`, an item page, an `/f/` page, a table `/lean/` page); the first queries.
- [ ] Search Console, about 2026-12-14: sitemap warnings at 0 (they date from the staging robots.txt), the home page
  indexed; then the queries.
- [ ] Konrad: a link from konradvoelkel.com to the atlas (the subdomain has no links of its own yet). The external
  SEO report of 2026-12-09 (section E) adds, all yours to do: the nLab pages on stable and motivic homotopy groups of
  spheres and Wikipedia's "Homotopy groups of spheres" (a reference or external link), Lean Zulip (`#maths`) and the
  Tau Ceti / mathlib community project lists, an arXiv or survey citation (`CITATION.cff`), a Zenodo DOI
  (`.zenodo.json`, M11).
- [ ] Search Console, two weeks after the deploy: the 36 table `/lean/` pages (indexable, with their own text since
  2026-12-09) against the thin-content risk the report names; if Google leaves them unindexed, `noindex: "follow"`
  for those with nothing proved in `tableLeanPage`.

## M11 — Ready to publish the repository (PLAYBOOK §5.10)

- [ ] On the day of the flip, if much has landed since 2026-12-08: gitleaks once more over all refs
  (`research/going-public.md` §3, B2).
- [ ] Release metadata still missing: `.zenodo.json` (dataset; CC BY 4.0 data, MIT code).

## M12 — Submissions

- [ ] Konrad: the go-live test draft (suggested: one, at go-live), question 20.
- [ ] Write path on the staging site, switched on 2026-12-06 (server TODO B57): the live checks (page shows vote
  and submit, `/mod` login, a vote and a doubt through moderation, a test submission rejected), then one real
  "Draft with Claude" on Konrad's word (up to $1.50) and a check of `/mod/ledger`, then the Playwright smoke
  against the live origin. Konrad: review the new privacy text and Impressum line (Claude API paragraph:
  Anthropic's DPA/SCC wording).
- [ ] The Anthropic API key is hAInrich2's for now; Konrad supplies a separate key for spheres when the project takes
  off (server vault `spheres_anthropic_key`, then `make site TAGS=spheres`).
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
- [ ] Papers to obtain for the literature campaign: `research/literature/for-konrad-pdfs.md` (local), §1 (Oda 1979;
  Oka's three Hiroshima papers, open access on Project Euclid; lower priority Morel's rationalized preprint, Mimura's
  Handbook chapter, Friedlander AM 104) and §2 (cited pre-1960 classics); §3 lists what could not be obtained.
- [ ] Isaksen–Wang–Xu's 2023 table against the 2020 survey (decisions 36–37, local sheet): stem 40 (open Dissent entry
  `iwx_stem_40_two_versions`; the 2023 value agrees with Ravenel and Kochman), and stems 84, 86, 87, which the 2023 table
  narrows (87 determined). Before entering: a check that no later paper revises 84–87.
- [ ] Problem statuses from C-25/D-18, as entered unless Konrad says otherwise: `morel_rational_witt_cohomology_conjecture` is `proved` on DFJK's word (Morel's form uses Nisnevich cohomology of $S$, theirs Zariski cohomology of $S_\mathbb{Q}$; not compared); `smooth_models_of_motivic_spheres` is `partly` as of ADF v3 (2015), later work on their Conjecture 2.3.3 not searched. DFJK's introduction (p. 9) prints the Adams weight as $(n)$, Corollary 6.2 as $(i)$: an erratum entry only if wanted.

- [ ] Lean, unstable C₂ (`Equivariant.lean`, `RepSphereSmash.lean`, `EquivariantSmash.lean`, `EquivariantHomotopy.lean`,
  `EquivariantSuspension.lean`, `EquivariantStable.lean`, `EquivariantFixedPoints.lean`, SPEC §5.1): that `C2StablePi` does not depend on the start of its sequence, and
  that `c2Stab` is a homomorphism for `a > b` and does not depend on the term it goes through; that the trivial suspension is
  TauCeti's under the underlying map (up to the sign of the cube identification), and then the underlying map of the
  stable stems. For the fixed-point map `c2StableFixedPoints`: that it commutes with `c2Stab` and the unstable
  `c2FixedPoints` (the same two identities, through `c2SuspensionIter` and `c2SignSuspensionIter`), and the proofs of
  `fixed_points_negative` and `fixed_points_split`.
- [ ] Lean, motivic sheaves (`SmoothNisnevich.lean`, SPEC §5.1): that the restriction of TauCeti's `𝔾ₘ` to `Sm/k` is
  already a Nisnevich sheaf (continuity of the forgetful functor `Sm/k ⥤ Sch/k`, without all pullbacks in `Sm/k`), so
  that `GmSheaf` needs no sheafification and its sections over a field are `kˣ`; that `Sm/k` of finite type gives the
  same sheaves.
- [ ] Lean, every placeholder replaced by a definition, in five milestones:
  `research/lean-placeholder-milestones.md` (a proposal of 2026-12-14). Decided: definitions,
  not axioms; the sheaves on all morphisms are Morel's; `EtalePi` is the Bousfield–Kan completion of the classical
  sphere. Its §5 has the statements of Gabber's lemma as read, §6 the pieces of the formalized Stacks project
  worth imitating, §9 Colliot-Thélène–Hoobler–Kahn's theorem as read. Milestones 1 and 2 are cut
  into work packages for agents with a fresh context in `research/lean-milestones-1-2-work-packages.md`
  (rules, what exists, a statement, a route and a size per package), checked by reading on 2026-12-14; its
  §5 says what is still not known (sizes; package 2.6 on finite fields and the sub-lemma of 1.12 are ours
  and not reviewed) and lists misprints to check and enter.
  Konrad to decide: the order, when building starts, and what the two statements over ℤ_(r) mean.
- [ ] Lean, milestone 3 (`GWSheaf`, `KSpSheaf`, `TprimeSheaf`, `FSheaf`): packages 3.1–3.5 of
  `research/lean-milestone-3-work-packages.md`. Built of 3.1: the shifted dualities of complexes in general
  (`ComplexDuality.lean`) and their instance for vector bundles, with pullback (`VectorBundleDuality.lean`);
  pullback preserves quasi-isomorphisms of bounded complexes of vector bundles (`VectorBundleQuasiIso.lean`).
  Open of 3.1: that the dual does (`DualPreservesQuasiIso`, a Prop; needs the stalks of the dual); the `erw` in
  `ComplexDuality.lean` to replace by lemmas. Package 3.2 is built (CHANGELOG 2026-12-15); its test `GW00EqGWSm` is a Prop,
  neither proved nor assumed. Negative degrees are defined as Witt sheaves (Konrad, 2026-12-15); 3.6 states the
  comparison later. Built of 3.3: `WaldhausenS.lean` (`wS•`), `HermitianR.lean` (`(wR•)_h`, the map (4.1)),
  `GrothendieckWittSpace.lean` (`GWGroup 𝓔 x₀ n`, π_n of the homotopy fibre at a given base point),
  `GrothendieckWittSpaceFunctor.lean` (form functors act on both simplicial categories, commuting with (4.1)).
  Open of 3.3, in order: the map of homotopy fibres and of `GWGroup` (TauCeti `MappingPathFiber.map`), with the
  change of base point along an isometry `Φ x₀ ≅ x₀'` (an edge of the diagonal, `homotopyGroupTransport`);
  isomorphic form functors give homotopic maps (a simplicial homotopy of the diagonal nerve as in TauCeti's
  `nerveHomotopy`, realized by `SSet.Homotopy.toTop`); smallness through a small model of `sPerf X j` (transport
  the form category along `equivSmallModel`); for `sPerf`: `ConfDualClosed` (duals of degreewise split sequences)
  and the zero form as base point; the presheaves and sheaves. `π_1` is a group but not shown abelian: `GW_1`
  needs a decision (Konrad) before its sheaf exists. Then 3.4, 3.5.
- [ ] Lean, the K-theory sheaves: what the two statements over ℤ_(r) mean (placeholders
  `GWSmOverRing`, `WittSheafSmOverRing`; Konrad to decide; the plan's proposal is the unramified sheaf on flat
  morphisms over a Dedekind base).
  `KM`, `KMW`, `GW`, `WittSheaf` are defined on the smooth schemes with flat morphisms; what is built and
  decided is in `research/lean-k-theory-sheaves.md` §4, §4.1, §4.2. The order of 2026-12-11 (comparison of
  the symbols, `KMW`, `GW` and `WittSheaf`, Kerz's improved Milnor K-theory) is through; what is next is
  Konrad's to say.

  Open for `GW` and `WittSheaf` (the definitions are decided, §4.2 of the note): Morel's Lemma 2.10 in
  characteristic 2 (needs the Grothendieck–Witt ring of symmetric bilinear forms); the second residue of the
  Witt ring and that it is the residue of `MilnorWittResidue.lean` under the comparison; that the comparison is
  a ring isomorphism; the statements $GW(\mathbb{R})\cong\mathbb{Z}^2$ etc. of `Companions.lean` for
  `(GW ℝ).sections`.

  Open beside it, for `KMW`: Morel's Theorem 2.22; that `kmwToKM` (`MilnorWittComparison.lean`) is an
  epimorphism of sheaves with kernel $\eta\,\mathbf{K}^{MW}_{n+1}$ (proved over fields and on the sections
  over $\operatorname{Spec}k$ only; multiplication by $\eta$ as a map of sheaves is not defined); the quotient
  $K^{MW}_*(R)/\eta$ as a ring isomorphic to $K^M_*(R)$ (the kernel and the surjectivity are proved). The
  Milnor files (`MilnorSections.lean`,
  `MilnorNisnevich.lean`, `MilnorSheaf.lean`) repeat the proofs of `UnramifiedSheaf.lean` for Milnor K-theory:
  rewrite `KM` as an instance of `UnramifiedTheory`.

  Toward `GWSheaf` (`research/lean-k-theory-sheaves.md` §4.4; definitions, no axioms): Quillen's K-groups of
  an exact category and of a ring are there (`QuillenK.lean`, `KRing.lean`). Open, in order: the K-groups of a scheme (the exact category
  of vector bundles and its pullback); exact categories with duality and the hermitian Q-construction, for
  $GW^0_n$ and $GW^2_n$, $n\ge0$; the shifts 1 and 3 (complexes with shifted duality); the negative degrees;
  the sheafification. Beside it: Quillen's Theorem 1 (`QuillenK.ZeroIsGrothendieckGroup`), and functors
  between universes.

  Open statements beside it: `SymbolsLocallyBijective k n` over an infinite field (Kerz 2009; with it the
  comparison `kmSymbolsToKM` is an isomorphism, `MilnorComparison.lean`); `ImprovedIsUnramified k n` over every
  field (Kerz 2010, Proposition 10 (8); `MilnorImproved.lean`), for which first $K^M_n(F)=\hat K^M_n(F)$ for a
  field (his (4)), the map `KMImproved` to `KM`, and that $\hat K^M_n$ commutes with filtered colimits; that the symbol $\{1+t,1+t\}$ is
  non-zero in the stalk of `KMSymbols` over $\mathbb{F}_2$ (proved on rings only); on a regular local ring a
  class of $K^M_n(A)$ that is zero in the fraction field is zero in every residue field (induction on the
  dimension; the step at one discrete valuation is proved, `map_residue_comp_eq_zero`); `KMPointwise` in
  degrees 0 and 1; `KMW`, `GW`, `WittSheaf` in characteristic 2, over small fields and over $\mathbb{Z}_{(r)}$.
- [ ] Lean, the map rule `abh_p1_freudenthal_iso` has no statement since π_{a,b} has levels (SPEC §5.1): its range
  reaches a = b, a sheaf of sets. The set level is a definition now; what is missing is the stabilization on it (a
  map of sheaves of sets into the underlying sets of `StablePi`, and the same on the group level `a = b + 1`), or a
  statement on the abelian part of the range only.
- [ ] Lean, motivic homotopy theory (`MotivicHomotopy.lean`, `MotivicHomotopySet.lean`, `MotivicPoint.lean`, SPEC
  §5.1): `π_{a,b}` is a definition at all three levels (`a ≥ b` sets, `a ≥ b + 1` groups, `a ≥ b + 2` abelian), and
  the set level is the underlying sheaf of sets of the group level.
  Open, in the order of what a statement needs first:
  Eckmann–Hilton for TauCeti's `π_n`, `n ≥ 2`, so that the abelian level is the group level with a commutativity proof
  and not the abelianization, and with it the comparison of the abelian level with the other two;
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
- [ ] Lean, the atlas maps that are still the placeholder `AtlasMap` (SPEC §5.1, the eleventh part). The
  realizations `complex_unstable`, `real_unstable`, `complex_stable`, `c2_stable_realization`: a realization functor
  on motivic spaces (the complex or real points of a smooth scheme as a space, its left Kan extension, and that it
  inverts the maps the fibrant replacement is built from: Nisnevich squares to homotopy pushouts), nothing started.
  `completion`: the Bousfield–Kan $\ell$-completion of the classical sphere behind `EtalePi` (decided 2026-12-14;
  not an étale homotopy type of schemes).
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
- [ ] Lean gaps (`research/lean-stacks-comparison.md` §4, §6; SPEC §5.7): 78 items without a statement, none classical
  (localized sheaves 54, open sheaf values 14, symbols 7, qualifiers 2, `two_part` 1): new motivic placeholders are
  welcome, small honest definitions better (Konrad, 2026-12-07); first a study of which notions a statement can get
  without a proof obligation.

- [ ] Leads pipeline (`research/leads-pipeline.md` §12; built 2026-12-07, nothing live): a GitHub machine user and its
  fine-grained token; a separate Anthropic key; both into the server repo's vault; repository settings (allow
  auto-merge; ruleset on `main` requiring `data-and-site`, `lean`, `leads-gate`; the four labels); `weekly.bot_login`
  in `scripts/leads/config.yaml` set to the machine user's login; then `site/deploy-app.sh` and `spheres_leads: true`
  in the server inventory (role steps prepared in the server repo, committed, not applied). The first real weekly run
  only on Konrad's word (it spends about $3.50); then `spheres_leads_pr: true`.
- [ ] Leads pipeline, open decision: its ledger shares `spheres.db` with the submissions (group `spheres` can read
  e-mail addresses); split the ledger into its own database (`service/store.py`, `service/mod.py`) or accept it.

### Data

Decided on 2026-12-08 (Konrad delegated the data items): what is unclear in a source is an `unclear` Dissent entry in
the atlas, not an item here.

- [ ] The 2026 resolution release (effort `resolution_lean_2026`, note `beyond_char_p_inverted_and_resolution_2026`):
  watch for the human-written preprints and an audit of the Lean definitions and axioms; then move the effort on from
  `announced` and look again for a source deriving integral characteristic-$p$ values from resolution. Checked
  2026-12-11: the release page still sits behind a bot check, no preprint on arXiv, no public record of a con-leche
  run on the GitHub mirror. Konrad to decide whether the kernel-checked comparator statements change the rule of
  2026-12-07.
- [ ] New literature: once a month, look on arXiv (math.AT, math.AG, math.KT) for new papers on homotopy groups of
  spheres in the atlases' theories and triage them (the campaign's proposals are all applied). Next look: early
  January 2027.
- [ ] $C_2$-unstable atlas, beyond the equivariant degree (in since 2026-12-08): low stems. An arXiv search
  (2026-12-08) found no further unstable values; tom Dieck II.4 gives none for $p-q\leq1$.
- [ ] Explicit rational stems over Spec ℤ (proposal C-25): DFJK Cor. 6.2 with Borel 1974 and Soulé 1979 gives
  $\pi_{-1,-(2k+1)}(\mathbb{1}_\mathbb{Z})\otimes\mathbb{Q}\cong\mathbb{Q}$ for $k\geq1$ and $0$ elsewhere with $m\geq1$.
  Needs a source that is not on arXiv (Weibel's handbook chapter on the K-theory of rings of integers, or Borel and
  Soulé): a download for Konrad's approval.
- [ ] `p_adic_field`: the property `finite_cd_level_4` needs a source at a locator (Lam, or Serre's *Galois
  Cohomology*; neither on arXiv). `cd_le_2` and `nonreal` are in since 2026-12-08.
- [ ] Numerology (Konrad, 2026-12-06: a "why" for every number in the stable stems): still without one are most
  2-primary summands outside the image of J and the $\mu$ family ($\mathbb{Z}/8$ in 18, 20, 44; $\mathbb{Z}/4$ in 34,
  38, 40, 60; the many $\mathbb{Z}/2$: Adams spectral sequence, tmf where a source says so). The 3-primary classes of
  stems 31–80 have their note since 2026-12-08.
- [ ] Frontier (`scripts/frontier.py`): the next cells of the list (the atlas-internal gaps of the first 32 are closed,
  2026-12-08). $\pi_{-1,-4}$ over ℂ ($=0$, 2-completed) needs a source that Ext over ℂ vanishes in negative stems
  (Isaksen, *Stable stems*, arXiv 1407.8418, not yet read).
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
- [ ] Rationalized values $K^{(1)}_j\otimes\mathbb{Q}$ over a field (2,017 links from the motivic unstable atlas, and
  the cells of `dfjk_rational_stems_*` in weight −1) still print unevaluated: they vanish for $j\neq1$ since
  $H^n(k,\mathbb{Q}(1))=0$ for $n\neq1$ (π_{14,−1}(𝟙_ℂ)⊗ℚ = K_16^{(1)}(ℂ)⊗ℚ = 0). Needs a data change: a rule or an
  evaluation for the symbol `KadamsQ`, read at a locator (Mazza–Voevodsky–Weibel, Theorem 4.1, or the like). In
  higher Adams weight the vanishing for $n\leq0$ is Beilinson–Soulé, a conjecture over general fields.

Finding one's way:
- [ ] Drawer: "Why this number: N notes ↓" under Source (the notes start about 2,270 px down); carry the line "Written
  by Claude from the cited passages" into the drawer's notes.
- [ ] Figures: one on `/notes/` (orders of the image of J per prime against the stem), and one on the home page (the
  Hopf fibration, or the stem-k diagonal of the grid).
- [ ] nLab links per atlas, map and technique (the concept map of the atlases and maps is on `/maps/` and the home page).
- [ ] `/open/`: a "Known parts" column (2-complete, rational) beside each open cell (the tables are split into one page
  per atlas since 2026-12-07).
- [ ] `/refs/`: "Sources not yet seen" links the heading under the poster, so the poster is cut off above; put the
  anchor on the poster, and the poster nearer the top (it comes after 174 references).
- [ ] Base buttons with long labels ("p-adic field F (finite over Qₚ)", "field k of characteristic 2", "Spec ℤ₍ₚ₎, p>5
  prime" beside "char 0", "ℂ"): short labels, the long form as tooltip.
- [ ] Narrow table columns on a phone still break words ("Moti/vic, unst/able" in `/maps/`' "From → to", `/lean/`'s
  atlas column, item pages' "Cells shown"): shorter labels or a stacked layout below 40rem.
- [ ] `/news/`, "What the first release will contain", names neither `/data/` nor the Lean proofs.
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
- [ ] `/maps/`: citations for ℙ¹-stabilization, stable complex and real realization, unstable fixed points and the
  underlying map (Morel–Voevodsky 1999, Voevodsky ICM 1998, Bachmann 2018, …), read at their locators.

Needs Konrad:
- [ ] Dissent entries that rest on the atlas's own argument (Yiğit 2021; Asok–Wickelgren–Williams Conj. 5.2.10):
  whether the authors were told (the entries say "Argument drafted by Claude; not checked by a second reader").
- [ ] The motivic unstable page's start sphere: S^{1,1} (π₁,₁(S¹,¹) in view) instead of S^{3,2} is a one-line
  `default_target` change, but it breaks existing `/motivic-unstable/#cell=` links and smoke tests that assume S^{3,2}.

### Code

- [ ] Sphere stories (second step): a Lean placeholder for "S⁷ ≃ the unit octonions" (and S³ ≃ unit quaternions, S¹ ≃ unit
  complex numbers) as a `formalization_target`; more stories (S⁶: almost complex structure from the octonions, Borel–Serre, and the open question
  of a complex structure, no source in the library yet; S⁵ = SU(3)/SU(2); S⁹ and others only with a source worth
  citing; other constructions of S³ and S⁷); a checklist of which spheres have a story, and a build warning for classical sphere pages
  without one; stories on the motivic and C₂ sphere pages (`about` with a target already validates, the paged pages do not
  render it yet); the two unverified notes (S¹, S⁷) wait for the Hopf-fibration and Hopf-construction passages; an
  octonion reference (Baez, "The octonions") is not in the library.
- [ ] Schema, with M9: let a `proved` item carry bounds without a value, so the image of J's summand family is
  `proved` instead of an open item labelled "bound only" (and the other 14 items labelled so).
- [ ] SPEC §15 M9: derivations as Lean certificates, with the engine (`model.candidates`, `resolve`, transport) moved from the plain data onto `scripts/atlas/domain.py`.
- [ ] Lean statements still missing (SPEC §15.5): `F^A1(1)` needs a placeholder for sheaves of non-abelian groups.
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
  HomotopySpheres roadmap lands Freudenthal (3A.4; then `freudenthal_iso`, `freudenthal_edge`,
  `hopf_edge_suspension_iso` and $\pi^s_0\cong\mathbb{Z}$), the stems 0–6 (9.1–9.4) or the seventh stem (9A.1), and
  prove the matching cells (about 56 by the comparison).
- [ ] Lean CI: watch the first GitHub run of the TauCeti cache, keyed on the pins and on the imports of `TauCeti.lean`
  and `Companions.lean` (a miss builds TauCeti from source within the job's 60 minutes; then a hit, or a restore of
  the same pins when only the imports changed).
- [ ] Lean, the formalized Stacks project (`research/lean-stacks-comparison.md` §1): not a dependency; re-check when
  it publishes tags and an olean cache, or shares a mathlib commit with a TauCeti tag.
- [ ] Lean: mathlib asks for the `module` keyword in importing files (warning only); adopt when stubs need `public` exports.
- [ ] Speed of the checks (Konrad, 2026-12-08: later, after the test-suite speedup): `family_candidates` is about
  half of `check_all` (14 million `expr.cmp` calls on the real atlas), and `contrib.apply` parses and checks the atlas
  twice more for its contract. The 3 s parse: `ruamel.yaml.clib` speeds the safe loader, not the round-trip one
  `load_rt` uses, so measure before adding it. Both change product code, not tests.
- [ ] Konrad: drop "CI on the owner's runner `ci-eu`" (needs the runner line in `ci-server` first): once the
  repository is public, a fork's pull request would run as root there (PLAYBOOK §3.7).
- [ ] PLAYBOOK: add this project's row to §1 and its column to §4, and a §7 entry.

## M14 — Public (after M13)

- [ ] Konrad: link the repository (public since 2026-12-08) to Zenodo; then publish `v1.0.0` as a GitHub release
  (Zenodo archives releases, not bare tags), and the concept DOI goes into README, `CITATION.cff` and the about page.
- [ ] Konrad, now that the repository is public (`research/going-public.md` §3 C1): the GitHub settings (a ruleset on
  `main` without required checks, secret scanning and push protection, Dependabot, private vulnerability reporting
  (off on 2026-12-08), approval of fork workflows, allowed actions with SHA pinning, label `data`, description,
  homepage, topics). Once private vulnerability reporting is on, `SECURITY.md` names it.
- [ ] Konrad: the announcement (where, when).
- [ ] A copy anyone can keep (Konrad, 2026-12-06), so the atlas stays citable if the site goes away: per release a zip
  of the built site that any static server serves (relative links, so it works from a subfolder; footer "archived copy
  of vX.Y.Z, commit …"; canonicals to the original), one A4 PDF per page and each atlas grid as a PDF on a page size
  computed from the grid (Playwright, locally like the preview images; attached to the release, not committed); all of
  it in the Zenodo record beside `atlas.json` and the `/data/` files. A page "Keep a copy" (linked from About and the footer): unzip and
  serve, or clone, `uv sync`, build and run `service.dev` as an editable edition. The built site is 172 MB, its largest
  page 1.8 MB (2026-12-07; the build stops above 2 MB).
