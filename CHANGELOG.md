# Changelog

## 2026-12-16 — Lean: the first C₂ proofs, and the test for Freudenthal's theorem

- Seven statements over $C_2$ are proved, the first outside the classical atlases (39 in all): the fixed-point map
  $\pi^{C_2}_{a,b}(S^{p,q})\to\pi_{a-b}(S^{p-q})$ is bijective for $a<p$ and for $b=0$, onto for $a=p$, and
  $\pi^{C_2}_{s,w}\to\pi^s_{s-w}$ is bijective for $s<0$; three vanishing rules follow (`EquivariantRange.lean`).
- Behind them: restricting equivariant maps from $S^{(b+1)\sigma}$ to the equator $S^{b\sigma}$ is a fibration with fibre
  $\Omega^{b+1}$ of the underlying space, with its exact sequence (`EquivariantRestriction.lean`, `EquivariantFibration.lean`).
- Hatcher's Proposition 4K.1 for two open sets (`CartesianUpTo.lean`): the gluing step of Rezk's proofs of the theorems of
  Freudenthal and Blakers–Massey. Neither theorem is proved yet.

## 2026-12-16 — the site's frame in LCARS style

- Konrad, from a mock-up: an elbow with the site's name and a bar over every page, its counterpart at the foot, a result's key
  statement and facts on tinted panels with an edge in the colour of their theory, section headings with a cap and a line
  (SPEC §13.32).
- The menu has eleven entries: source tables are under References, conventions, data and what's new under About, submissions and expert
  votes under Contribute, each with a row of buttons. The footer keeps the version, the licences, Impressum and Privacy.
- "All data" beside "Download raw data"; the remaining square buttons (copy, close) are rounded like the others.

## 2026-12-16 — wild guesses agree with what is known

- Konrad found π₂₇(S⁴) guessed as ℤ/4⊕ℤ/8 beside "contains ℤ/1365". A wild guess looked only at the proved values at a prime of
  its own base. It now respects everything the atlas knows of the group: bounds, "nonzero", the rank, the 2-primary values of
  the separate base, exponent rules, proved suspensions. A value that does not fit is corrected prime by prime
  (π₂₇(S⁴): ℤ/8⊕ℤ/4⊕ℤ/9⊕ℤ/3⊕ℤ/5⊕ℤ/7⊕ℤ/13); where the known facts cannot be compared with a guess (sheaves, K-groups), there is
  none. The build stops on a contradiction (`web/lib/guess.mjs`). Display only: no value of the atlas changed.
- Layout: the header, the table on `/tables/` and the start page hold with wide system fonts too (GitHub's checks had failed on them).
## 2026-12-16 — The integral unstable groups of stems 23 to 31, and what is unknown over C₂

- The atlas had every primary part of $\pi_{n+k}(S^n)$ for $23\le k\le31$, but not the integral groups, so 242 cells of the classical
  unstable atlas and the étale cells behind them said "unknown" (Konrad's question about $\pi_{28}((S^5)^\wedge_\ell)$). Two tables now hold
  the sums (234 groups; $n=2$ follows by the Hopf fibration). The same sum gives the 63 groups of stems 20 to 22 as Mimura and Toda
  print them (`tests/test_integral_assembly.py`). The étale table now reaches to stem 32.
- The table of $C_2$-stable stems goes to Milnor–Witt stem 12 (it stopped at 7, the last column with many values), and the sentence above
  every table says how many of its groups have no value.
- In the ℚ view a cell with a $p$-complete and a rational value shows the rational one.

## 2026-12-16 — Python 3.14, and a faster build

- Python 3.14 here and in CI. 3.13 stays supported: the server builds and serves the site with Debian's Python 3.13. Both write the same files.
- Each expression and each group of the data is parsed once and not again for every cell; the build of the browser data needs about half the
  processor time it needed before.

## 2026-12-16 — Code scanning: tags, links and backslashes

- The places that GitHub's code scanning marks are rewritten: HTML is turned into text by a scan instead of by repeated replacement, the links of
  the lookup only lead to this site, and a backslash in a cited URL is escaped.

## 2026-12-16 — No more "placeholders" on the site, a light/dark switch, one shape of button

- Every Lean statement is on definitions since v0.5.0, so the site no longer counts placeholders (Konrad): the section, the two cards, the
  column on `/lean/` and the line on every item page are gone. What the project defines itself, and that its agreement with the
  literature is in general not proved, stands under "What the names mean". The build stops if a notion is ever only an axiom again.
- A button in the header switches between light and dark; without it the site follows the system, as before. The choice stays in the browser.
- The atlases' plates and the console's other buttons have the same rounding (they were rectangular and pill-shaped).

## 2026-12-16 — Proved in Lean and proved in the literature told apart in the grids

- The status filter has "proved in Lean" and "proved in the literature, not in Lean here" as two choices (Konrad); `?status=lean`,
  `?status=literature`, and `?status=proved` for both, so older links keep their meaning.
- A cell proved in Lean says "Lean" in place of the ✓ and is tinted, also when the grid is zoomed out; it had a small ∎ after the ✓.

## 2026-12-16 — The code is under the Apache License 2.0

- All code of the repository (site, scripts, service, Lean) moves from MIT to Apache 2.0 (Konrad), the licence of mathlib and
  TauCeti, so that Lean files can be reused there without a change of licence. The data stay under CC BY 4.0, and what
  one adds to the data is still dedicated under CC0 1.0.
- What was published under MIT before, `v0.5.0` included, stays available under MIT.

## 2026-12-16 — Lean: clean-up, about 2,800 lines fewer

- What mathlib and TauCeti already have is taken from there: the homotopy fibre, homotopy equivalences, square classes, duals of
  complexes. Milnor K-theory is an instance of the general theory of unramified sheaves, no longer a second construction. The
  homotopy groups of motivic spaces are taken at the base point of one fibrant replacement.
- The definitions changed on the way (`KM`, `GWtilde`, the duality of complexes, the homotopy fibre, the motivic homotopy
  groups) were compared with the former ones. No statement of the atlas changed its meaning.
- General lemmas are prepared for mathlib and TauCeti in `ForMathlib/` and `ForTauCeti/` (`research/lean-upstream.md`); nothing was
  sent there.

## 2026-12-16 — Lean: $\mathbb{G}_m$ is the sheaf of units itself

- `GmSheaf` is now the restriction of TauCeti's sheaf $\mathbb{G}_m$ to smooth schemes, without sheafification: its sections over $U$
  are the units of $U$ by definition, over $\mathrm{Spec}\,k$ they are $k^\times$. Proved for it: the inclusion of the smooth $S$-schemes
  into all $S$-schemes is continuous for the Nisnevich topologies.
- The former definition is kept as `GmSheafified`, and the two are proved isomorphic by the sheafification map, so the atlas
  statements about $\mathbb{G}_m$ mean the same as before.

## 2026-12-16 — Long pages folded: one line per item

- `/dissent/`, `/refs/`, `/notes/` and `/maps/` show one line per item, which opens on a click (Konrad; SPEC §13.31). At 1,280 px `/dissent/`
  is 5 screens long (formerly 59), `/refs/` 14 (50), `/notes/` 5 (34), `/maps/` 6 (30). All addresses stay and open their item, without
  JavaScript too; "Open all" opens a whole page, and printing does so by itself.
- On a wide screen the sections of `/dissent/`, `/notes/` and `/maps/` stay in view beside the text. The map rules on `/maps/` are listed by map.

## 2026-12-16 — Every atlas has a sign: rails and board

- Konrad chose "Rails + board" from the directions drawn for the layout review (SPEC §13.30). An atlas's sign has three bars for motivic, two for
  $C_2$, one for classical, dots for étale; unbroken for stable, in pieces for unstable, with one gap for η inverted. It stands beside the atlas's
  name across the site, and as rails around the heading of its explorer pages. The console's atlas buttons became a board: theories
  from left to right, unstable over stable, with the maps between neighbours as arrows.
- The colours of the theories are new (blue, plum, red, slate): the old ones were hard to tell apart and close to status colours. They are on
  the bars only. The key is on `/conventions/`.

## 2026-12-16 — Tables: columns of short words are no longer squeezed

- A column of short words beside one of prose shrank to a few letters ("spaces (integral)" on four lines on `/open/classical-unstable/`,
  "Classical, unstable" on fourteen in a family's table): since 2026-12-06 cells may break anywhere, so the browser took one letter as a
  column's least width. The build now gives every column of a `.tablewrap` table a width from its own content
  (`web/lib/tables.mjs`, SPEC §13.23): one line for short columns, the rest where it saves the most lines. Of 484 tables, 189 had
  a broken column at 1,280 px and 344 at 390 px; 10 and 34 are left (long URLs, Lean names, values of many summands).
- On a phone the first column and the caption stay in view while a table scrolls, and seven table pages no longer scroll sideways as a
  whole; on paper wide tables are set smaller (`/tables/`: 8 sheets, formerly 40).

## 2026-12-16 — v0.5.0: every Lean statement on definitions, and new stable stems

- Release `v0.5.0` (Konrad), still a preview: no DOI, addresses may change. `CITATION.cff`, `package.json`,
  `pyproject.toml` and `lean/lakefile.toml` say 0.5.0; `/news/` announces the main changes since v0.4.0, all below: no
  placeholder is left in Lean, the stable stems 70, 71, 84, 87 and 90 are determined and 40 is corrected, the rational
  $C_2$-stems are complete, and $\pi_{15,8}$ is entered as the atlas's own conclusion.

## 2026-12-16 — The fixed point map on the line $s=2w$

- The map rule `fixed_points_split` claimed a splitting for $s\geq2w$ on Dugger–Isaksen's sentence. It now has the proved region
  $s>2w$; Crabb (1980) states the same strict range.
- On $s=2w$ there are two new rules: `fixed_points_onto_2w` (onto, every $w$) and `fixed_points_split_2w` (split for
  $0\leq w\leq30$), the second elementary for $w\leq7$ and the atlas's own derivation for $8\leq w\leq30$, stated by no source read and only partly
  checked by a second reader.
- The Dissent entry `dugger_isaksen_2017_split_citation` is narrowed to $w\geq31$.

## 2026-12-16 — The stem $\pi_{15,8}$ determined, $C_2$-equivariant and over $\mathbb{R}$

- New entries `c2_stable_pi_15_8` and `motivic_stable_pi_15_8_r`, the atlas's own conclusion, stated by no
  source read: the 2-completed group is $\mathbb{Z}/64\oplus(\mathbb{Z}/8)^2\oplus(\mathbb{Z}/2)^2$, and $\rho_{15}$ has order $64$.
- The Dissent entry `gi_bi_two_extension_stem_15_coweight_7` is resolved: Mahowald's table of 1967 has an extension split there
  that does not split.

## 2026-12-16 — Lean: the spectrum $\mathbf{KQ}$ is a definition, no placeholder is left (milestone 5, packages 5.4 and 5.5)

- `KQ` is the hermitian K-theory spectrum over every base: Grothendieck–Witt spaces of complexes of free modules, with the
  product with the Bott element as structure map. That it is the $\mathbf{KQ}$ of the literature is argued in the file, not proved.
- `PiF0KQ`, the last axiom of our own, is now $\pi_{s,w}$ of the effective cover of `KQ`. Every statement of the atlas
  is written on definitions built on mathlib and TauCeti; the five milestones are done. No further statement is proved by this.

## 2026-12-15 — Lean: the effective cover of a motivic spectrum (milestone 5, package 5.5 without its last step)

- `MotSpectrumOn.effectiveCover` defines $f_0E$ for every motivic spectrum $E$ over every base, by the small object argument.
  That it is the effective cover of the slice filtration is argued in the file, not proved.
- The last placeholder, `PiF0KQ`, stays until the spectrum $\mathbf{KQ}$ is defined (5.4).

## 2026-12-15 — Lean: the stable complex and $C_2$-realizations are definitions (milestones 4 and 5, packages 4.7 and 5.3)

- `complex_stable` and `c2_stable_realization` are the maps induced on complex points, on the colimit along the
  $\mathbb{P}^1$-suspension; that they commute with the suspensions is proved. Their 5 map rules need no placeholder (none is
  proved), and the axiom `AtlasMap` is removed: no atlas map is a placeholder any more.
- The colimit of the $C_2$-stems now starts at a multiple of the regular representation, like the motivic one (the same
  group).

## 2026-12-15 — $C_2$-stems: the two infinite lines; motivic Hopf maps on small spheres

- The rational $C_2$-stems are now complete: $\mathbb{Q}$ on the lines $s=w$ and $s=0$, $w$ even, $\mathbb{Q}^2$ where they meet, and
  $0$ elsewhere (Greenlees–Quigley; three families). A note describes the stems modulo nilpotent elements
  (Belmont–Xu–Zhang, `c2_stems_modulo_nilpotents`).
- New note `unstable_null_hopf_relations`: $\eta h=0$ and $\eta\nu=0$ already hold on small spheres over
  $\operatorname{Spec}\mathbb{Z}$, with the nonzero Toda brackets that follow (Dong, three papers).
- Two misprints recorded, both resolved: `bxz_2022_theorem_1_3_index`, `dong_2025_corollary_3_8_diagonal`.

## 2026-12-15 — Dissent: 13 entries settled, a wrong cell over finite fields corrected

- Corrected: $\pi_{-1,-2}\mathbb{1}[1/p]$ over $\mathbb{F}_q$ is $\mathbb{Z}/(q^2-1)$, not $0$ as Ormsby–Østvær §8.10 prints
  (new entry `ormsby_ostvaer_2014_finite_field_weight_minus_two`).
- New values: $\pi_{-2,-i-1}(\mathbb{1}^\wedge_2)=\mathbb{Z}/w_i$ over $p$-adic fields (`ormsby_padic_stem_minus_two`), and the order
  of $\pi_{-1,-i}$; seven 3-primary groups from Toda 2003 where his table and theorems differ. The degree of
  $\mathbb{A}^2\smallsetminus0$ stabilizes isomorphically over every perfect field.
- Entered as the atlas's own conclusions, stated by no source read: the 3-part $(\mathbb{Z}/3)^3$ of $\pi_{65}(S^9)$, where Toda's
  table and theorem lack a summand (new entry `toda_2003_cell_9_56`), and $\pi^{C_2}_{15,12}$, $\pi^{C_2}_{16,12}$,
  $\pi^{C_2}_{17,12}$, from Mahowald's table of 1967 (`c2_stable_pi_15_12` and its neighbours).
- Resolved: `oda_1977_pi_39_s_6`, `yigit_2021_pi_2_sigma_s_4sigma`, `abh_2023_thm_7_2_2_range`,
  `abh_2023_thm_7_2_2_part_2_even_d`, `abh_survey_c_times_indices`, `aww_conjecture_5_2_10_subscript`, `toda_1956_appendix_ii`,
  `bachmann_2021_example_1_2_positive_characteristic`, `ormsby_padic_copy_of_hz`, `gi_2024_two_extensions_stems_15_17`, the three
  entries on Toda 2003; narrowed: `dugger_isaksen_2017_split_citation`, `gi_bi_two_extension_stem_15_coweight_7`,
  `abh_survey_bijectivity_claim`.
- The atlas's 745 2-primary unstable values in the range of Baer's tables (arXiv 2609.23984) agree with his bounds.

## 2026-12-15 — Stable stems 70, 71, 84, 87 and 90 determined, 40 corrected

- The published machine computation of Lin, Wang and Xu decides the Adams differentials that Isaksen–Wang–Xu left open:
  $\pi^s_{70}$ and $\pi^s_{71}$ have the values Burklund–Isaksen–Xu announced, $\pi^s_{84}=(\mathbb{Z}/2)^5\oplus(\mathbb{Z}/3)^2$,
  $\pi^s_{90}=(\mathbb{Z}/2)^3\oplus\mathbb{Z}/8\oplus\mathbb{Z}/3$; $\pi^s_{85}$ is down to two alternatives. $\pi^s_{87}$ is from the
  2023 paper, which also narrows $\pi^s_{86}$.
- $\pi^s_{40}$ has the value of the 2023 paper, $(\mathbb{Z}/2)^5\oplus\mathbb{Z}/4\oplus\mathbb{Z}/3$ (the 2020 survey has one $\mathbb{Z}/2$ less).
- Three Dissent entries are resolved: `iwx_stem_40_two_versions`, `iwx_stem_85_alternatives`, `iwx_2023_stems_70_71`.

## 2026-12-15 — Lean: the unstable complex and real realizations are definitions (milestone 4, packages 4.5 and 4.6)

- `RealizationMaps.lean`: `complex_unstable` and `real_unstable` are the maps induced on complex points, and on the fixed
  points of complex conjugation, so their 9 map rules need no placeholder (none is proved). `AtlasMap` is left for the two
  stable realizations.
- Proved on the way: the presheaf of equivariant maps on the points of schemes is motivically fibrant; the points of
  `𝔾ₘ` over a field are its units; the sections over a field of a Nisnevich sheafification are those of the presheaf.

## 2026-12-15 — Lean: the sheaves over ℤ_(r) are definitions, a criterion for motivic fibrancy (packages 5.1 and 4.5a)

- `GWSmOverRing` and `WittSheafSmOverRing` are the Nisnevich sheaves of the Grothendieck–Witt and Witt groups of symmetric
  complexes of vector bundles, so the two statements over ℤ_(r) need no placeholder (neither is proved).
- `MotivicFibrantCriterion.lean`: a presheaf of Kan complexes with descent for the empty scheme, the distinguished
  squares and `𝔸¹` lifts against the generating maps (proved; `MappingPath.lean`, `MappingObject.lean`).

## 2026-12-15 — Lean: the η-periodic sheaves are a definition (milestone 5, package 5.2)

- `EtaMotivic.lean`: multiplication by `η` on the motivic homotopy presheaves, proved to be natural and to commute with
  the suspension; `EtaPeriodicPi` is a colimit along both, so its 4 statements need no placeholder for it (none is
  proved). `KanPiComm.lean`: `π_n` of a Kan complex is commutative for `n ≥ 2`.

## 2026-12-15 — Lean: the completed spheres are a definition (milestone 4, package 4.1)

- `BousfieldKan.lean`: the Bousfield–Kan completion of a simplicial set; `EtalePi` and the map `completion` are
  definitions, so the two statements of the étale atlas need no placeholder (neither is proved).
- `research/lean-milestone-4-work-packages.md`: the plan for the realizations.
- The motivic site `SmFtSite` has only separated schemes (Konrad): smooth, separated, of finite type, as in Asok–Fasel.
  The realizations need the complex points to be a Hausdorff space.
- `NisnevichHomotopy.lean`: the double mapping cylinder of a topological Nisnevich square is homotopy equivalent to the
  base. `ComplexPoints.lean`: for a distinguished square of the motivic site this holds on complex and on real points
  (packages 4.3 and 4.4, proved).

## 2026-12-15 — Lean: `GWSheaf`, `KSpSheaf`, `TprimeSheaf`, `FSheaf` are definitions (milestone 3, packages 3.3–3.5)

- `HomotopyFibrePi.lean`, `GrothendieckWittHigher.lean`: `GW^{[j]}_n(X)` for `n ≥ 2` functorial and small, its Nisnevich
  sheaf, and `gwSheaf S j n` for all integers `j`, `n`. `AsokFaselSheaves.lean`: `𝐓'_{2n+2}` and `𝐅_{2n+1}` as the cokernels
  by which Asok and Fasel define them. The four axioms are gone from `Core.lean`; the 9 statements that used them now speak
  about definitions (none is proved by this). Not proved and stated as Props: `GW1Comparison`, `GW00EqGWSm`.
- `DualQuasiIso.lean`: the shifted dual of a quasi-isomorphism of bounded complexes of vector bundles is one, on every
  scheme (`dualPreservesQuasiIso`), the axiom of Schlichting's Definition 1.37 that was still a Prop.

## 2026-12-15 — Lean: the Grothendieck–Witt space and the sheaf `GW_1` (milestone 3, package 3.3)

- `WaldhausenS.lean`, `HermitianR.lean`, `GrothendieckWittSpace.lean`, `GrothendieckWittSpaceFunctor.lean`:
  Waldhausen's `wS•`, the hermitian `(wR•)_h`, the map between them and its homotopy fibre (Schlichting,
  arXiv:1209.0848v3, §4.1–4.4), with the action of exact form functors.
- `SimplicialCategoryPi.lean`, `GrothendieckWittDeloop.lean`, `GrothendieckWittOne.lean`: `GW^{[j]}_1(X)`, defined as
  `π_2` of the next space of Schlichting's spectrum (decision of 2026-12-15), functorial, small, with its Nisnevich
  sheaf. That it is `π_1` of the Grothendieck–Witt space when `2` is invertible is a Prop (`GW1Comparison`), neither
  proved nor assumed.

## 2026-12-15 — Lean: Grothendieck–Witt and Witt sheaves in degrees ≤ 0 (milestone 3, packages 3.1 and 3.2)

- `ComplexDuality.lean`, `VectorBundleDuality.lean`: the shifted dualities `[-, 𝒪_X[j]]` of complexes, for vector
  bundles, compatible with pullback. `VectorBundleQuasiIso.lean`: pullback preserves quasi-isomorphisms of bounded
  complexes of vector bundles. That the dual does was still a Prop (`DualPreservesQuasiIso`; proved later that day).
- `GrothendieckWitt.lean` to `GrothendieckWittSheaf.lean`: `GW^{[j]}_0(X)` and `W^{[j]}(X)` by generators and
  relations (Schlichting, arXiv:1209.0848v3, Definition 1.39), functorial along exact form functors and pullback,
  small, and their Nisnevich sheaves on `Sm/S`; `gwSheafNonpos S j n` for `n ≤ 0`, with negative degrees defined as
  Witt sheaves. Removes no placeholder yet: `GWSheaf` also needs the higher groups (package 3.3). The test that
  `𝐆𝐖^0_0` is `GWSm` is a Prop (`GW00EqGWSm`).

## 2026-12-15 — Lean: vector bundles on a scheme and their K-groups

- `VectorBundleExact.lean` (step 1 of milestone 3, without the sheaf): the finite locally free sheaves as an exact
  category, pullback exact along every morphism, `VectorBundleK n X` and the presheaf of `K_{n+1}`. Removes no
  placeholder yet.
- `VectorBundleSheaf.lean` (the rest of step 1): the vector bundles on a scheme are essentially small, and
  `vectorBundleKSheaf S n` is the Nisnevich sheaf of `K_{n+1}` on the smooth `S`-schemes.

## 2026-12-14 — Lean: (B5) proved; the K-theory sheaves on all morphisms are definitions (milestone 2)

- `MorelTransversalModel.lean`: the axiom (B5) holds for Milnor–Witt and Milnor K-theory over every field
  (`milnorWittResidueTheory_B5`, `milnorResidueTheory_B5`). The route is ours and avoids Gabber's presentation
  lemma: a power series model `κ⟦t⟧⟦X⟧` of a regular local ring of dimension two and Weierstrass preparation
  (`MorelCompletionB5.lean`), with substitution of entries and purity for symbols (`MorelSymbols.lean`,
  `MorelSymbolTheories.lean`).
- `SmKTheory.lean`: `KMWSm`, `KMSm`, `GWSm`, `WittSheafSm` over a perfect field are real definitions; 17
  statements lose these placeholders. The two statements over ℤ_(r) keep placeholders, now named `GWSmOverRing` and
  `WittSheafSmOverRing`.
- `lakefile.toml`: `allowNonModules`. Without it Lake repeated one import warning millions of times and aborted with a
  stack overflow once the import graph grew.

## 2026-12-14 — Lean: Morel's Theorem 1.46, (A4) from the axiom (B5); milestone 1 is through

- `MorelTheorem146.lean`: for a theory with residues satisfying (HA), (B5) over `k₀` implies (A4) over `k₀`
  (`ResidueTheory.a4_of_B5`), for every field `k₀`. **Asks less than Morel:** Lemma 1.43, (B4) and infinite residue
  fields are not used; the arrangement of the argument is ours.
- `MorelSheafSmKTheory.lean`: `KMWSm' k n`, `KMSm' k n` on all smooth schemes over a perfect field, as functions of
  the unproved axiom (B5) alone, and `KMWSmOfA4`, `KMSmOfA4` from (A4) alone; on the flat morphisms they are `KMW k n` and `KM k n`. The placeholders `KMWSm`,
  `KMSm` stay.

## 2026-12-14 — Lean: Morel's Lemmas 1.38 to 1.40, and 1.43 for the local ring of the affine line

- `MorelAffineLine.lean`, `MorelAffineLocal.lean`, for every theory with residues satisfying (HA) and (B4): the
  diagram (1.3), Lemma 1.39, Corollary 1.40 (`affineLine_H2Equiv`) and the surjectivity of Lemma 1.43 for
  `O[T]_q`, `O` a discrete valuation ring. **Narrower than the manuscript:** the divisor `y₀` must be unramified
  over `O` (its proof needs this). `MorelSpecializationAxiom.lean`: axiom (A3) (Lemma 1.38) for Milnor–Witt and
  Milnor K-theory; for a general theory (A3)(i) only at ramification index one.

## 2026-12-14 — Lean: étale coordinates at a regular point with separable residue field

- `MorelEtaleCoordinates.lean` (the commutative algebra behind Morel's Lemma 1.47; the argument is ours): a local ring
  essentially of finite type over `k₀` with separably generated residue field `κ` has an essentially étale local
  extension `A'` with the same residue field that contains `κ`, and for `A` regular a regular system of parameters
  makes `A'` essentially étale over `κ[T₁, …, T_d]_(T)`. Lemma 1.47 itself and (A4) are not proved.

## 2026-12-14 — Lean: Morel's unramified sheaf on all morphisms (Lemma 1.12)

- `UnramifiedDatum.sheafSm` is the abelian Nisnevich sheaf on all smooth schemes over a perfect field of a datum with
  (A4), and `restrictFlatSheafSmIso` identifies its restriction to the flat morphisms with `UnramifiedTheory.sheaf`
  (`MorelRestriction.lean`, `MorelPullback.lean`, `MorelSheafSm.lean`). No datum for Milnor or Milnor–Witt K-theory
  exists yet (it needs (A4)), so `KMSm` and `KMWSm` stay placeholders. The uniqueness in Lemma 1.12 is not formalized.

## 2026-12-14 — Lean: Morel's axiom (B4) for Milnor–Witt and Milnor K-theory (Theorem 2.27)

- `MorelB4.lean` states (B4) as `ResidueTheory.B4`; `MilnorWittB4.lean` proves `milnorWittResidueTheory.B4` and
  `milnorResidueTheory.B4`, over every field and discrete valuation. `MorelB4Generation.lean` is Lemma 2.28,
  `MorelB4Reduction.lean` the reduction to infinite residue fields.

## 2026-12-14 — Lean: Morel's Lemma 1.13, the restriction does not depend on the flag

- `MorelDivisor.lean`: the restriction of unramified classes to a smooth divisor of a regular local ring, and the
  two consequences of (A4): it is unramified on the divisor, and two flags of length two with the same end agree.
- `MorelFlag.lean`: for a regular local ring of any dimension, essentially of finite type over a perfect field,
  the restriction along the flag of a regular system of parameters down to a residue field does not depend on the
  parameters (`UnramifiedDatum.flag_eq_flag`). The base field is perfect; for an imperfect one the localizations
  used have inseparable residue fields, where (A4) is not asked.

## 2026-12-14 — Lean: Morel's datum with specializations (Definition 1.9)

- `MorelSpecializationDatum.lean`: `SpecializationTheory` ((D1) to (D3), (A3)), the axiom (A4) as
  `SpecializationTheory.A4At` and `A4 k`, and `UnramifiedDatum k`, which carries `A4 k`. (D3) for a theory with
  residues; its (A3) is stated (`SpecializationCommutes`, `SpecializationOfConstants`), not proved. (A4) is asked
  only of rings essentially smooth over `k` with residue field separable over `k`.
- `MorelSpecializationSections.lean`: unramified sections have values at the points of codimension one, for any
  such theory.

## 2026-12-14 — Lean: Morel's complex of a local ring of dimension two

- `MorelLocalComplex.lean`: the points of codimension one of a domain with their valuations, $M(A)$, $H^1_y$,
  $H^2_z$, the exact sequence (1.5) and the map (1.7). The surjectivity of Lemma 1.43 and the axiom (B5) are
  stated as `ResidueTheory.Lemma143` and `ResidueTheory.B5`, not proved. Two readings of ours: (B5) takes for
  $\pi$ a generator of the prime of $y_0$ in $A$ (not any uniformizer of $\mathcal{O}_{X,y_0}$), and both are
  asked only of rings whose residue field is separable over $k$.

## 2026-12-14 — Lean: (HA) for Milnor–Witt K-theory (Morel's Theorem 2.24)

- $0\to K^{MW}_n(F)\to K^{MW}_n(F(T))\to\bigoplus_PK^{MW}_{n-1}(F[T]/P)\to0$ is exact and
  $\partial_{(T)}([T]\alpha)=\alpha$, for every field and every integer $n$: `milnorWittResidueTheory.HA`
  (`MilnorWittFiltration.lean`, `MilnorWittExactSequence.lean`). Axiom (B4) (Theorem 2.27) is still open.

## 2026-12-14 — Lean: Milnor's exact sequence for $F(T)$; (HA) for Milnor K-theory

- $0\to K^M_n(F)\to K^M_n(F(T))\to\bigoplus_PK^M_{n-1}(F[T]/P)\to0$ is exact, for TauCeti's `MilnorK`
  (`MilnorExactSequence.lean`), and Milnor K-theory satisfies Morel's axiom (HA)
  (`MilnorExactSequenceHA.lean`).

## 2026-12-14 — Lean: Morel's graded data with residues (axioms (B0) to (B3), Lemmas 1.36 and 1.37)

- `ResidueTheory` (`MorelDatum.lean`): a functor from fields to graded groups with $\langle u\rangle$, $[u]$ and
  residues. Proved: each degree with the classes of residue zero is an `UnramifiedTheory` (Lemma 1.36), and on
  unramified classes $\partial([\pi]\alpha)$ does not depend on $\pi$ (Lemma 1.37). Milnor–Witt and Milnor K-theory
  are instances.
- (B2) carries the factor $-\langle-1\rangle$ of Morel's Proposition 2.17 (2), which the printed axiom lacks.

## 2026-12-14 — Correction: the naive monoid in $[\mathbb{P}^1,\mathbb{P}^1]$ over an algebraically closed field

- `pi_2_1_of_s_2_1_alg_closed` said, after Cazanave's Example 3.12(1), that the monoid of pointed naive classes is
  $\mathbb{N}\times k^\times$. In degree 0 it has one element, not $k^\times$. The value $\mathbb{Z}\oplus\mathbb{G}_m$ is
  unchanged. Erratum `cazanave_2012_corollary_3_11_degree_zero`.

## 2026-12-14 — Lean: $\widetilde{\mathrm{GW}}(k)$ is a definition

- `GWtilde k` (`GWtilde.lean`) is no longer a placeholder: the fibre product
  $\mathrm{GW}(k)\times_{k^\times/k^{\times2}}k^\times$ over the discriminant, for a field of any characteristic,
  with $\mathrm{GW}(k)=K^{MW}_0(k)$. Proved: the discriminant $\langle a\rangle\mapsto a$; the exact sequence
  $0\to k^\times/\{\pm1\}\to\widetilde{\mathrm{GW}}(k)\to\mathrm{GW}(k)\to0$; and
  $\widetilde{\mathrm{GW}}(k)\cong\mathbb{Z}\times k^\times$ if every unit is a square. The statement of
  `pi_2_1_of_s_2_1_sections` no longer rests on a placeholder; it is not proved.

## 2026-12-14 — Lean: "finite cohomological dimension and level at most 4" is a definition

- `FiniteCdLevelFour k` (`Core.lean`) is no longer a placeholder: $-1$ is a sum of four squares in $k$, and the
  cohomological dimension of the absolute Galois group of $k$ (TauCeti, over all primes) is finite. Ormsby–Röndigs
  write $\operatorname{cd}k$ without defining it; this reading is ours. Proved (`FieldHypotheses.lean`): it holds
  for separably closed fields and $\mathbb{C}$ (with $\operatorname{cd}=0$), and fails for $\mathbb{R}$ and
  $\mathbb{Q}$.

## 2026-12-14 — Lean: "contains a quadratically closed subfield" is a definition

- `ContainsQuadClosedSubfield k` (`Core.lean`) is no longer a placeholder: a subfield of $k$ in which every element
  is a square. Proved (`FieldHypotheses.lean`): it passes to field extensions, holds for algebraically closed fields
  and $\mathbb{C}$, and fails for $\mathbb{R}$ and $\mathbb{Q}$. The statement of `aww_z24_line` no longer rests on a
  placeholder; it is not proved.

## 2026-12-14 — Lean: Quillen's K-groups of an exact category and of a ring

- `QuillenK E n` (`QuillenK.lean`): $K_n(E)=\pi_{n+1}(BQ(E),[0])$ on TauCeti's Q-construction, with the map of
  an exact functor, functoriality, and the invariance under natural isomorphisms. The first step toward
  `GWSheaf`; decided with Konrad that the Q-construction and hermitian K-theory are defined, not assumed as
  axioms.
- `KRing R n` (`KRing.lean`): the K-groups of a ring, and `KRing.functor n`, $K_{n+1}$ as a functor on the
  commutative rings by extension of scalars.

## 2026-12-14 — Lean: the map from Milnor–Witt to Milnor K-theory, as rings and as sheaves

- `kmwToKM k n : KMW k n ⟶ KM k n` (`MilnorWittComparison.lean`): the map of unramified sheaves on the smooth
  $k$-schemes with flat morphisms, for every integer $n$; over $\operatorname{Spec}k$ it is
  $K^{MW}_n(k)\to K^M_n(k)$, surjective with kernel $\eta K^{MW}_{n+1}(k)$.
- Morel's Remark 2.2 for every commutative ring (`MilnorWittToMilnor.lean`): `toMilnor`, $[a]\mapsto\{a\}$ and
  $\eta\mapsto0$, is surjective and its kernel is generated by $\eta$; it carries Morel's residue at a discrete
  valuation to the residue of Milnor K-theory.
- The grading (`MilnorWittGrading.lean`): $K^{MW}_*(R)$ is the direct sum of the groups $K^{MW}_n(R)$, and the
  residue lowers the degree by one.
- Not proved: that the map of sheaves is an epimorphism with kernel $\eta\,\mathbf{K}^{MW}_{n+1}$.

## 2026-12-11 — Fasel's second e-mail: Theorem 7.2.2(3) holds at $d=3$, and the first stem of $(\mathbb{P}^1)^{\wedge2}$

- The erratum on Asok–Bachmann–Hopkins' Theorem 7.2.2(3) is narrowed from $d=2,3$ to $d=2$: by personal
  communication (Jean Fasel, 11 December) the form holds at $d=3$, as Asok–Fasel–Williams prove on
  $(\mathbb{P}^1)^{\wedge3}$; the cells at $r>0$ follow by contraction (not entered yet).
- New family `fasel_first_stem_p1_wedge_2`, announced: $\pi_{3+r,r}((\mathbb{P}^1)^{\wedge2})\cong\KMW_{4-r}\oplus\pi_{2+r,r}(\mathbb{A}^2\smallsetminus0)$,
  stated without proof in the same e-mail; the first value of the atlas that rests on a personal communication
  alone (Konrad, 2026-12-11). It is one suspension below the sphere of (3) at $d=2$, whose cells stay open.
- Vocabulary: the cell symbol $\pi_{a,b}(S^{p,q})$ of the motivic unstable atlas.

## 2026-12-11 — Lean: the sheaf of Milnor symbols, and why it is not $\mathbf{K}^M$ over $\mathbb{F}_2$

- `MilnorSymbols.lean` (non-generated, no `sorry`, standard axioms): `KMSymbols k n`, the Nisnevich sheaf of
  $U\mapsto K^M_n(\Gamma(U,\mathcal{O}_U))$ on smooth $k$-schemes, with TauCeti's Milnor K-theory of rings. In
  degree 0 it is the constant sheaf $\mathbb{Z}$, in degree 1 it is $\mathbb{G}_m$ (proved). It does not replace
  the placeholder `KM`.
- Proved on rings: a local ring with residue field $\mathbb{F}_2$ has no Steinberg pairs, so its Milnor K-theory
  is the tensor algebra of its units; near an $\mathbb{F}_2$-point the symbol $\{a,a\}$ of a unit with non-zero
  derivative is not zero in $K^M_2$, while it vanishes in $K^M_2$ of the function field (instance:
  $\{1+t,1+t\}$ on the affine line over $\mathbb{F}_2$). So the sheaf of symbols, the Milnor K-sheaf of the
  literature over infinite fields, is not the unramified sheaf over $\mathbb{F}_2$.
- Decided with it (Konrad): `KM` will be Morel's unramified sheaf, joined to the sheaf of symbols by a comparison
  theorem; the order is in `research/lean-k-theory-sheaves.md` §4.
- The first layer of that sheaf, `MilnorUnramified.lean` (non-generated, no `sorry`, standard axioms): the
  unramified Milnor K-groups of an integral scheme, the classes of $K^M_n$ of the function field with residue zero
  at every point whose local ring is a discrete valuation ring, and the map into them from the symbols of global
  units; their restriction along dominant morphisms that send such points to points whose local ring is a field
  or a discrete valuation ring (open immersions and smooth morphisms of smooth schemes over a field, proved),
  functorial and natural for the symbols. No restriction along closed immersions yet, so `KM` is still a
  placeholder.
- The second layer in general, `MilnorSections.lean`: the unramified sections of a scheme with several components
  (families of classes over the generic points of the components), their restriction along flat morphisms to a
  scheme with regular local rings, hence the presheaf of Morel's Proposition 1.8 on the smooth $k$-schemes with
  flat morphisms, with the natural map from the symbols; on an integral scheme the groups of the first layer.
- Its sheaf condition for Nisnevich coverings, `MilnorNisnevich.lean`: for a Nisnevich covering of schemes with
  regular local rings a section is determined by its restrictions, and sections on the members that agree on
  the fibre products glue (the second half of Morel's Proposition 1.8, as a statement about coverings). With
  it: along an étale morphism, at a point with the residue field of its image, a class whose pullback is
  unramified is unramified.
- The sheaf, `MilnorSheaf.lean`: the Nisnevich topology on the smooth $k$-schemes with flat morphisms and
  `unramifiedMilnorSheaf k n`, the unramified Milnor K-theory as a sheaf for it (Morel's Proposition 1.8 for
  Milnor K-theory). Not `KM` yet: the category has no closed immersions.
- Towards the closed immersions, `MilnorSpecialization.lean`: the specialization of unramified classes in
  codimension one (Morel's (D3), (A3)), the value of a section at a point of codimension at most one, and the
  restriction of a section to the generic points of a scheme mapping into such points. Not proved: that it is
  unramified for a closed immersion (Morel's (A4)).
- **`KM` is a definition** (Konrad's decision; `MilnorKM.lean`): Morel's unramified sheaf on the smooth
  $k$-schemes with flat morphisms, zero in negative degrees, with sections $K^M_n(k)$ over the field (proved).
  The 6 atlas statements that need these sections (stable values of Röndigs and Ormsby, three table entries)
  mention no placeholder any more. The 7 statements about extensions of sheaves on all morphisms use the new
  placeholder `KMSm`, the extension of `KM` to all morphisms (Morel's Theorem 1.11); the track to it rests.
- The comparison from the sheaf of symbols to `KM` (`MilnorComparison.lean`): sheaves on all morphisms restrict
  to the flat ones, and the restricted sheaf of symbols maps to `KM` by the only map that sends a symbol of
  global units to its unramified class. It is an isomorphism exactly when the symbols map locally bijectively
  to the unramified classes: the Gersten theorem (Kerz 2009 over infinite fields), stated, not proved.
- Milnor–Witt K-theory of fields in Lean (`MilnorWitt.lean`, `MilnorWittResidue.lean`; neither mathlib nor TauCeti
  has it): the ring by Morel's presentation with his Lemmas 2.5 and 2.7 (the symbols commute up to $\varepsilon$),
  the groups $K^{MW}_n$ for every integer $n$, the residue at a discrete valuation by Serre's method (his
  Theorem 2.15 and Lemma 2.16), his Lemma 2.19 for extensions of valuations without any finiteness, and the
  unramified classes. First layer of the definition of `KMW`.
- `KMW` is a definition in Lean (`MilnorWittSheaf.lean`; the pattern of `KM`): Morel's unramified sheaf of
  Milnor–Witt K-theory on the smooth $k$-schemes with flat morphisms, for every integer degree, with sections
  $K^{MW}_n(k)$ over the field (proved). The sheaf construction is written once for any theory of unramified
  classes on fields (`UnramifiedSheaf.lean`, Morel's Proposition 1.8). The atlas statements that need the
  sections over a field mention no placeholder any more; those about sheaves on all morphisms use the new
  placeholder `KMWSm`.
- `GW` and `WittSheaf` are definitions in Lean (`WittSheaves.lean`): unramified Milnor–Witt K-theory in degrees
  0 and −1 on the smooth $k$-schemes with flat morphisms. Morel's Lemma 2.10 is proved for fields with 2
  invertible (`MilnorWittForms.lean`): $GW(F)\cong K^{MW}_0(F)$ and $W(F)\cong K^{MW}_n(F)$ for $n<0$, with
  TauCeti's rings of quadratic forms; so the sections of `GW` and `WittSheaf` over such a field are these rings.
  New placeholders `GWSm`, `WittSheafSm` for the sheaves on all morphisms and over $\mathbb{Z}_{(r)}$.
- Kerz's improved Milnor K-theory in Lean (`MilnorImproved.lean`): the rings $A(t_1,\dots,t_m)$, the groups
  $\hat K^M_n(A)$, the sheaf `KMImproved k n` with the map from the sheaf of symbols, and the comparison with
  `KM` as a cited statement (`ImprovedIsUnramified`, Kerz 2010, Proposition 10 (8); not proved).
- Found on the way and entered under Dissent (Konrad's word): the misprint `morel_2012_lemma_2_9_second_third`.
  The two sentences after Morel's Lemma 2.9 (the presentation of $GW(F)$) have "second" and "third" exchanged:
  in characteristic $\neq2$ relations (i) and (iii) imply (ii), not (i) and (ii) the third (over $\mathbb{F}_3$
  they do not), and in characteristic 2 it is (ii) that becomes $2(\langle u\rangle-1)=0$. The lemma is not
  affected.
- A third Milnor K-sheaf, on all smooth schemes (its own object, not `KM`): `MilnorPointwise.lean`, `KMPointwise k n`, the
  Nisnevich sheaf of $U\mapsto K^M_n(\Gamma(U))$ modulo the classes that vanish in the residue field of every
  point, functorial for all morphisms by the naturality of evaluation; an epimorphism from the sheaf of symbols
  and a map to the unramified classes. Not proved: that its stalks are the unramified classes. Decided
  (Konrad): `KM` is not defined by it and stays Morel's sheaf.

## 2026-12-11 — Lean: the motivic homotopy sheaves of sets $\pi_{a,b}$, $a\ge b$, are a definition

- `MotivicHomotopySet.lean` (non-generated, no `sorry`, standard axioms): `UnstablePiSet`, the last placeholder under
  the motivic homotopy sheaves, is `motivicPiSet`: the Nisnevich sheaf of the homotopy classes of the values of the
  derived $\mathbb{G}_m$-loops of the fibrant replacement, for $a=b$ the sheaf of connected components. Six
  statements of the atlas (among them Morel's vanishing rule and $\pi_{0,0}(\mathbb{G}_m)\cong\mathbb{G}_m$) no
  longer mention a placeholder; none is proved.
- Proved: for $a\ge b+1$ the set level is the underlying sheaf of sets of the group level
  (`unstablePiGrp_toSet_iso`), although the two are built differently (derived loops of the space, kernels of the
  restrictions of the homotopy groups).
- `MotivicPoint.lean`: a first value computed from the definitions. The homotopy groups of the fibrant replacement
  of the point are trivial, so the presheaves behind $\pi_{a,b}(\mathrm{pt})$, $a\ge b+1$, are trivial and the
  abelian sheaf is zero. Not proved: $a=b$ for the point.
- Still without a statement: the map rule `abh_p1_freudenthal_iso` (it needs the stabilization on the set level).

## 2026-12-11 — Lean: the fixed-point map of the $C_2$ stable stems is a real map

- `EquivariantFixedPoints.lean` (non-generated, no `sorry`, standard axioms): `c2StableFixedPoints s w`, the
  fixed-point map $\phi\colon\pi^{C_2}_{s,w}\to\pi^s_{s-w}$, replaces the placeholder `AtlasMap` in the map rules
  `fixed_points_negative` and `fixed_points_split` (stated on it, not proved). On a term of the stabilizing sequence
  it is the unstable fixed-point map followed by the classical stabilization.
- Proved on the way: the sign suspension does not change the fixed points; the fixed points of the trivial
  suspension are TauCeti's suspension of the fixed points (the two representatives are nowhere antipodal, hence
  homotopic along great arcs); the classical stabilization `stabClassical` commutes with the suspension.
- `AtlasMap` now stands only for the Betti realizations and the $\ell$-adic completion (15 statements, before 17).

## 2026-12-11 — The 2026 resolution claim: the mirror's checks recorded, the characteristic restrictions sorted by reason

- Prompted by Konrad's question whether the con-leche check of the GitHub mirror of the resolution release changes
  anything, in particular about inverting $p$. The effort `resolution_lean_2026` gains the mirror (commit 35194a3e,
  with its comparator statements and Lean names) and the checks its pull requests report: `lake comparator` accepted
  the Formal Conjectures statement over perfect fields of characteristic $p$ and a regular resolution over
  $\mathbb{Z}$, with the three standard axioms only. No public record of a con-leche run was found. Still `announced`.
- The note `beyond_char_p_inverted_and_resolution_2026` now says what is kernel-checked and what is not, and that no
  source behind a characteristic restriction of the atlas says it is there only for lack of resolution. Most trace
  the inverted $p$ to motivic cohomology at the characteristic. Two references were added: `Hoyois2015` and
  `HoyoisKellyOstvaer2013`. The log of what was read is in `docs/VERIFICATION.md`. No value, status or level
  changed: whether resolution in characteristic $p$ now counts as proved is Konrad's decision.

## 2026-12-11 — v0.4.0: the stems of algebraically closed fields, and motivic homotopy defined in Lean

- Release `v0.4.0` (Konrad), still a preview: no DOI, addresses may change. `CITATION.cff`, `package.json`,
  `pyproject.toml` and `lean/lakefile.toml` say 0.4.0; `/news/` announces the two main changes since v0.3.0, both
  below: the completion at η and the base rules that carry the 2-complete values from ℂ to algebraically closed fields
  (1081 cells over algebraically closed fields of characteristic 0 gain a value), and the motivic homotopy sheaves
  `π_{a,b}`, the motivic sphere spectrum with its stems `π_{s,w}`, and the $C_2$-equivariant stable stems as
  definitions in Lean instead of placeholders, with $\pi_n(S^n)\cong\mathbb{Z}$ proved for every $n\geq1$.

## 2026-12-11 — Lean: the motivic stabilization `stab_motivic` is a real map

- `MotivicStabilization.lean` (non-generated, no `sorry`, standard axioms): the simplicial suspension
  `π_{a,b}(E) ⟶ π_{a+1,b}(S¹ ∧ E)` and the `𝔾ₘ`-suspension `π_{a,b}(E) ⟶ π_{a+1,b+1}(E ∧ 𝔾ₘ)` on the presheaves of
  groups, each the map of an extension to the fibrant replacement followed by a proved isomorphism; the
  `ℙ¹`-suspension map behind `StablePi` is the first followed by the second
  (`MotSpaceFtOn.motivicSuspension_sphereStructureMap`).
- `motivicStab k p q a b s w : π_{a,b}(S^{p,q})(k) →+ π_{a-p,b-q}(𝟙)(k)` (`Core.lean`, for `a ≥ b + 2`): suspend to
  a sphere `S^{2M,M}`, include into the colimit. The generator states `stab_motivic` rules with it, so
  `abh_p1_freudenthal_edge` (Asok–Bachmann–Hopkins) mentions no placeholder; it is not proved.
- `AtlasMap` remains for the realizations, the fixed points of the stable `C₂` stems and the `ℓ`-adic completion
  (SPEC §5.1, the eleventh part; TODO). Not formalized: that the stabilization does not depend on `M`.

## 2026-12-11 — Lean: motivic spectra and `SH(S)`; `StablePi` is `π_{s,w}` of the sphere spectrum

- `lean/AtlasOfSpheres/MotivicSpectrum.lean`, `MotivicNaturality.lean` (new, non-generated, no `sorry`, standard axioms
  only): the category `MotSpectrumOn S` of `S¹ ∧ 𝔾_m`-spectra of pointed motivic spaces, the homotopy sheaf
  `π_{s,w}(E) = colim_n π_{s+2n,w+n}(E_n)` as a functor on it (`MotSpectrumOn.stablePiFunctor`), the sphere spectrum
  (`MotSpectrumOn.sphere`), and `StablePi` as its homotopy sheaf, by definition
  (`motivicStablePi_eq_stablePi_sphere`). Behind the functor: the presheaves behind `π_{a,b}` are functorial in the
  pointed space, and the suspension map is natural (`MotSpaceFtOn.motivicSuspension_natural`).
- `SH(S)` is defined (Konrad, 2026-12-11): the localization of the spectra at the `π_{*,*}`-isomorphisms
  (`MotSpectrumOn.SH`, `toSH`). The homotopy sheaves descend to it (`SH.stablePi`), `StablePi` is the homotopy sheaf
  of its sphere (`SH.stablePi_sphere`), and a map of spectra is an isomorphism in `SH(S)` exactly when it is a
  `π_{*,*}`-isomorphism. That this is the `SH(S)` of the literature rests on Jardine's characterization of the stable
  equivalences, not checked against a locator and not formalized; no structure on `SH(S)` and no
  `π_{s,w}(E) = [Σ^{s,w} 𝟙, E]` yet (SPEC §5.1, the tenth part).

## 2026-12-11 — Completion at η, and base rules that carry values from ℂ to algebraically closed fields

Konrad's decision of the same day ("we need an η-completion level. The base rule is also sensible"); SPEC §13.29.

- **Completion at η.** `localization: {kind: completion, at: ℓ, eta: true}`, the groups of the sphere completed at
  $\ell$ and $\eta$, marked ∧₂,η. Never identified with the $\ell$-completion except where Hu–Kriz–Ormsby make the two
  one (new requirement `hko_eta_2`, property `hko_2` on $\mathbb{C}$, $\mathbb{R}$, number fields, $p$-adic fields),
  and there only inside a base rule; ranked below $\ell$-complete values; no Lean statement. New codes E038 (outside a
  motivic atlas) and W039 (on a base where it is the $\ell$-completion).
- **Base rules** (`kind: base_change`): carry the completed values of one base of an atlas to others, with a hypothesis
  on the target base, origin `transport`, the weaker status and verification, at sections level. New code E095; W065
  also compares a carried value with the target base's own. Each rule's page lists the cells it filled.
- **Data.** `bbx_alg_closed_char0_from_c` (2-complete values of $\mathbb{C}$ to algebraically closed fields of
  characteristic 0; Bachmann–Burklund–Xu, Theorem 8.3, with Hu–Kriz–Ormsby; the proof of Wilson–Østvær's Lemma 6.4),
  `bbx_alg_closed_eta_from_c` (the same values as $(2,\eta)$-complete ones, characteristic $\neq2$) and
  `wo_alg_closed_char_p_from_c` (2-complete, characteristic $p>2$, $s\geq w\geq0$; Wilson–Østvær, Theorem 6.6): 1418,
  1418 and 1096 values on the base of algebraically closed fields; the main value of 1081 of its cells (sections) is new.
  The vanishing rule `bbx_alg_closed_negative_stems` (entered earlier the same day, 21 cells) is withdrawn: the first base
  rule carries Gheorghe–Isaksen's zeros there instead, at sections level (the old rule showed at sheaf level: vanishing
  rules ignore their `level` in the bundle, a defect under separate review).

## 2026-12-11 — Lean: the maps behind `StablePi` are the suspension maps, up to a proved isomorphism

- `lean/AtlasOfSpheres/PointedLoops.lean` (new), `MotivicLoopsPi.lean`, `MotivicSuspensionMap.lean`, `KanFibration.lean`
  (non-generated, no `sorry`, standard axioms only): `π_{a,b}(Ω^{2,1} Z) ≅ π_{a+2,b+1}(Z)` on the presheaves of groups
  for a fibrant pointed space `Z` (`MotSpaceFtOn.loopsP1PiIso`), and the suspension map is the map that
  `R E ⟶ Ω^{2,1} R E'` induces, followed by that isomorphism (`motivicSuspension_eq_comp_loopsP1PiIso`). Two
  statements behind it: based maps from the circle `Δ[1]/∂Δ[1]` are the fibre of the path fibration, so
  `π_{n+1}(Map_*(S¹, K)) ≃ π_{n+2}(K)` (`PtSSet.loopPi_circle_bijective`); and `π_{m+1}` of the homotopy fibre of
  `Z(𝔾_m × V) ⟶ Z(V)` is the kernel of the restriction (`gmFiberPiMap_app_bijective`: the long exact sequence splits
  by the projection `𝔾_m × V ⟶ V`). Still not formalized: any homotopy category, so the reading as
  `[S^{a,b}, E] ⟶ [S^{a,b} ∧ S¹ ∧ 𝔾_m, E']` rests on what the unstable sheaves rest on (SPEC §5.1, the ninth part).

## 2026-12-11 — Lean: the suspension map does not depend on the chosen extension

- `lean/AtlasOfSpheres/MotivicLiftUnique.lean`, `PathHomotopy.lean` (non-generated, no `sorry`, standard axioms only):
  two extensions `R E ⟶ Ω^{2,1} R E'` of the same map `E ⟶ Ω^{2,1} R E'` induce the same map on the presheaves of
  homotopy groups (`MotSpaceFtOn.piGrpMap_eq_of_toFibrantReplacement_comp_eq`), so the suspension map behind
  `StablePi` is computed by any extension (`motivicSuspension_eq_of_lift`). The two extensions are joined by a lift
  into the path object `Y^{Δ[1]}`, constant at the base point, and maps of Kan complexes joined by such a path agree
  on `π_{n+1}`. Not formalized at that point for `StablePi`: that the maps are the `P¹`-suspension maps of the
  literature, and the comparison with the sphere spectrum (SPEC §5.1, TODO).

## 2026-12-11 — Three sources read together: Bachmann–Burklund–Xu, the Asok–Bachmann–Hopkins survey, Balderrama–Pstrągowski

Only what the papers state at a locator entered (docs/VERIFICATION.md, log of 2026-12-11).

- Bachmann–Burklund–Xu (arXiv 2503.12060v1), Theorem 8.3: over an algebraically closed field of characteristic
  $\neq\ell$ the stems completed at $\ell$ and $\eta$ are those of $\mathbb{C}$; over a field with all $\ell$-power
  roots of unity they are the stems of $\mathbb{C}$ tensored with completed Milnor–Witt K-theory. New rule
  `bbx_alg_closed_negative_stems` (2-complete vanishing in negative stems over algebraically closed fields of
  characteristic 0) and note `bbx_alg_closed_as_over_c`. The 2-complete values over $\mathbb{C}$ are not copied to the
  base of algebraically closed fields: the atlas has no rule that carries values between bases.
- Asok–Bachmann–Hopkins, survey (arXiv 2607.26190v1), Theorem 3: complex realization of morphisms of complex affine
  quadrics is onto $\pi_n(S^m)$, $n\geq m$. Entered as the map rule `abh_quadrics_complex_realization_onto`, status
  announced (stated without proof; it rests on Bachmann–Hopkins's Theorem 1.4.9, stated there without proof), on 126
  quadric cells over $\mathbb{C}$. Two errata, kind unclear: the indices of the group $\mathbb{C}^\times$ in Remark
  1.5.3, and the unstated range of the bijectivity claimed in footnote 1.
- Balderrama–Pstrągowski (arXiv 2601.08802v1): no statement about motivic spheres; its announcement of a comparison of
  $\mathbb{C}$-motivic and even $MU$-synthetic spaces enters the note `beyond_algebraic_vs_topological_quadrics` only.

## 2026-12-10 — Lean: $\pi_n(S^n)\cong\mathbb{Z}$ for every $n$ (`classical_degree`); the Agda comparison corrected

- `classical_degree` is proved: $n=1$ by the winding number (`spherePi_one_one`), $n\geq2$ by TauCeti's degree
  (`spherePi_self`, `TauCeti.homotopyGroupSphereAddEquiv`); standard axioms only. 32 statements are proved.
- The paragraph "Where cubical Agda is ahead" on /lean/ named $\pi_n(S^n)\cong\mathbb{Z}$ as missing from mathlib and
  TauCeti; it was on TauCeti. Two theorems remain (Freudenthal, Brunerie's $\pi_4(S^3)$), and on the classical table
  cubical Agda reaches 178 values, Lean 144 (was 117). Found by comparing with the Homotopy Groups in Lean benchmark.

## 2026-12-10 — Lean: the stable motivic homotopy sheaf `StablePi` is a definition

- `StablePi k s w`, the sheaf `π_{s,w}(𝟙)` of the motivic sphere spectrum, was an axiom of `Core.lean`; it is now
  `motivicStablePi (Spec k) s w` (`lean/AtlasOfSpheres/MotivicStable.lean`, non-generated, no `sorry`, standard axioms
  only): the colimit, in the Nisnevich sheaves of abelian groups, of `π_{s+2n,w+n}(S^{2n,n})` along the suspension
  maps of the structure maps `(S¹ ∧ S^{2n,n}) ∧ 𝔾_m ⟶ S^{2n+2,n+1}`. 26 statements no longer need a placeholder (62
  of 2155 still do); none of them is proved.
- The simplicial spheres of `MotSphere` are now the smash powers of the circle `Δ[1]/∂Δ[1]` in the universe of the
  base (`PtSSet.sphere`, `PointedCircle.lean`; Konrad, 2026-12-10), no longer the universe lift of TauCeti's spheres:
  isomorphic objects, and the structure maps are associativity isomorphisms.
- Not formalized (SPEC §5.1, TODO): that the suspension maps do not depend on a chosen extension to the fibrant
  replacement and are the `P¹`-suspension maps of the literature, and that the colimit is the homotopy sheaf of the
  sphere spectrum in `SH(k)`; no spectra are defined.

## 2026-12-10 — Lean: the suspension map `π_{a,b}(E) ⟶ π_{a+2,b+1}(E')`

- `lean/AtlasOfSpheres/MotivicSuspensionMap.lean` (non-generated, no `sorry`, standard axioms only): for a map
  `(S¹ ∧ E) ∧ 𝔾_m ⟶ E'` of pointed spaces, the map of presheaves of groups
  `motivicPiPresheaf E n w ⟶ motivicPiPresheaf E' (n+1) (w+1)` (`MotSpaceFtOn.motivicSuspension`), the map the
  colimit defining the stable `π_{s,w}` runs along (SPEC §5.1). Open: independence of the chosen extension to the
  fibrant replacement, the structure maps of the spheres, the colimit.

## 2026-12-10 — Lean: `π_{n+1}(Ω^{2,1} Z) ⟶ ker(π_{n+2} Z(𝔾_m × −) ⟶ π_{n+2} Z)`

- `lean/AtlasOfSpheres/KanFibration.lean`, `PointedPaths.lean`, `MotivicLoopsPi.lean` (non-generated, no `sorry`,
  standard axioms only): the connecting map of TauCeti's long exact sequence of a Kan fibration is natural, and an
  isomorphism when the total space has trivial homotopy groups; the path fibration of a pointed Kan complex gives
  `π_{n+1}(Map_*(S¹, K)) ⟶ π_{n+2}(K)`, natural in `K`; for a fibrant pointed space `Z` the map of presheaves of
  groups in the title (`MotSpaceFtOn.loopsP1PiMap`), the second half of the suspension map of the stable `π_{s,w}`
  (SPEC §5.1). That the maps are isomorphisms is open.
- The simplicial circle of the loop objects is now `Δ[1]/∂Δ[1]` as a pushout in every universe (`PtSSet.circle`),
  no longer the universe lift of TauCeti's circle. `MotSphere` is unchanged.

## 2026-12-10 — Lean: the map `R E ⟶ Ω^{2,1} R E'` of a map `S¹ ∧ E ∧ 𝔾_m ⟶ E'`

- `lean/AtlasOfSpheres/MotivicSuspension.lean` (non-generated, no `sorry`, standard axioms only): the fibrant
  replacement of a pointed space, as a pointed space; the adjoint `A ⟶ Z(𝔾_m × −)` of a map `A ∧ 𝔾_m ⟶ Z`, by the
  tautological section of `𝔾_m` over `𝔾_m × V`; the adjoint `E ⟶ Ω^{2,1} Z` of a map `(S¹ ∧ E) ∧ 𝔾_m ⟶ Z`; and its
  extension `R E ⟶ Ω^{2,1} R E'` (`MotSpaceFtOn.suspensionLift`), the map behind the suspension maps of the stable
  `π_{s,w}` (SPEC §5.1). The extension is a choice; that two choices are homotopic is open.
- `MotSpaceFtOn.gmHomotopyFiber` now maps to `Z(𝔾_m × −)` itself (before: to the based maps from `∂Δ[1]` to it).
  `PointedZero.lean`: zero maps of pointed simplicial sets, vertices as maps from `S⁰`.

## 2026-12-10 — Lean: the loop object `Ω^{2,1}` of a motivically fibrant space is fibrant

- `lean/AtlasOfSpheres/MotivicLoops.lean` (non-generated, no `sorry`, standard axioms only): pointed mapping spaces
  `Map_*(K, Z)` from a pointed simplicial set, objectwise TauCeti's; the homotopy fibre of `Z(𝔾_m × −) ⟶ Z`; and
  `Ω^{2,1} Z`, its simplicial loops. Each is motivically fibrant when `Z` is. The target of the lift
  `R E ⟶ Ω^{2,1} R E'` behind the suspension maps of the stable `π_{s,w}` (SPEC §5.1).

## 2026-12-10 — Lean: the set `J` is closed under `𝔾_m × −`

- `motivicJ` (the maps of the small object argument, so the fibrant replacement and with it `UnstablePi`,
  `UnstablePiGrp`) now has, besides the generating maps over the representatives (`motivicJBase`), their left Kan
  extensions along the powers of `𝔾_m × −`. These are generating maps over `𝔾_m^k × U`, so the fibrant objects are the
  same (not formalized). With it `Y(𝔾_m × −)` is motivically fibrant when `Y` is (`SPsh.IsMotivicFibrant.gmShift`), by
  the adjunction alone; the cotensor theorem (`SPsh.rlp_cotensor_π`) holds for the larger `J`. The functor `𝔾_m × −`
  on the site moved to `lean/AtlasOfSpheres/GmProduct.lean`.

## 2026-12-10 — Lean: path and loop objects of motivically fibrant spaces

- `lean/AtlasOfSpheres/MotivicCotensor.lean` (non-generated, no `sorry`, standard axioms only): the cotensor of a map
  with the right lifting property against `J` by a monomorphism of simplicial sets has it again
  (`SPsh.rlp_cotensor_π`), so `Y^{Δ[1]} ⟶ Y^{∂Δ[1]}` is a path object of a motivically fibrant `Y`. The first part of the
  suspension maps for a real stable `π_{s,w}` (the plan is in SPEC §5.1). Simplicial presheaves on the site are
  monoidal closed, by transport from its small model.

## 2026-12-10 — Lean: `π_{a,b}` is a definition for `a ≥ b + 1`

- `lean/AtlasOfSpheres/MotivicHomotopy.lean` (non-generated, no `sorry`, standard axioms only) defines the motivic
  homotopy sheaves of a pointed space: the simplicial homotopy groups of the values of its fibrant replacement,
  `𝔾_m`-loops as kernels of the restriction along the unit section, Nisnevich-sheafified. `UnstablePiGrp` and
  `UnstablePi` in `Core.lean` are now these definitions, with unchanged signatures; the generated statements are
  unchanged and no longer need them as placeholders.
- Limits: the abelian level is the sheaf of the abelianizations (Eckmann–Hilton is not formalized); `UnstablePiSet`
  (`a = b`) stays a placeholder; that the definition is the sheaf of the literature rests on the model structure of
  Morel–Voevodsky, Dugger–Hollander–Isaksen and Blander, which is not formalized. The values (`KMW`, `GW`, …) and
  `StablePi` are still placeholders, so no motivic statement is placeholder-free.

## 2026-12-10 — Lean: the motivic fibrant replacement functor

- `MotivicFibrant.lean`: `J` is now a set (indexed by a small category of representatives of the site), the small
  object argument applies to it (simplicial presheaves on an essentially small site are locally presentable), and it
  gives `SPsh.fibrantReplacement` with a natural `X ⟶ R X`, where `R X` has the right lifting property against `J`
  and is objectwise a Kan complex (`SPsh.IsMotivicFibrant.kanComplex`).
  No `sorry`, standard axioms only. Not formalized: that the maps over all of the site have the same injective objects
  as the representatives.

## 2026-12-10 — Notes: the doubts of the language pass, resolved against the sources

- The language pass over the 60 notes left twelve sentences that looked wrong or unclear. Each was read at its
  locator (log in `docs/VERIFICATION.md`); no value, status or verification level changed.
- Erratum `behrens_shah_thm_7_4_period` and note `beyond_c2_a_torsion_period`: all of Iriye's Table 2 was read. The
  period Behrens–Shah print is too small for $s\leq4$ and for $7\leq s\leq12$ (it said $s\leq3$); the atlas's reading
  $2^{\gamma(s+1)}$ fits all rows 0 to 13. New counterexamples at $s=4$ and $s=7$.
- Note `eta_inverted_sphere`: the nonvanishing of stem 3 that Röndigs recalls is that of the 2-completed
  $\eta$-inverted sphere (Guillou–Isaksen's two papers read); as printed, without $[1/\eta]$, and read for every
  $n$, it would contradict the atlas's cells over $\mathbb{C}$.
- Wording made exact: `beyond_real_closed_fields` (the listed groups are before completion),
  `hoyois_sphere_without_a1` (2 inverted in the category, not in $\mathbb{Z}/4$; the remark is now cited),
  `kervaire_invariant_one` (the attribution to Pontryagin is Browder's), `odd_torsion_outside_image_of_j` (what the
  theorem says, what the atlas confirms), `tmf_and_24` (which group has order 12), `bredon_fixed_and_underlying_images`
  ("best possible" is said of both theorems), `sphere_s0_unit_reals` (an empty clause left).
- One notation: Bernoulli numbers are $B_k$ in every note ($\beta_k$ stays with the beta family); $bP_{n+1}$ in both
  notes on exotic spheres; no letter with two meanings in `james_two_primary_orders` and
  `segal_c2_weight_zero_splitting`.
- Found on the way and entered under Dissent (Konrad: "add errata"): the misprint `gi_2016_thm_1_1_k_range`,
  "$k>1$" for $k\geq1$ in Guillou–Isaksen's Theorem 1.1 (2) and Corollary 6.3, settled by their own Theorem 6.2 and
  Table 5; with it the reference `GuillouIsaksen2016EtaInvertedR`, which the note `eta_inverted_sphere` now cites.
  And the misprint `rondigs_2016_third_line_eta_inverted`: Röndigs's sentence that
  $\pi_{n+3,n}\mathbb{1}^\wedge_2$ is nontrivial is printed without $[\eta^{-1}]$. With $[\eta^{-1}]$ it holds for
  every $n$; as printed only for some (over $\mathbb{C}$ for $n\geq4$, not for $n=1,2$), so it was first entered
  under "Didn't understand"; a misprint on Konrad's word, settled by the sentences around it and the paper's
  Theorem 4.10. The note now cites the computations themselves.

## 2026-12-10 — Lean: the maps whose injective objects are the motivically fibrant spaces

- `lean/AtlasOfSpheres/MotivicFibrant.lean` (non-generated, no `sorry`, standard axioms only): the set `J` for the small
  object argument towards a real π_{a,b}. On simplicial presheaves on smooth schemes of finite type: horn inclusions
  times representables, and Hirschhorn's horns on the three kinds of maps the motivic localization inverts (the empty
  scheme, homotopy pushouts of elementary distinguished squares, `𝔸¹`-projections); `J₊` for pointed spaces. That its
  injective objects are the motivically fibrant spaces is the literature's theorem (Hirschhorn 3.4.1, 4.2.4;
  Dugger–Hollander–Isaksen, Blander), not formalized.

## 2026-12-10 — Lean: smooth schemes of finite type form an essentially small site; motivic spaces live there

- `lean/AtlasOfSpheres/SmFtSite.lean` (non-generated, no `sorry`, standard axioms only) proves that quasi-compact
  schemes locally of finite type over any scheme form an essentially small family (a TODO of mathlib, which has the
  affine case), by gluing finitely many affine pieces from TauCeti's small family of affine schemes of finite type.
  Hence `SmFtSite S`, the smooth `S`-schemes with quasi-compact total space (over `Spec k`: smooth of finite type,
  Morel–Voevodsky's site), is essentially small, as the small object argument needs.
- `MotSpace k` and `MotSphere k p q` are now presheaves on that site (the spheres restricted from `Sm/k`); the
  statements are unchanged.

## 2026-12-10 — Lean: π_{a,b} is stated at the level its degree gives it

- `UnstablePi` (abelian, `a ≥ b + 2`) is joined by `UnstablePiGrp` (groups, `a ≥ b + 1`) and `UnstablePiSet` (sets,
  `a ≥ b`); each checks its degree condition by `omega`. 18 statements in degree 0 or 1 that claimed an abelian sheaf
  now compare the cell with the underlying sheaf of groups or sets of the value (`AbSheaf.toGrp`, `AbSheaf.toSet`).
  The map rule `abh_p1_freudenthal_iso` has no statement until its sheaf-of-sets part has a rendering (SPEC §5.1).

## 2026-12-10 — Lean: motivic spaces and spheres are real definitions, over any base

- `lean/AtlasOfSpheres/MotivicSpace.lean` (non-generated, no `sorry`, standard axioms only): a pointed motivic space over
  a scheme `S` is a pointed simplicial presheaf on `Sm/S`; `S^{p,q} = S^{p-q}_s ∧ 𝔾ₘ^{∧q}` uses TauCeti's simplicial
  spheres and its `𝔾_{m,S}`, the base change from `Spec ℤ`, smooth over every base. The placeholders `MotSpace` and
  `MotSphere` are gone; `AbSheafOn S` generalizes `AbSheaf k` to any base. The homotopy theory (`UnstablePi`) is still a
  placeholder, so no motivic statement is placeholder-free yet.

## 2026-12-10 — Lean: Nisnevich sheaves of abelian groups on smooth schemes are a real definition

- `lean/AtlasOfSpheres/SmoothNisnevich.lean` (non-generated, no `sorry`, standard axioms only) defines `Sm/k` (mathlib's
  smooth schemes over `Spec k`) with TauCeti's Nisnevich topology, proves that presheaves on it can be sheafified
  (through the affine smooth `k`-schemes, an essentially small 1-hypercover dense subsite), and with it `AbSheaf k`, an
  abelian category. It replaces 11 placeholders of `Core.lean`: `AbSheaf`, `AbSheaf.Iso`, `.sections`,
  `.sectionsGroup`, `.sum`, `.modN`, `.const`, `.IsExtension`, `ZSheaf`, `ZeroSheaf`, `GmSheaf` (sheafified; that it
  is already a sheaf is open, TODO).
- No motivic statement is placeholder-free yet: each still names `UnstablePi`, `StablePi` or a sheaf such as `KMW`.

## 2026-12-10 — Jean Fasel's answers to the "Didn't understand" points

- A new reference, `FaselPersonalCommunication2026` (his e-mail of 2026-12-10), cited as "by personal communication,
  Jean Fasel" wherever the atlas rests on it.
- Resolved on the Dissent page: Asok–Fasel's Corollary 6 (the range is $j\geq-3$, a typo; the family's statement says
  so, its cells stay $-3\leq j\leq3$, since above them the stem vanishes in the cases the atlas has); Asok–Bachmann–Hopkins' Theorem 7.2.1 (the right map is onto for
  $j\geq d-3$, an isomorphism for $j\geq d+3$, new family `abh_first_stem_punctured_high`); their Theorem 7.2.2(3) for
  $d=2,3$ (not of that form), so `abh_first_stem_s3` and `abh_first_stem_suspended` now start at $d=4$ and their $d=2,3$
  cells are no longer entered, except $d=3$, $r=0$ from Asok–Fasel–Williams.
- The two settled as typos are now under misprints and the 7.2.2(3) one under errors, no longer "Didn't understand,
  resolved": a resolved `unclear` entry takes the kind its resolution shows (SPEC §13.14).
- Still open, with his answer recorded: Morel's epimorphism $\pi_1(S^1\wedge\mathbb{G}_m^{\wedge i})\to\KMW_i$ for
  $i\geq3$ (not known; the bound in `pi1_s1_gm_contractions_open` is dropped), and the stabilization of the
  $\mathbb{A}^1$-degree of $\mathbb{A}^2\smallsetminus0$ in positive characteristic (expected in characteristic
  $\neq2$ by the KO-degree map; unknown in characteristic $2$).

## 2026-12-10 — Lean: the C₂-equivariant stable stems are a real definition

- `lean/AtlasOfSpheres/EquivariantStable.lean` (non-generated, no `sorry`, standard axioms only) replaces the placeholder
  `C2StablePi` of `Core.lean`: π^{C₂}_{s,w} is the colimit of π^{C₂}_{A+2n,B+n}(S^{P+2n,Q+n}) under the ρ-suspension, for
  all integers s, w, in Dugger–Isaksen's indexing (the one of all four tables). The 176 table cells and the vanishing
  rule of the C₂ stable atlas mention no placeholder since; their proofs are `sorry`.
- The stabilization `stab_c2` is real too (`c2Stab`: suspend trivially and by the sign into a term of the sequence,
  then the colimit inclusion), so the two equivariant Freudenthal rules and with them all 11 unstable C₂ statements
  are placeholder-free; the placeholder `AtlasFun` is gone. Open: the fixed-point map of the stable stems,
  independence of the start (TODO).

## 2026-12-10 — Lean: S^V ∧ S^W ≅ S^{V⊕W} and the two C₂-suspensions

- `lean/AtlasOfSpheres/EquivariantSuspension.lean` (non-generated, no `sorry`, standard axioms only). The smash of any
  two representation spheres is the next one (`RepSphere.smashHomeomorph`), by one stereographic formula that commutes
  with sign changes. The trivial suspension π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b}(S^{p+1,q}) and the sign suspension
  π^{C₂}_{a,b}(S^{p,q}) → π^{C₂}_{a+1,b+1}(S^{p+1,q+1}), homomorphisms for a > b (`c2SuspensionHom`,
  `c2SignSuspensionHom`). The underlying map is now an instance of a general exterior product of generalized loops
  (`extProdHom`). Open: the stable groups (TODO).
- The smash of representation spheres moved to `lean/AtlasOfSpheres/RepSphereSmash.lean`, and the special smash
  Sᴺ ∧ S^{bσ} of `EquivariantSmash.lean` is now that general one (`cubeSmashMap_apply`), not a second copy of the
  formula: the C₂ files are 373 lines shorter.

## 2026-12-10 — Lean: C₂-homotopy classes, the pinch group law, the underlying map

- `lean/AtlasOfSpheres/EquivariantHomotopy.lean` (non-generated, no `sorry`, standard axioms only). Paths of based
  G-maps are based G-homotopies, so `C2Pi p q a b ≃ [S^{a,b}, S^{p,q}]^{C₂}_*` as G-homotopy classes
  (`c2PiEquivClasses`). The group law of `C2Pi` is the pinch sum along any trivial coordinate of S^{a,b}
  (`c2PiEquivClasses_symm_mul`). The underlying homomorphism π^{C₂}_{a,b}(S^{p,q}) → πₐ(Sᵖ) (`c2UnderlyingHom`),
  for the identification Iᵃ/∂Iᵃ ≅ S^{a,b} of the cube maps.

## 2026-12-10 — Stories of the spheres, and links to the other atlases

- Stories of S², S⁴, S⁸ as the bases of the three Hopf bundles (Hatcher Examples 4.45–4.47, §4.B; citation_checked).

- A note can be about a sphere (`about: {atlas, target}` without `source`; schema, validator E025) and then shows on the
  sphere's page as "About Sⁿ". First stories, following the division algebras ℝ, ℂ, ℍ, 𝕆: S⁰ (shown on the page of S¹,
  the first sphere of the grid), S¹, S³, S⁷ (Hatcher §3.C, §3.D; S⁰ and S³ citation_checked, the other two unverified).
- The bundle carries `sphere_links`, the image of each sphere under the maps (same index transforms as the cells). A
  classical sphere page lists "In the other atlases": the motivic and C₂ spheres that realize or restrict to it (S⁷ ←
  S^{7,0}…S^{7,7}, S^{7,4}, …) and the stabilization to the sphere spectrum, linked to `/classical-stable/`.

## 2026-12-10 — v0.3.0: the first Lean code of the atlas's own

- Release `v0.3.0` (Konrad), still a preview: no DOI, addresses may change. `CITATION.cff`, `package.json`,
  `pyproject.toml` and `lean/lakefile.toml` say 0.3.0; `/news/` announces the equivariant Lean code below, the first
  that goes beyond mathlib and TauCeti, to be offered to TauCeti and later to mathlib.

## 2026-12-10 — π^{C₂}_{a,b}(S^{p,q}) is [S^{a,b}, S^{p,q}]^{C₂}_*, proved in Lean

- `lean/AtlasOfSpheres/EquivariantSmash.lean` (non-generated, no `sorry`, standard axioms only). The exponential law for
  any group G: a smash map Iᴺ × Y → W gives π_N(Map_*(Y, X)^G) ≃ π₀(Map_*(W, X)^G). The smash product
  Sᴺ ∧ S^{bσ}, as TauCeti's pointed quotient (Sᴺ × S^{bσ}) / (Sᴺ ∨ S^{bσ}), is homeomorphic to S^{N+bσ} through an
  explicit C₂-map, in stereographic coordinates (u, v) ↦ s⁻¹(s u, s v). Together: `c2PiEquiv`, a bijection from
  `C2Pi p q a b` to the based C₂-homotopy classes of based C₂-maps S^{a,b} → S^{p,q}. Open: the group structure as the
  pinch one, the underlying map, equivariant suspension (TODO).

## 2026-12-10 — The unstable C₂ groups are real definitions in Lean

- `lean/AtlasOfSpheres/Equivariant.lean` (non-generated, mathlib and TauCeti only) replaces the placeholders `C2Pi` and
  `C2Pi.group`. For any group G: the based G-maps as a subspace of the mapping space and its homotopy group
  (`EquivariantHomotopyGroup`, the G-homotopy classes of based G-maps Sᴺ ∧ Y → X). For C₂ = ℤˣ: the representation
  sphere S^{m+nσ} as a unit sphere with the sign action, its fixed points and underlying space identified with
  TauCeti's spheres, `C2Pi p q a b = π_{a-b}(Map_*(S^{bσ}, S^{p,q})^{C₂})`, and the fixed-point map `c2FixedPoints`
  (a homomorphism for a − b ≥ 1).
- The generator states unstable C₂ values on `Additive (C2Pi …)` with `[NeZero (a - b)]`, the value 0 as `Subsingleton`
  (true for a = b too), and the fixed-point map rules with the real `c2FixedPoints`, no longer excluding a = b. 9 of 11
  C₂-unstable statements are free of placeholders; the Freudenthal rules wait for the stable groups (`AtlasFun`).

## 2026-12-10 — Every classical item has a Lean statement

- `adamsM k` in `Core.lean`, Adams' m(2s) for the stem k = 4s − 1 as the denominator of mathlib's `bernoulli (2s) / 4s`,
  is the Lean rendering of the data's `adams_m`. The family `adams_image_of_j_summand` (stems 15–87) is now stated:
  `ZMod (adamsM (4s − 1))` injects into `StableStem (4s − 1)`. No classical item is left without a statement, and all
  classical statements rest on mathlib and TauCeti definitions only. Not yet kernel-checked: that `adamsM` gives the
  atlas's numbers (TODO, PaperLib's `adamsDenom`); that the summand is the image of J (J is not formalized).

## 2026-12-09 — Full SEO audit (81/100), and what it fixed at once

- Eleven specialist agents on the live site (report local, `private/seo-audit-2026-12-09/`): 81/100 against 83. Most of the
  drop was the title shortening of the same day: 79 titles and headings ended in "…", some without their claim. Fixed: an item
  page's heading keeps the whole title, a title is never cut with an ellipsis, "κ̄" keeps its space.
- `/lean/` is titled "Lean 4 formalization of homotopy groups of spheres: roadmap". The JSON-LD of items, tables and
  atlases names its author, site and atlas Dataset instead of pointing at nodes of other pages; stem, sphere and table
  Lean pages are WebPages with author, licence, atlas Dataset and the plain-text spellings. `llms.txt` says which pages
  link their JSON, names the conventions and the repository, and gives file sizes. The home page has a note for newcomers
  (the stable range, Wikipedia, nLab, Hatcher).

## 2026-12-09 — The external SEO report: Dataset on every atlas and table, shorter titles, plain-text spellings

- Checked against the build: the report was partly out of date (the home page already had a Dataset, items a Claim with
  its sources and `dateModified`; no title carries an author; there are 37 `/lean/` pages, not hundreds, each with its
  own statements). Done: a `Dataset` (CC BY 4.0, cells file) on each atlas page, on each table page (based on its source
  works); each work defined once, in `/refs/` and in the graph of the page that cites it; item pages with author,
  licence, the atlas's Dataset and `citation`; a build gate for dangling `@id` and Dataset without licence.
- Titles of items and table Lean pages cut at a clause end to 70 characters, the searched words kept: 190 were longer,
  33 are. The plain-text spelling of a group (`pi_{9,5}(S^{6,3})`, `pi^s_86`, `86-stem`) as `alternateName` and as an
  "Also written" line on entries, stem and sphere pages. Lean pages of tables open with what the table states, its
  sources and the definitions used, and stay indexable (no `noindex`: they carry the "proved in Lean" level).

## 2026-12-08 — The test suite three times faster

- `pytest -n auto` here: 228 s → 76 s, CPU 1,997 s → 395 s; 734 tests as before. The real atlas is parsed and
  resolved once per run, not once per module and worker: `tests/conftest.py` keeps the results in `build/test-cache/`
  under a hash of the data and the scripts (`real_plain`, `real_atlas`, `real_table`). Contribution tests apply to a
  small atlas with the real atlas ids (`small`, `small_repo`; 0.16 s an apply instead of about 25 s): moderation and
  publishing, errata, the literature campaign's check (`lit.py` gains `ATLAS_FILE` for it), the weekly leads runs and
  the Lean-source guard. Two runs stay on the real atlas end to end: the publisher's commit-push-build and the weekly
  leads CLI dry run.

## 2026-12-08 — The repository is public: the site links it, and every Lean statement its source

- `PUBLIC_REPO=https://github.com/konradvoelkel/spheres` in `site/site.env`: `/contribute/` and the about page offer
  pull requests beside the form, with the rules of `CONTRIBUTING.md`; the README's "Contributing" links the form and
  the rules.
- Every Lean statement on an item page and on `/lean/` links its `.lean` file on GitHub at the commit the site was
  built from, at its declaration's line (2,130 statements and companions); an item's facts link the file, the glossary
  the non-generated adapter. With `PUBLIC_REPO` empty no page links the repository (an e2e test builds such a tree).

## 2026-12-08 — The stable stems in one row again

- Konrad: rows of ten (stem = row + column) were confusing, above all because the console's preview of the stable
  atlas, seen from another atlas, showed one row and the page then showed ten. The grid of `/classical-stable/` and the
  stable tables on their `/t/` pages show the stems in one row again, a column per stem; the map opens at stem 0. The
  layout code for it (`place`, `wrap` in `grid-core.js`, the start view to stem 90 in `gridmap.js`) is gone. An e2e test
  checks that the preview and the page show the same number of rows.

## 2026-12-08 — No history rewrite before going public

- gitleaks 8.30.1 over all refs at `8252160`: no leaks found. The `git filter-repo` rewrite planned on 2026-12-06
  (drop the old server notes and this machine's paths) was rehearsed and checked, then dropped on Konrad's word: the
  notes hold no secret and are out of date, the server's address is public DNS, the paths name only the machine.
  Commit ids stay as they are; no new repository, no new deploy key (`research/going-public.md` §2.2, §3 B).

## 2026-12-08 — Raster logo: an apple-touch icon and a square avatar

- `web/icons.mjs` draws three PNGs from the logo SVGs (`scripts/logo.py`), on white: `apple-touch-icon.png` (180 px,
  the plain mark; linked from every page), `icon-512.png` and `logo-1024.png` (the full logo, square: the repository's
  avatar). They are committed (the server has no browser); `--check` in `check.sh` fails when the SVGs or the script
  changed since they were drawn. A version improved by a diffusion model is still open (no model on this machine).

## 2026-12-08 — $C_2$ atlases: the equivariant degree; four open cells become "Didn't understand"

- The $C_2$-unstable atlas gets the equivariant degree, read in the unstable sources themselves rather than carried
  from the stable atlas: family `c2_equivariant_degree`, $\pi^{C_2}_{p,q}(S^{p,q})\cong\mathbb{Z}\oplus\mathbb{Z}$ for $p-q\geq2$, $q\geq2$, a
  self-map of $S^{n+q\sigma}$ being determined by its degree and the degree on the fixed sphere, with the two congruent
  mod 2 (tom Dieck 1987, II (4.11)–(4.19); Szymik 2007 for even $q$). The other self-maps (fixed sphere $S^0$ or $S^1$, and
  $S^{2+\sigma}$) stay without a value; $S^{n+\sigma}$, $n\geq3$, already had May's.
- The $C_2$-stable cells $(15,12)$, $(16,12)$, $(17,12)$, $(15,8)$: Guillou–Isaksen's Tables 12.1, 13.1, 13.2 and
  Belmont–Isaksen's Tables 14–16 settle extensions by ρ, h and η but not by 2, so the groups stay open; they are two
  `unclear` errata now (`gi_2024_two_extensions_stems_15_17`, `gi_bi_two_extension_stem_15_coweight_7`).
- The $C_2$-stable rows $w=15,16$ get nothing: Guillou–Isaksen tabulate no groups there, and the atlas does not read charts.

## 2026-12-08 — Data: items of M13 settled from their sources (D1, D7, D9, D11, D14, D15, D19, A3, B1)

Each item read at its locator and logged in `docs/VERIFICATION.md` (log of 2026-12-08).

- $\pi_{9,5}$ over $\mathbb{C}$ (`hornbostel_pi_9_5_c`, audit point A3): no longer "$(\mathbb{Z}/2)^3$, proved,
  integrally". Hornbostel's Lemma 2.10 states the integral isomorphism, but its proof uses the arithmetic square at the
  prime 2 only; the entry now bounds the integral group by its 2-primary part $(\mathbb{Z}/2)^3$ and leaves the odd
  part open.
- $\pi_{16,9}$ over $\mathbb{C}$, 2-completed (`andrews_eta_4_c`, audit point B1): bounded nonzero by Andrews' class
  $\eta_4$ (Definition 3.2), which the family `andrews_w1_periodic_eta2_eta4_c` named without entering the cell.
- Rationally, $\pi_{i,0}(\mathbb{A}^n\smallsetminus0)(k)\otimes\mathbb{Q}=H^{2n-1-i,n}(k;\mathbb{Q})$ for $n\geq2$ over a field
  that is not formally real (family `afh_rational_punctured_affine_space`, Asok–Fasel–Hopkins 2022, Theorem 5.3.3):
  the first rationalized values of the motivic unstable atlas (item D7), sections over the base only.
- The base `p_adic_field` is now low-dimensional and nonreal (Ormsby–Østvær 2014): the ten motivic stable items that
  require `cd_le_2` or `nonreal` reach it, after a review (item D9). Not `finite_cd_level_4`, which no source read states.
- RSØ in characteristic $p$ (item D11): the vanishing $\pi_{n+1,n}\mathbb{1}=0$, $n\geq3$ (`rso_first_stem_vanishing`) was
  entered integrally over every perfect field of characteristic $\neq2$; Theorem 5.5 of Röndigs–Spitzweck–Østvær proves
  it for $\mathbb{1}_{\mathbb{Z}[1/p]}$. Now characteristic $0$, with a new family for odd characteristic, characteristic
  inverted. The rest of the $\mathbb{Z}[1/p]$ first stem was in the atlas already (`rso_first_stem_char_p`).
- $W(\mathbb{F}_q)$ (item D15): a note gives both cases, $\mathbb{Z}/4$ for $q\equiv3$ and $\mathbb{Z}/2[\epsilon]/\epsilon^2$
  for $q\equiv1\bmod4$ (Kelly, arXiv 1608.02913, Example 35); the sheaf stays unevaluated over $\mathbb{F}_q$, since the
  base does not fix $q\bmod4$.
- Follow-up literature for $\pi_1(S^1\wedge\mathbb{G}_m^{\wedge i})$, $i\geq3$, and the unstable degree over $\operatorname{Spec}\mathbb{Z}$
  (item D14): searched on arXiv, nothing settles either; both stay open, with the search in their notes.
- GW and W of $\mathbb{R}$ and $\mathbb{F}_q$ at a locator (item D19): done on 2026-12-07 (four arXiv papers stating them,
  each citing the textbook); nothing dropped.
- The 2026 resolution release (item D1): its page still sits behind a bot check and no human-written preprint is on
  arXiv; the effort stays `announced`, no data change.

## 2026-12-08 — Data and display items of the decision table (D8, D12, D13, D24, A1, A2, B2)

- Toda's 3-primary cells $\pi_{35}(S^5)$ and $\pi_{35}(S^3)$ (D8): the atlas follows Toda's later table (2003, table
  5.6) and Part I, $(\mathbb{Z}/3)^2$ and $\mathbb{Z}/3$, instead of its evaluation of Part II ($\mathbb{Z}/3$, $0$); the
  Dissent entry `toda_1965_1966_three_primary_stem_30_32` is resolved and keeps Part II's values on record.
- The Wu web table errata (D24): both cells re-read on the page, $\pi_{25}(S^7)$ and $\pi_{17}(S^9)$, which differ from
  Toda's table as recorded; the errata are now `citation_checked`. The undated page is cited with the year of access,
  2026, and its note says so.
- $\pi_n(S^n)=\mathbb{Z}$ (A1): a classical family `classical_degree` (Hatcher, Corollary 4.25, read at p. 361) is the
  source on every sphere; $\pi_{10}(S^{10})$ and the other spheres above $S^8$ showed Morel's value carried by complex
  realization. The resolver already ranks a classical family above a transported value; it had no classical one.
- The open rows $\pi_{26}$–$\pi_{31}(S^2)$ (A2) read "unknown; nonzero (Ivanov–Mikhailov–Wu, Theorem 1)" instead of
  "nonzero — nonzero (…); in the stems ≡ 1 mod 8 by odd torsion": a bound whose note begins with "nonzero" no longer
  gets the bare word in front of it (`boundsLine`, shared by the pages and the drawer), and the bound notes of
  `imw_s2_s3_nonvanishing` and `imw_s2_s3_contains_z3` drop the proof detail and the pointer to another family (the
  families' statements keep both). No value changes.
- Toda's bounds at single primes (B2): where several open values of a classical cell each contain a cyclic group (Toda
  1960's $\alpha$ families, one per prime), the sphere and stem pages and the drawer's "Known" show them as one group,
  e.g. $\pi_{26}(S^2)$ contains $\mathbb{Z}/1365=\mathbb{Z}/3\oplus\mathbb{Z}/5\oplus\mathbb{Z}/7\oplus\mathbb{Z}/13$ (an
  abelian group with elements of orders $a$, $b$ has one of order $\operatorname{lcm}(a,b)$). 326 cells. The data stay per
  prime; each bound with its source stays under "All values here" and in the page's Sources (`combinedBound`,
  `web/lib/groups.mjs`).
- Numerology, one chunk (D12): the note `three_primary_classes_stems_31_80` names the 3-primary classes of the stable
  stems 31–80 outside the image of J from Ravenel's Table A3.4 ($\beta_1\beta_2$ in 36 to $\beta_2^3$ in 78, the
  brackets $\beta_{3/2}$, $x_{45}$, $x_{68}$, $x_{75}$, the orders 9 in stems 45 and 75); with the image of J they account
  for the 3-part of every determined stem there.
- Frontier, the atlas's own gaps (D13): the family `p1_contracted_witt` continues the contractions of
  $\pi_1(\mathbb{P}^1)$ past $\GW$, $\pi_{b+1,b}(\mathbb{P}^1)\cong\W$ for $b\geq3$ (Morel, Corollary 6.34, Theorem 5.13,
  Lemma 1.48; $\mathbb{Z}/2$ over $\mathbb{C}$, $\mathbb{Z}$ over $\mathbb{R}$). The two Dugger–Isaksen tables state the
  range their cells have: the $\mathbb{C}$ table has no cell at $(-1,-4)$ (no source read states the vanishing of Ext in
  negative stems), the $\mathbb{R}$ table's cells end at the display window, $w\geq-5$.

## 2026-12-08 — Asok–Bachmann–Hopkins' first stems below the stable window

## 2026-12-08 — Asok–Bachmann–Hopkins' first stems below the stable window; the stabilization of the $\mathbb{A}^1$-degree

- New family `abh_rso_first_stem_stable_range`: over a field of characteristic $0$, the first stem
  $\pi_{s+1+r,r}(S^{s+d,d})$ for $s\geq3$, $d\geq6$, $0\leq r\leq d-6$ is
  $\KM_{d+2-r}/24\mathbin{.}\pi_{r-d+1,r-d}\mathbf{kq}$, the composite of the $\mathbb{P}^1$-Freudenthal range
  (`abh_p1_freudenthal_iso`) with Röndigs–Spitzweck–Østvær 2024, Theorem 1.1 (both re-read on the page). These cells
  ($\pi_{4,0}(S^{9,6})$, $\pi_{4,0}$ and $\pi_{5,1}$ of $S^{10,7}$, the matching cells of $\mathbb{A}^d\smallsetminus0$
  and of the other $S^{s+d,d}$) showed only the bound $\KM/24$, because their stable cell lies below the stable
  window ($w\geq-5$); the window is unchanged. `abh_first_stem_s3_low` and `abh_first_stem_punctured_low` now cover
  only $n=r-d=-5,-4$, where the value arrives along the stabilization map.
- The $\mathbb{A}^1$-degree of $\mathbb{A}^2\smallsetminus0$ stabilizes isomorphically over fields of characteristic $0$:
  `pi_3_2_of_s_3_2_sections` has a new `stab_motivic` implication `iso` at `char0_field`, from Bachmann's "The zeroth
  $\mathbb{P}^1$-stable homotopy sheaf of a motivic space" (new reference `Bachmann2021Zeroth`, Theorem 1.1 with $n=2$)
  and Morel's Corollary 24. In positive characteristic it stays "nonzero" (Morel 2004); Bachmann's Example 1.2 seems
  to claim more without an argument, recorded as the Dissent entry
  `bachmann_2021_example_1_2_positive_characteristic` (Didn't understand).
- Asok–Bachmann–Hopkins' Theorem 7.2.2 re-read on the page: nothing further to enter (parts (1)–(2) and the three
  Dissent entries on its ranges were in place since 2026-12-07; Remark 7.2.3 names no range). `abh_first_stem_s3` now
  cites (3) at its page and points to `abh_2023_thm_7_2_2_part_3_small_d` for $d=2,3$.

## 2026-12-07 — Search, second pass: a page for every stem, superseded entries, titles and headings

From the live SEO audit of the day (fixes 1–4).

- Every stable stem has its page: `/classical-stable/stem/<k>/` for k = 0 to 127 (the 15 stems with entries of their
  own, π₆₁ˢ = 0 and the Kervaire stems among them, had none and were 404). The page answers first (the integral value
  and its source), then lists every entry about the stem, integral, at a prime and superseded. Neighbour links and the
  stems index go stem to stem; all are in the sitemap (127 stays `noindex`); `/llms.txt` names the range, and the build
  fails if a stem in it has no page.
- An entry that a newer one supersedes (π₈₂ˢ and π₈₃ˢ "2-primary part not determined", π₅₁ˢ, π₆₀ˢ, π₆₂ˢ, a motivic
  one) says so in a banner under its heading, with the newer value, status and source; its title and description start
  with "Superseded:", it is `noindex, follow` and out of the sitemap, and `/open/` no longer lists it.
- Grid cells carry their value once in the page's text: the hidden plain copy beside the typeset value is gone (it made
  extracted text read "Z/24Z/24", 1,819 times on `/`); the link's `aria-label` keeps the plain value.
- Titles have no TeX braces (π₁₇₊ₖ(S¹⁷), π₁,₋₁(𝟙), S^(2σ)), and the build fails on a brace or backslash in any title or
  description. The katex macros (`\KM`, `\Gm`, …) and more commands get their Unicode form. The home page is
  "Homotopy groups of spheres: tables in 8 atlases". Long titles shorten their suffix (": table", "…: <atlas> stems"):
  132 over 70 characters, was 171. Sibling pages that shared a description name their own statement; technique
  descriptions end at a sentence, never with "…"; the build fails on a description shared by two indexable pages.
- Headings carry the titles' statements: item pages ("π₆₁ˢ = 0: the 61st stable homotopy group of spheres is trivial"),
  atlas landing pages ("Table of … homotopy groups of spheres"), sphere, stem and open-cell pages, the home page. Plain
  `<sub>`/`<sup>` get hidden TeX marks, so "π17(S10)" reads π_{17}(S^{10}) in extracted text.
- Page sizes: `/` 1.33 → 1.24 MB, `/classical-unstable/` 1.31 → 1.22 MB; the sphere pages grow by a few kB (the marks).

## 2026-12-07 — Search: the answer before the controls on every page, the Lean boilerplate once

From the third SEO pass (page order and Lean; titles, descriptions and stem pages were a separate change).

- Entry, family, rule and table pages open with the heading and one sentence that answers: an entry's value with its
  status and its sources with the locator ("π₆₁ˢ = 0, proved. Sources: Wang–Xu 2017, Theorem 1.9 …"), or what is
  known of an open group; a family's or rule's statement's first sentence; a table's count and range of groups, then
  its values. Badges and facts follow; "Add information" and the votes come after the mathematics, before Lean.
- A table's values are text with a small arrow to their row (named by the group): the grid of links only was dropped
  by text extraction as a block of links, and with it every value.
- The landing pages of the paged atlases (`/motivic-unstable/`, `/c2-unstable/`) have the atlas's heading and a
  sentence on what the atlas holds before the sphere, its heading and its picker. The motivic stable atlas opens over
  ℂ (`default_base` in `atlas.yaml`, new): over a perfect field k its default view showed 24 of 792 cells with a
  value, ℂ's 101 integral and 690 2-complete values were behind the base buttons. The ~250-word legend under every
  grid is folded ("What the marks in the cells mean").
- The definitions and lemmas of `TauCeti.lean` are a glossary on `/lean/#glossary`, once; item pages link each name
  there and say so in one line (the folded block was 48–78 % of a classical entry's text, on 105 pages). A table's
  Lean statements, one per value, are on `<table page>/lean/` (they were 83–96 % of a table page's text, 222 theorems
  on Toda's 1962 table); the table keeps a summary and links each value's statement. `sorry` reads "proof not yet
  formalized" everywhere, on `/lean/` too (208 rows said "not proved yet (sorry)"). The "proved in Lean" badge links
  the Lean section, or on a sphere's or stem's page the value's own statement.
- The build checks that every link to an anchor lands on an element with that id.
- Toda's 1962 table: 14,282 extracted words, 7,989 of them Lean, became 6,717 with 160 Lean; its page went from 336 to
  258 kB.

## 2026-12-07 — Open cells on a page per atlas; every card of /lean/ a link

- `/open/` keeps the problems of the field and the conjectures and lists the open cells by atlas; each atlas's open
  cells, with their bounds, wild guesses and what the other atlases say, are on `/open/<atlas>/` (the one page had
  passed the 2 MB a page may have with the new first-stem and Toda families). A cell's drawer links its row there.
- Every card at the top of `/lean/` is a link (Konrad): the proved statements to the new list "Proved in Lean" (also
  `/lean-proved.json`), the formalized ones to the statements by atlas, the placeholders and what is not formalized
  to their sections.
- The publisher fetches tags with the branch, so that the server's build names its release (v0.2.0 went live as
  "v0.1.0+115").

## 2026-12-07 — A page per classical sphere and per stable stem (SEO audit, item 5)

- No address stated a single classical group: the values lived only in the grid, behind `#cell=`. Now
  `/classical-unstable/s/<n>/` (n = 1 to 35) lists every π_{n+k}(S^n) the atlas has, and `/classical-stable/stem/<k>/`
  the stem π_k^s (113 stems; the 15 stems whose integral value an entry gives keep the entry's page). Plain HTML, no
  script: a sentence that answers first, then a table with each value, its status and verification, and its source with
  the locator where the data fixes it (a table cited in several parts names its works and links the full list of
  citations below). Localized values say so (2-complete, rationally); a proved integral value stands alone.
- Titles in searchers' words ("π_{10+k}(S¹⁰): homotopy groups of the 10-sphere", "π₁₇ˢ: the 17th stable homotopy group
  of spheres"), descriptions that state values, canonicals, breadcrumbs, the sitemap; a page with nothing beyond rational
  information (stem 127) is `noindex` and out of the sitemap. The atlas pages list the spheres and stems, the drawer
  links the cell's page ("On one page"), `/llms.txt` names both kinds; a stem page lists the unstable groups of its stem.

## 2026-12-07 — Search: answers first, schema, dates, titles

From the second SEO audit's action plan (fixes 6–12).

- Atlas pages say what the table holds before the controls: heading, one sentence with the range and how many groups
  have a value, then the console and the grid; the filters are folded under the grid. At 1280×800 the grid starts at
  641 px on `/` (was 707), the `/lean/` table at 498 (was 784); on a phone the `/lean/` heading at 250 (was 535). The
  stable stems are laid out in rows of ten, so stems 0–90 show at once. Layout shift stays 0.
- KaTeX's stylesheet is copied with `font-display: swap` (it said `block`); the build fails on anything else.
- Item pages: "In the other atlases" groups its links by map and target (one line per map, cells by value, the links
  about whose map nothing is recorded folded): 12 % of the rendered text of the π₆₁ˢ page, was 55 %.
- Table pages show the values first, laid out as the source lays them out (Toda's n × k), above the statement; the
  list with notes, sources and Lean follows.
- schema.org: the dataset on `/` has an identifier, a publisher, `datePublished`, one part per atlas with its cells file,
  and how its values are measured; the author has `sameAs` with the ORCID iD from `CITATION.cff` (the bundle's citation
  now carries it). Item pages describe a `WebPage` whose main entity is a `Claim` with the works it appeared in.
- Dates: an item page's lastmod (sitemap, `dateModified`, a `<time>` under "Last changed") is the newest of the item's
  own dates; other pages keep the build's date.
- Titles and descriptions: an entry's title leads with its value (π₆₁ˢ = 0: the 61st stable homotopy group of spheres);
  other item titles name homotopy groups or a table; atlas pages are "Table of … homotopy groups of spheres". A
  description says the status, the value or what the item gives, and its source, whole, in at most 160 characters. The
  build fails on a description that repeats the title, has a TeX brace or says "1 cells", and on an atlas or item title
  without homotopy groups, a table or a value.

## 2026-12-07 — v0.2.0: search fixes from the SEO audit, and Konrad's decisions on indexing

- Release `v0.2.0` (Konrad), still a preview: no DOI, addresses may change; the first release search engines may index.
  `CITATION.cff`, `package.json`, `pyproject.toml` and `lean/lakefile.toml` say 0.2.0; `/news/` has its entry.
- No layout shift when the explorer's script starts (Lighthouse desktop CLS was 0.43 on `/`, 0.64 on
  `/classical-unstable/`; now at most 0.05 on every atlas page, desktop and phone): the console's base, coefficient and
  view rows are in the page from the start and fold on a phone by CSS; the grid's note for readers without JavaScript
  is hidden by default. Without JavaScript a `<noscript>` stylesheet (`assets/nojs.css`) hides the buttons that need it
  and shows the note.
- `/motivic-unstable/` and `/c2-unstable/` are their own canonical and in the sitemap (they pointed at their default
  sphere page). Sphere pages with nothing beyond the vanishing range are `noindex` and out of the sitemap (Konrad).
- Formulas read as text where text is extracted: plain formulas carry TeX's `_` and `^` in visually hidden elements
  ($\pi^s_{61}=0$ reads "π^s_{61}=0", not "πs61=0"); $\neq$ is one character "≠" (plain HTML), and the formulas KaTeX
  draws show "≠" and "≢" instead of a private-use glyph over "=".
- A table cell's Lean link says "✓ proved in Lean" or "proof not yet formalized" (Konrad), not "not proved yet", which
  read as an open problem once the column header is lost.
- `robots.txt` carries `Content-Signal: search=yes, ai-input=yes, ai-train=yes` (Konrad: add it; the data are CC BY 4.0).
  `/about/` says that Konrad used to work in motivic homotopy theory.

## 2026-12-07 — The site: "Start here" on the notes, and smaller fixes from the UX reviews

- `/notes/` opens with a "Start here" box: the three beginner notes (stem 0, stem 1, the Hopf invariant) in reading
  order, above the chapters, and first in the page's subnavigation.
- A grid cell that shows a sheaf on its base names the base by its label for screen readers ("W(perfect field k)"),
  no longer by its id ("W(perfect_field)").
- `/conventions/` has a section "Bases": how entries pass from a general base to a special one, Spec ℤ and Spec ℤ₍ₚ₎,
  finite fields, characteristic 2 and p-adic fields, and a table of every base built from the data (the atlases that
  show it, the bases whose entries reach it, what the atlas assumes). The map table names complex realization as
  Betti realization and splits the fixed points into $X\mapsto X^{C_2}$ (unstable) and the geometric fixed points
  $\Phi^{C_2}$ (stable); stable groups are in $\mathrm{SH}(S)$, not only $\mathrm{SH}(k)$.
- Konrad: a grid cell whose value is long by prime shows its invariant factors, as Toda's and Ravenel's tables write
  it: $\pi^s_{23}=\mathbb{Z}/65520\oplus\mathbb{Z}/24\oplus\mathbb{Z}/2$ instead of eight summands. The drawer keeps
  the summands by prime and names the cell's form ("In the grid"); the data is unchanged.
- Konrad approved the logo (`web/assets/logo.svg`, `scripts/logo.py`) and the preview images (`web/assets/og/`).

## 2026-12-07 — Stabilization of η and of the degree; the web table of Wu at two cells

- The last two implications marked `unknown` (the $\mathbb{P}^1$-stabilization of the Hopf class and of the
  $\mathbb{A}^1$-degree) are now `nonzero` over fields of characteristic $\neq2$ (Morel 2004, §6.1, Theorem 6.2.2,
  Corollary 6.4.5).
- New reference `WuSpheresTable` (Jie Wu's table, the saved copy at Bielefeld; undated) and two errata where it differs
  from Toda's tables, its stated source: $\pi_{25}(S^7)=\mathbb{Z}/24\oplus\mathbb{Z}/2$ and
  $\pi_{17}(S^9)=(\mathbb{Z}/2)^3$ (Toda, Tables I–II, pp. 186–187, re-read). The web side is second hand (unverified).

## 2026-12-07 — GW and W of $\mathbb{R}$ and $\mathbb{F}_q$ at a locator

- The evaluations $\GW(\mathbb{R})=\mathbb{Z}\oplus\mathbb{Z}$, $\GW(\mathbb{F}_q)=\mathbb{Z}\oplus\mathbb{Z}/2$ and
  $\W(\mathbb{R})=\mathbb{Z}$ are now cited at locators read on the page (Bachmann–Østvær 2022, Levine 2013,
  Wilson–Østvær 2017, Bachmann–Hopkins) and `citation_checked`; the textbook originals (Lam, Scharlau) were not read.
  $\W(\mathbb{F}_q)$ stays without a value: it depends on $q\bmod4$, which the base `F_q` does not fix.

## 2026-12-07 — The $\mathbb{P}^1$-Freudenthal range rule is in place

- The TODO item "`freudenthal_range` rule" was already done on 2026-12-04 as the map rules `abh_p1_freudenthal_iso`
  and `abh_p1_freudenthal_edge` (Asok–Bachmann–Hopkins, Theorems 1, 6.3.1, 6.3.3); re-read on 2026-12-07, the range
  agrees. SPEC §2.4 and §10, DEVELOPMENT_PLAN and `docs/VERIFICATION.md` no longer call it "not implemented"; the
  stable-range imports stay open (the rule covers characteristic 0 only).

## 2026-12-07 — Asok–Bachmann–Hopkins 7.2.2(1)–(2); the first stem below $d-3$ from Röndigs–Spitzweck–Østvær

- Theorem 7.2.2 read on the rendered page. (1) $\pi_{4+r,r}(S^{3+d,d})\cong\pi_{d+r,r}(S^{2d-1,d})$ as
  `abh_s3_first_stem_desuspends` ($d\geq5$); (2) as `abh_s2_first_stem_odd` and, on the proof's reading,
  `abh_s2_first_stem_even` (unverified; new erratum `abh_2023_thm_7_2_2_part_2_even_d`: the printed $\KMW/h^0$ against
  the proof's differential $0$). All are open values with bounds: they relate cells without computing them, and as
  values they hid what the stabilization map carries into the same cells.
- **Correction**: `rso_first_stem` wrote $\pi_{n+1,n}\mathbb{1}$ as an extension of $\pi_{n+1,n}f_0\mathbf{KQ}$ for every
  $n\leq1$, but the map onto it fails at $n=-5$ (Röndigs–Spitzweck–Østvær 2019, Example 5.9). It now stops at $n=-4$;
  below, `rso_first_stem_kq` gives $\KM_{2-n}/24\mathbin{.}\pi_{n+1,n}\mathbf{kq}$ (RSØ 2024, Theorem 1.1). The stable
  cell and the 13 unstable cells that received the wrong value along the stabilization map now show the right one.
- The first stems of $S^{3+d,d}$ and $\mathbb{A}^d\smallsetminus0$ below $r=d-3$: the bound $\KM_{d+2-r}/24$ of
  Theorems 7.2.1 and 7.2.2(3) is now an open value (`abh_first_stem_s3_low`, new; `abh_first_stem_punctured_low`, which
  wrote $\KM/24\mathbin{.}?$), so the stable value reaches the cells with $n\geq-5$: six cells of
  $\mathbb{A}^d\smallsetminus0$ gained it. Beyond the stable window ($n\leq-6$) the cells show the bound only.
## 2026-12-07 — A temporary reading list on /contribute/

- Konrad: the works the literature campaign will not read itself (low relevance) and those it found no copy of are
  offered to helpers and their agents as a download, `/contribute/reading-list.json` (`to_read`, `to_find`), linked
  from the section "Read or find a paper for us"; not a page, and not part of the data package. Only bibliographic
  data and a one-line reason are exported (`scripts/reading_list.py`, tested); works already handled are left out.

## 2026-12-07 — Campaign proposals applied

- G. W. Whitehead, *A generalization of the Hopf invariant* (Ann. of Math. 51, 1950): reference `Whitehead1950GHI`;
  the parity misprint of its introduction (kernel of the suspension at the edge) is recorded in the reference note.
- Adams, *On the nonexistence of elements of Hopf invariant one* (Bull. AMS 64, 1958) and the proof (Ann. of Math. 72,
  1960): references `Adams1958`, `Adams1960` and the problem `hopf_invariant_one` with its history (Hopf 1935 as
  G. W. Whitehead reports it, Whitehead 1950, Adams 1958, Adams 1960).
- G. W. Whitehead, *On the homotopy groups of spheres and rotation groups* (Ann. of Math. 43, 1942) and *The
  (n+2)nd homotopy group of the n-sphere* (Ann. of Math. 52, 1950): references `Whitehead1942`, `Whitehead1950Stem2`.
  The 1942 paper takes the 2-stem as 0 after Pontrjagin's 1938 announcement: a fourth source of the existing Dissent
  entry `pontryagin_pi_5_s_3_zero` (instead of the new erratum the proposal drafted), the 1950 note part of its
  resolution.
- G. W. Whitehead, *On the Freudenthal theorems* (Ann. of Math. 57, 1953): reference `WhiteheadG1953`; his integral
  exact EHP sequence (Theorem 1) in the summary of the technique `ehp_spectral_sequence`.
- Serre, *Sur la suspension de Freudenthal* (C. R. Acad. Sci. Paris 234, 1952): reference `Serre1952`, cited on
  `toda_unstable_table` (π_7–π_9 of S³ and the 5-stem, Proposition 6 and its Corollary) and on the note
  `serre_odd_primes_even_and_odd_spheres` (Propositions 3–5, the first announcement).
- Serre, *Quelques calculs de groupes d'homotopie* (C. R. Acad. Sci. Paris 236, 1953): reference `Serre1953CRAS` and
  the resolved Dissent entry `serre_1953_cras_pi_10_s4` (misprint: Théorème 2 prints π₁₀(S⁴) = Z₂ + Z₂₄; it is
  Z/3 ⊕ Z/24, by the note's own Théorème 1 and the Hopf splitting).
- Hopf, *Über die Abbildungen von Sphären auf Sphären niedrigerer Dimension* (Fund. Math. 25, 1935): reference
  `Hopf1935`, the original source of the maps of Hopf invariant one on `hopf_splitting_s4_s8`; the 1935 step of
  `hopf_invariant_one` now cites Hopf directly instead of second hand.
- Freudenthal, *Über die Klassen der Sphärenabbildungen I* (Compositio Math. 5, 1938, received 1937): reference
  `Freudenthal1938`, the original source on `freudenthal_iso`, `freudenthal_edge` (whose statement now names the kernel,
  generated by the Whitehead square, after G. W. Whitehead 1953) and `hopf_edge_suspension_iso`; new map rule
  `freudenthal_even_sphere_2n_surjective` (π_{2n}(S^n) → π^s_n is onto for even n), with its Lean stub; resolved
  Dissent entry `freudenthal_1938_footnote_4_citation` (footnote 4 cites Hopf's Satz II′ for what is Satz VII).
- Toda, *On the double suspension E²* (1956): Theorem (8.10) and Corollary (8.11), the exponent p^{2m} of S^{2m+1},
  cited on the note `odd_primary_exponents_p_gt_3`, which already named "Toda's p^{2n}" without a source.
- Toda, *On unstable homotopy of spheres and classical groups* (Proc. Nat. Acad. Sci. USA 46, 1960): reference
  `Toda1960`; Theorem 2 (Toda's α_k(n) of order p on every S^n, n ≥ 3) as two bound-only families,
  `toda_1960_alpha_contains_z3` (Z/3 in the stems ≡ 3 mod 4 not ≡ 7 mod 8) and `toda_1960_alpha_contains_z15` (Z/15 in
  the stems ≡ 7 mod 8); the primes p ≥ 7 are in the statement only.
- Toda, *Extended p-th powers of complexes and applications to homotopy theory* (Proc. Japan Acad. 44, 1968):
  reference `Toda1968PJA`; Corollary 1 (the p-component of the stem 2(p²+2p)(p−1)−4 vanishes, stem 56 at p = 3) cited
  on the table `iwx_stable_stems_20_90`, whose row 56 has no 3-primary summand.
- May, *The cohomology of the Steenrod algebra; stable homotopy groups of spheres* (Bull. AMS 71, 1965): reference
  `May1965` and the resolved Dissent entry `may_1965_stem_23` (kind error: Theorem 1 gives the 2-primary stable 23-stem
  as Z/2 ⊕ Z/2 ⊕ Z/8 ⊕ Z/16; every later computation has Z/16 ⊕ Z/8 ⊕ Z/2).
- Arone–Mahowald, *The Goodwillie tower of the identity functor and the unstable periodic homotopy of spheres*
  (Invent. Math. 135, 1999): reference `AroneMahowald1999` and the new technique `goodwillie_tower` (for an odd sphere
  at p only the layers D_{p^k} are nontrivial, and P_{p^k} captures the v_j-periodic homotopy for j ≤ k). No entry uses
  the technique yet.
- Oka–Shimomura, *On products of the β-elements in the stable homotopy of spheres* (Hiroshima Math. J. 12, 1982):
  reference `OkaShimomura1982` and the note `oka_shimomura_beta_products` (kind beyond): which products β_sβ_{tp/r},
  p ≥ 5, vanish (Theorem A) and which are nonzero (Theorem B); every stem lies beyond the window, from 244 on at p = 5.
- Hopkins–Mahowald, *From elliptic curves to homotopy theory* (preliminary report, 1998): reference
  `HopkinsMahowald1998` and the family `hm_kappa_bar_192_periodic` (Proposition 11.3: κ̄ is v_2^32-periodic as an
  element of order 8, so π^s_{20+192j} contains Z/8).
- Segal, *Equivariant stable homotopy theory* (ICM Nice 1970, Actes, Tome 2, 1971): reference `Segal1971`, cited on
  the cell (0,0) of `araki_iriye_low_stems` (the Burnside ring); the family `segal_rational_c2_finite` (rationally,
  π^{C_2}_{s,w} vanishes off the lines s = 0 and s = w) and the note `segal_c2_weight_zero_splitting` (the weight-0 row
  is π^s_n ⊕ π^s_n(BC_2+)).
- Andrews, *New families in the homotopy of the motivic sphere spectrum* (Proc. AMS 146, 2018; read in the 2014
  preprint): reference `Andrews2018` and the note `andrews_w1_periodic_families` (kind beyond): six w_1-periodic families
  of nonzero classes over C, 2-completed, Theorem 3.12. A note instead of the six drafted families, since every member
  but ν, ν², ν³ lies above the window (w ≤ 6), where a family has no cell (W052).
- Bases: `morel_stable_zero_line_sheaf` now holds over every perfect field, characteristic 2 included, by
  Druzhinin's Theorem 5.8(a) (arXiv 1809.00087v6, p. 9); Hogadi–Kulkarni's presentation lemma over finite fields
  (arXiv 1612.09393v3, Theorem 1.1) is cited on `hopf_iso` and `pi_3_2_of_s_2_1`, whose Morel sources assume it
  (Morel's manuscript, p. 11, footnote 2). The family's Lean stub loses its hypothesis `ringChar k ≠ 2`.
- Ormsby, *Computations in stable motivic homotopy theory* (PhD thesis, Michigan 2010), Theorems 1.44–1.45: the
  Milnor–Witt stem 0 evaluated over a nondyadic $p$-adic field (base `p_adic_field`): the Witt line
  `ormsby_padic_witt_line_q1` ((Z/2)⁴) and `ormsby_padic_witt_line_q3` ((Z/4)²), π_{0,0} = GW(F)
  (`ormsby_padic_pi_0_0_q1`, `ormsby_padic_pi_0_0_q3`), π_{−1,−1} = F^× ⊕ Z/2 (`ormsby_padic_pi_m1_m1`), Milnor
  K-theory for w ≤ −2 (`ormsby_padic_milnor_line`); new requirement `q_3_mod_4`; resolved erratum
  `ormsby_2010_theorem_1_45_milnor_index` (the last case prints K^M_n for K^M_{−n}).
- Isaksen–Wang–Xu, *Stable homotopy groups of spheres: from dimension 0 to 90* (Publ. IHÉS 137, read as arXiv v3):
  Table 1, rows 70 and 71, cited on the open entries `classical_stable_pi_70_iwx` and `classical_stable_pi_71_iwx`. The
  IHÉS table gives one value per stem, alternative (1) of the PNAS table, which Burklund–Isaksen–Xu call incorrect;
  the entries stay open.
- Maps: the last two without a source now cite one read at a locator: `stab_motivic` (Asok–Bachmann–Hopkins 2.2.3, the
  definition of SH(k) and Σ^∞) and `underlying_c2_unstable` (Dugger–Isaksen §1.2, the spheres S^{p,q}); the indexing on
  spheres is the atlas's step, as on `fixed_points_c2_unstable`. The rest of that proposal was already in.
- Follow-up literature for `pi1_s1_gm_open` (π₁ of S¹ ∧ G_m^{∧i}, i > 2): reference `WendtWittich2026` (Wendt–Wittich,
  *Algebraic knots and their universal K^MW_2-coverings*, 2026), cited on the family, and the Dissent entry
  `morel_remark_5_42_degree_one_hurewicz` (kind unclear): Morel's Remark 5.42 states an epimorphism onto K^MW_i that the
  general degree-1 Hurewicz theorem is not known to give. The atlas keeps Morel's epimorphism meanwhile; nothing for
  i > 2 was found.
- Schmidt–Strunk, *Stable A¹-connectivity over Dedekind schemes* (Ann. K-Theory 3, 2018; read as arXiv v3): the
  reference note `SchmidtStrunk2018` now says what was read (Definition 4.11 to Theorem 4.16) and why it does not cover
  Spec ℤ (finite residue fields). The Spec ℤ cells were settled otherwise meanwhile; the TODO item on their
  follow-up literature leaves.
- Note `beyond_c2_a_torsion_period` (kind beyond, unverified, Konrad's yes): outside the cone the $a$-torsion of
  $\pi^{C_2}_{s,w}$ is periodic in $w$, by the atlas's reading with period $2^{\gamma(s+1)}$, the minimal periods of
  Iriye's table for $s\leq6$; the period Behrens–Shah print is too small (erratum `behrens_shah_thm_7_4_period`).
- Oka–Toda, *Non-triviality of an element in the stable homotopy groups of spheres* (Hiroshima Math. J. 5, 1975):
  reference `OkaToda1975`, cited on the note `thomas_zahler_gamma_1` (Main Theorem and Corollary 1, p. 115). Their
  introduction settles the history the note left open: the paper was meant to prove $\gamma_1=0$, and Oka and Toda
  concluded the opposite, so Toda's 1971 announcement is withdrawn.
- Oka, *A new family in the stable homotopy groups of spheres* (Hiroshima Math. J. 5, 1975), Part I of `Oka1976`:
  reference `Oka1975`, Theorem A (p. 87) cited on the note `oka_rho_family`, which now also names the elements
  $\rho_{t,r}$ of order $p$ ($p\geq5$, $t\geq1$, $r=1,\dots,p-1$) in the stems $(tp^2+(t-1)p+r)q-2$, ending in
  $\beta_{tp}$; from stem 206 at $p=5$ on, beyond the window.
- Oka, *Realizing some cyclic $BP_*$-modules and applications to stable homotopy of spheres* (Hiroshima Math. J. 7,
  1977): reference `Oka1977` and the beyond note `oka_order_p2_families` (Theorems 5.3–5.5): for $p\geq5$ summands
  $\mathbb{Z}/p^2$ generated by $\beta_{sp^2/(p,2)}$ in even stems (from 2358 at $p=5$), summands $\mathbb{Z}/p$
  generated by $\beta_{sp^2/(j)}$, and elements $\phi_{sp^n}$ of order $p^2$ in odd stems (from $\phi_1$ in stem 237
  at $p=5$).
- Mahowald, *The image of J in the EHP sequence* (Ann. of Math. 116, 1982): the reference note `Mahowald1982` now
  says what the author's correction (Ann. of Math. 120, 1984, 399–400, read) changes: none of the theorems the atlas
  cites; Theorem 8.4, printed garbled, is restated there (the sphere of origin of the image-of-J generators in stems
  $j\geq15$). The note names the restated theorem; it is not entered as an item.
- The motivic stable grid's window grows from weight $w\leq6$ to $w\leq18$ (Konrad: "widening the window is fine"), so
  that Andrews's six $w_1$-periodic families over $\mathbb{C}$ (2-completed; Theorem 3.12 of `Andrews2018`) enter as
  families with cells: `andrews_w1_periodic_nu_c`, `andrews_w1_periodic_nu2_c`, `andrews_w1_periodic_nu3_c` (from
  $n=1$), `andrews_w1_periodic_eta2_eta4_c`, `andrews_w1_periodic_sigmabar_c`, `andrews_w1_periodic_sigmabar_nu_c` (from
  $n=0$), each "nonzero". The beyond note `andrews_w1_periodic_families` leaves. The wider window adds 792 grid cells
  and 21 open cells (15 from families already in the data, 6 from the new ones).
- Hopkins–Mahowald 1998, Corollary 11.2 (Konrad: "They should go under Dissent"): two resolved misprints of the table,
  `hm_1998_cor_11_2_stem_40` ("$2\bar\kappa$" under stem 40, meant $2\bar\kappa^2$) and `hm_1998_cor_11_2_stem_42`
  ("$\eta^2\kappa^2$" under stem 42, meant $\eta^2\bar\kappa^2$). Neither changes an atlas value.
- Toda 1960, Theorem 2, one family per prime (Konrad: "Yes, one per prime"): `toda_1960_alpha_p3`, `toda_1960_alpha_p5`,
  …, `toda_1960_alpha_p37`, eleven families, each "contains $\mathbb{Z}/p$" in $\pi_{n+k}(S^n)$, $k=2j(p-1)-1$,
  $n\geq3$, for the odd primes whose first stem $2p-3$ lies in the classical unstable window; they replace
  `toda_1960_alpha_contains_z3` and `toda_1960_alpha_contains_z15`. A cell reached by several primes keeps every bound
  (the drawer lists them); no open cell is added. Lean stubs regenerated.
- Burklund–Isaksen–Xu, *Classical stable homotopy groups of spheres via F2-synthetic methods* (arXiv 2408.00987v1),
  §1.2: the Dissent entry `iwx_2023_stems_70_71` (kind error, open): the values of $\pi^s_{70}$ and $\pi^s_{71}$ in
  Isaksen–Wang–Xu's IHÉS table are incorrect, its authors write, because $d_5(h_1p_1)$ is non-zero; their corrected
  2-primary $v_1$-torsion rests on announced machine computations. The entries `classical_stable_pi_70_iwx` and
  `classical_stable_pi_71_iwx`, which already cited both papers, stay open.
- Gray–Theriault, *An elementary construction of Anick's fibration* (Geom. Topol. 14, 2010; read as arXiv v1):
  reference `GrayTheriault2010`, Theorem 1.1(a) cited on the note `odd_primary_exponents_p_gt_3` in one sentence:
  Cohen–Moore–Neisendorfer's map $\Omega^2S^{2n+1}\to S^{2n-1}$ is the first map of Anick's fibration, which Gray and
  Theriault build for every odd prime (Anick: $p\geq5$).
- Kervaire, *A manifold which does not admit any differentiable structure* (Comment. Math. Helv. 34, 1960): reference
  `Kervaire1960CMH`, Lemma 5.1 cited on the table `toda_stable_stems` (rows 9 and 10, a confirmation): for $n\geq12$
  composition with $\eta$ maps $\pi_{n+9}(S^n)$ onto the 2-component $\mathbb{Z}/2$ of $\pi_{n+10}(S^n)$, as Toda's
  generator $\eta\circ\mu$ says. No value changes.

## 2026-12-07 — Out of staging: search engines and agents welcome; a guard for pull requests

- Konrad: the site leaves staging before the repository is public. `STAGING=0`: no `noindex`, no "do not cite yet"
  banner; `robots.txt` lets every robot in, except on `/api/` and `/mod/`, and names the sitemap; the server stops
  sending `X-Robots-Tag: noindex` (`spheres_noindex: false`, server repo). New `/llms.txt` (llmstxt.org) points
  programs and agents at `/data/cells.json`, the per-atlas cell files and `atlas.json`.
- The imprint data (author, contact, postal address) moved out of the tracked `site/site.env` into the gitignored
  `site/site.local.env`, with `site/site.local.env.example` beside it; the build stops without it. On the server the
  role writes `/etc/spheres/site.local.env`, which `site/build-server.sh` passes on; CI builds with the example.
- Pull requests: what one adds is licensed like the form (CC0 1.0 data, MIT code), as `CONTRIBUTING.md` says
  (Konrad). New CI step for pull requests, `scripts/check_levels.py`: it fails when an item's `verification.level`
  rises against the base branch, since `citation_checked` is set only by the atlas's own commits.
- Decided with it: `v1.0.0` includes the write path; Konrad is the only moderator for now.

## 2026-12-07 — "Proved in the literature", and Lean statements that open from their link

- Konrad, on /maps/: a map rule said "proved" beside a Lean link whose statement was `sorry`. The status badge now
  reads "proved in the literature" (site-wide, also in the drawer), and the Lean link on /maps/ says how far Lean is
  ("not proved yet"). A link to a collapsed statement on /lean/ opens it (every page), and the map-rule statements
  there have their title as text in the summary, with the link inside, so a click on the summary opens it.

## 2026-12-07 — The bound `nonzero` for open values

- Konrad: open values whose only knowledge was "nonzero" in a note now say so in a field, `bounds: {nonzero: true}`
  (SPEC §2.3.1). Ten items carry it: Ivanov–Mikhailov–Wu ($\pi_i(S^2)$, $\pi_i(S^3)$), Mahowald's image of $J$, the
  stems 70, 125 and 126, and Quigley's five motivic $v_1$-periodic families. **E094** catches such a value where
  another value or a vanishing rule says 0. The drawer reads the field instead of searching the note for "nonzero".
  In Lean the bound is `Nontrivial G`: the five classical ones are stated, so one classical item is left without a
  statement (`adams_image_of_j_summand`, `adams_m`).

## 2026-12-07 — Lean: localized classical values, bounds and the last rules are stated

- Konrad ("Start on them", on the 97 classical items without a Lean statement): 91 of them are stated now, all on
  mathlib and TauCeti, none on a placeholder (SPEC §5.7). A classical value completed at $p$ is a statement about
  `TensorProduct ℤ G ℤ_[p]` (the groups of spheres are finitely generated, so this is the $p$-completion), a
  rationalized one about `TensorProduct ℤ G ℚ`; the localized tables alone give about 1300 cells. An open value
  with bounds states them: `contains A` as an injection $A\to G$, `surjects_onto A` as a surjection $G\to A$.
  Selick's exponent rule and the Hopf splitting of $\pi_i(S^4)$, $\pi_i(S^8)$ have statements; `is_prime` is
  `Nat.Prime`. `Core.lean` has `Fact (Nat.Prime p)` for $p=5,\dots,19$. 2127 statements in all (was 741), 31
  proved; 84 items without one, 6 of them classical (five "nonzero" bounds in words only, one order given by
  `adams_m`). Localized items of the other atlases stay unstated: their groups are not known to be finitely
  generated.

## 2026-12-07 — Lean: map rules into a placeholder atlas count for that atlas

- Konrad: a map rule counts for the atlas it starts from, or for its target when only the target needs placeholders.
  The ℓ-completion rule `bousfield_kan_completion` is now an étale statement, and the classical atlases have no
  statement on a placeholder: 458 on mathlib and TauCeti, 97 items still without a statement.

## 2026-12-07 — Lean: negative stable stems are colimits, their vanishing a theorem

- Konrad: the adapter defined $\pi^s_k$ for $k<0$ as the zero group, so "$\pi^s_k=0$ for $k<0$" held by definition.
  `StableStem k` for $k<0$ is now the colimit of $\pi_{k+n}(S^n)$ under suspension, built like TauCeti's stable
  stems (`negStableStem`), and its vanishing is proved from the connectivity of spheres
  (`stableStem_subsingleton_of_neg`); `classical_stable_vanishing` is proved with it. The stabilization
  `stabClassical` is the colimit inclusion for $i<n$ too, no longer `0` by definition. 31 statements are proved.

## 2026-12-07 — Five 3-primary stable stems beyond Ravenel's table: 110, 114, 118, 122, 126

- New entries `classical_stable_pi_{110,114,118,122,126}_three_primary_beta_9_{8,7,6,5,4}` (Konrad's word): Belmont–Shimomura's
  Theorem 5.1 makes $\beta_{9/j}$, $j=4,\dots,8$, permanent cycles in Adams–Novikov filtration 2, so each of these
  3-primary stems contains a $\mathbb{Z}/3$; the groups stay open. New reference `BelmontShimomura2022`. The tables of
  Behrens–Hill–Hopkins–Mahowald, source of the 112 entry, list nothing at $p=3$ in these stems.

## 2026-12-07 — The atlas as a benchmark for autoformalization (proposal, nothing built)

- Max Völkel's idea, brought by Konrad: the atlas also as a benchmark for language models that write Lean proofs.
  About has a new section, "A benchmark for autoformalization", with the counts taken from the build
  (`{{lean_mathlib_only}}` is new beside `{{lean_statements}}` and `{{lean_proofs}}`; the smoke test checks it against
  `/lean/`). `research/llm-benchmark.md` has the proposal: what exists, what would be measured (cells per budget,
  which cells, new code per cell, tools), the rules (frozen releases, the axiom audit, changed statements,
  contamination, reporting), what would have to be built, and the open questions for Konrad.

## 2026-12-07 — Values may rest on a machine effort (`conditional_on` an effort)

- Konrad: build it. `conditional_on` now also names an effort (SPEC §13.27), so a value resting on the 2026
  resolution release can be entered as `conditional` on `resolution_lean_2026`. New check E093: while such an effort is
  neither in mathlib nor complete, what rests on it stays `unverified`. The item's page links the effort, and the
  effort's row on `/lean/` lists the items conditional on it. No value uses it yet.

## 2026-12-07 — leads pipeline: new papers, mathlib and TauCeti progress, weekly PRs (built, not live)

- `research/leads-pipeline.md`: a daily program without AI finds leads, a weekly run with Claude turns them into a
  reviewed PR. Nothing runs on the server yet; the role steps are prepared in the server repo, the secrets and the
  machine user are Konrad's (TODO M13).
- A, daily (`scripts/find_leads.py`, `scripts/leads/`): arXiv (math.AT, AG, KT, GT, CT, LO, cs.LO; one request every
  3 s), OpenAlex citations of the atlas's references, mathlib commits and pull requests, TauCeti tags against the pin;
  matched against curated keywords (`scripts/leads/config.yaml`), the references' authors, the formalization targets
  and efforts; scored, de-duplicated against earlier days and the atlas, written as schema-checked JSON Lines
  (`schema/leads.schema.json`). Contracts with `deal`; tests replay synthetic recorded answers. A live run on
  2026-12-07 gave 16 leads from 407 papers after tuning (classics like Hopf 1931 give no citation signal).
- B, C, weekly (`scripts/leads_pr.py`): triage and one draft per paper by Sonnet 5.5 from the arXiv PDF, levels
  clamped by code (`citation_checked` only with a read-log row at the item's own locator), contributions applied and
  validated strictly, Lean stubs and status numbers regenerated, a PR by a machine user; review by Opus 5.5 in JSON,
  approve only if every check passes. Every call books in the project's ledger ($5/day cap; estimate ≈ $3.50 a week).
  Dry run with a fake Claude and a fake GitHub.
- D, the gate (`.github/workflows/leads-gate.yml`, `scripts/leads_gate.py`): a bot PR merges only with allowed paths,
  ≤ 20 items, no removals, no `lean.statement`, human proofs untouched, `VERIFICATION.md` append-only and naming every
  newly checked item, the status numbers changed only in their block, and the label `leads-approved`.

## 2026-12-07 — The 2026 resolution release: recorded, nothing rests on it

- Konrad asked to record the release of 6 December 2026 on Bhatt's IAS pages: an unsigned Lean 4 project (about 4.5
  million lines, Lean v4.33.1 over a pinned Mathlib). It claims resolution of singularities over perfect and F-finite
  fields of characteristic $p$, over $\mathbb{Z}$ and over quasi-excellent bases with F-finite residue fields, and
  semistable reduction over every discrete valuation ring. New: reference `ResolutionLean2026`, machine effort
  `resolution_lean_2026` (`announced`, `unconfirmed`), and the "Beyond the atlas" note
  `beyond_char_p_inverted_and_resolution_2026` on the characteristic-$p$ cells that hold for $\mathbb{1}[1/p]$.
  Konrad's rule, mapped onto the schema in SPEC §13.27: what rests on the release is conditional and unverified until
  human-written preprints and an audit of the Lean exist. No value changes. No source derives a value of the atlas
  from the release, and the $[1/p]$ in those cells comes from Röndigs–Spitzweck–Østvær's compatible pairs and from
  Hopkins–Morel–Hoyois. Bachmann–Hopkins (2026) remove the Hopkins–Morel part without resolution.

## 2026-12-07 — The grid is a map: zoom and pan

- Konrad: the grids had "horrible UX", a table in a scroll box showing about five columns and ten rows at a time. The
  grid is now a map (`web/assets/gridmap.js`, after the map of assess; SPEC §13.28): drag to move, pinch or
  Ctrl + wheel to zoom, buttons "+", "−", "Whole grid" and "Start", keys on the focused map. Row and column numbers
  stay in rulers at the edges. Zoomed out, the cells become marks coloured by status, so the shape of an atlas shows.
  The map starts at the smallest spheres and stems; a linked or opened cell comes into view beside the drawer. The
  plain wheel still moves the grid and hands over to the page at its edge. Without JavaScript the grid scrolls as
  before; printing is unchanged. Still to do: drawing only the cells in view, and the plain table on its own page.

## 2026-12-07 — Beyond the atlas: the K(2)- and E(2)-local spheres; results out of scope are recorded

- New note `beyond_k2_local_sphere` (kind `beyond`): the chromatic tower and spectral sequence, Behrens's $\pi_*S_{E(2)}$
  at $p\geq5$ and Beaudry's $\alpha$-family in the $K(2)$-local sphere at $p=2$, read as lower bounds for the classical
  stable stems (cells 7, 23, 38); two new references (`Behrens2012SE2`, `Beaudry2017AlphaFamily`).
- The literature runbook says it now (Konrad: such results "might/will influence entries in our atlases"): a result
  outside every atlas that bears on cells is `action: note` and goes to a Beyond note, not dropped.

## 2026-12-07 — Four sources not yet seen; Konrad's part5 delivery read

- Konrad found no copy of four works; each is now a reference marked `not_seen` and listed on `/refs/` under
  "Sources not yet seen": Tangora's Aarhus 1970 extension questions (`Tangora1970Extensions`, now with the search
  recorded), May's 1964 thesis (`May1964Thesis`; its two published parts are read), Barratt–Jones–Mahowald 1983
  (`BarrattJonesMahowald1983`) and Abe 1940 (`Abe1940`). Later the same day a fifth: Liulevicius's Memoir of 1962
  (`Liulevicius1962Memoir`; its PNAS announcement is read).
- `morel_stable_zero_line` cites Ormsby 2026 (`Ormsby2026Pi0`, arXiv 2610.29065, Theorem 1.2) as a further source for
  $\pi_{0,0}(\mathbb{1}_k)\cong\mathrm{GW}(k)$: a proof by a Pontryagin–Thom map, without Morel's computation (infinite
  perfect fields of characteristic $\neq2$).
- The literature campaign read the 24 papers of Konrad's delivery of 2026-12-07 (Tangora 1970, Shimomura,
  L. Smith I, II, IV and Smith–Zahler, Thomas–Zahler, Iriye 1989, Hilton, Brouwer 1912, Hopf 1926/27, Freudenthal
  1935, Eilenberg 1940, J. H. C. Whitehead, Barratt–Hilton, Steenrod–Whitehead and others); no new value for the
  grids, the values they state agree with the atlas, except for J. H. C. Whitehead's below.
- Dissent `pontryagin_pi_5_s_3_zero` now has a third source: J. H. C. Whitehead's paper on Stiefel manifolds
  (Proc. LMS 1945, `WhiteheadJHC1945Stiefel`) takes $\pi_{n+2}(S^n)=0$ for all $n\geq3$ from Pontrjagin and prints it
  in Theorem 11; Paechter 1956 (`Paechter1956`) corrects that table. Both read on the page images.

## 2026-12-07 — UX review, second pass: per-cell Lean proofs, Completeness, Lean targets

- "Proved in Lean" is now shown per value, not per item. A value carries it when its own Lean statement is proved:
  a cell of a table by that cell's statement (27 cells of the Toda table, among them π₁(S¹), π₃(S²) and πₙ(Sⁿ) up
  to n = 8), any other value when every statement of its item is proved and the value is the item's own (not carried
  over or derived by an isomorphism). The grid marks it with ∎ after the status mark, the drawer says "proved in
  Lean" and links the cell's statement, and the legend and Conventions explain the mark.
- Completeness under the grid counts what the ℤ view shows. Cells with only a p-primary value or only a
  rationalized one are no longer counted "with a value" (on `/classical-unstable/` they had been counted among
  1363 cells "with a value"). The line names them separately and leaves out parts that are zero.
- `/lean/#targets` lists only targets that are still open. The proved ones (four cells of the Toda table,
  `pi_i_s1_vanishing`, `classical_vanishing`, `classical_hopf_iso`) move to a line under the table, since their
  reasons describe the state when they were chosen. A target on one cell of a table names that cell's statement,
  not the table's first. `/lean/targets.json` has `lean_proved` per target and per statement, the statement's
  `audit`, the cell, and lists the open targets first.
- Claims brought up to date. About's Lean row: statements and proofs against mathlib and TauCeti, and the count of
  proved statements instead of "every proof is still sorry"; votes are readers' signals, not a review step. Dissent
  says "not checked by a second reader" where it said "not expert reviewed", a level retired today. The efforts on
  `/lean/` no longer speak in the first person ("not checked by me", "my guess"). A wild guess never contradicts a
  proved p-primary part of its own cell: π₂₆(S²), whose 2-primary part is ℤ/4, is no longer guessed (ℤ/2)²; where
  nothing fits, the guess is the known p-primary parts alone.
- Classical pages speak classical. Item pages show the level badge (sheaf or sections) only in atlases that have both
  levels; the Techniques filter lists only techniques the atlas's values use (no 𝔸¹ techniques on
  `/classical-unstable/`). π^s₋₁ = 0 has a classical source, the new rule `classical_stable_vanishing` (π^s_k = 0
  for k < 0, from Hatcher's Corollary 4.9, citation checked), instead of only Levine's motivic transport.
- The grid starts at its start cell: π₁(S¹) on `/classical-unstable/`, π_{p,q}(S^{p,q}) of the sphere shown on a
  motivic or C₂ sphere page, stem 0 on the stable pages (it opened at n = 35…26). `/open/` lists open problems
  first, then the partly solved, then the settled ones. The Lean section of an item with one statement no longer
  says "Proof: proved" above "✓ proved". Fourteen titles had mathematics outside `$…$` and showed raw TeX
  ("π_{n+3}(S^n) ≅ Z/24"); they are typeset now, and the validator warns about such a title (W092). ≠ comes from
  KaTeX's font everywhere (several system fonts drew it as "=/"). `/contribute/` has a section "A proof in Lean":
  as a pull request that replaces the `sorry`, or proved elsewhere and named like any source.
- Three new notes, read at their locators: "E8 and 240" (the 240 of $c_4 = E_4$ and the order 240 of
  π^s₇, both from Bernoulli numbers through the e-invariant; Hopkins' ICM 2002 address), "K₃(ℤ) ≅ ℤ/48" (twice
  π^s₃, Lee–Szczarba as cited by Kolderup–Röndigs–Østvær, Hesselholt's generator) and "tmf and 24" (π₃ tmf ≅ ℤ/24
  and the 24 in front of Δ, Borcherds' theorem). A note's heading shows a year only when it is a date of discovery
  (`discovered` or an original source), so an exposition's year no longer stands there ("the K3 surface 2012").
- A concept map of the atlases and the maps between them, drawn from the data at build time: unstable atlases above,
  stable below, stabilization between them, realizations from the motivic column, ℓ-completion to étale, inverting
  η. Each box links its atlas and counts its cells with a value, each label links the map on `/maps/`. It stands at
  the top of `/maps/` and under "The atlases" on the home page, and as a standalone file `/assets/atlas-map.svg`
  with its own colours, for use elsewhere. The preview image of `/maps/` (og:image) shows it too, without the cell
  counts, so that it goes out of date only when an atlas or a map changes.
- Phones (UX review N4): no page is wider than a 375 px screen any more. The form on `/contribute/` no longer takes
  the width of its longest option; long identifiers and paths in `code` break; display math scrolls in its own box;
  a formula written as plain HTML may break after a relation or a binary operator, as KaTeX's own inline math does
  (grid cells stay on one line) or a comma, and a long list in braces rendered by KaTeX also after its spaced commas;
  any other long word in running text breaks too. Before, `/contribute/` was 537 px wide, `/open/` 554, `/notes/`
  470, item pages up to 570. A scan of all 424 pages at 375 px found none wider; a smoke test checks eight of them.
  A badge's tooltip no longer turns an entry id in its note into subscripts ("classicalₛtableₚi₅1…").

## 2026-12-07 — Lean: companions on TauCeti's definitions; Stacks not adopted

- Konrad: the motivic values get placeholder-free "companions". `lean/AtlasOfSpheres/Companions.lean` proves, on
  TauCeti's definitions, GW(ℝ) ≅ ℤ² (by the numbers of positive and negative squares), W(ℝ) ≅ ℤ, W(ℂ) ≅ ℤ/2 and
  K₂ᴹ(𝔽_q) = 0 (Kₙᴹ for all n ≥ 2), all with Lean's standard axioms only. Each names the items it backs
  (`motivic_stable_pi_0_0_r`, Morel's zero line, the η-periodic stem 0, `or_eta_periodic_witt`); the item pages show
  it under the statements, `/lean/#companions` lists them, and the audit checks them (SPEC §5.6). No statement's
  proof status changes.
- Axiom's formalized Stacks project is not a dependency: it would bring a third mathlib pin, it has no tags or cache,
  and TauCeti has every field-level notion the placeholders could use (`research/lean-stacks-comparison.md`). The
  site and `Core.lean` now say "what mathlib and TauCeti are missing", and each placeholder names the TauCeti part
  that exists.

## 2026-12-07 — Dissent: the open questions of the old review packet

- The review packet and the decision list of 2026-12-06 predate "no expert review" and "Didn't understand"; their
  mathematical questions were checked on the page. Two stay unclear and enter Dissent as "Didn't understand": what
  "an isomorphism if $j\geq d-3$" means in Asok–Bachmann–Hopkins' Theorem 7.2.1
  (`abh_2023_thm_7_2_1_isomorphism_clause`), and that their Theorem 7.2.2(3) is stated for $d\geq2$ but proved from
  Theorem 7.2.1, which needs $d\geq4$ (`abh_2023_thm_7_2_2_part_3_small_d`; the cells at $d=2$ keep their values,
  marked). Bredon's 1967 announcement prints the kernel at $\pi^{C_2}_{8,8}$ as $Z_{16}$ where Araki–Iriye prove
  $(\mathbb{Z}/2)^4$: a resolved disagreement (`bredon_1967_kernel_at_8_8`). The base fields of Morel's Hopf map
  results, Morel's line and the $\eta$-periodic stems were found covered by their sources.

## 2026-12-07 — Dissent: Pontrjagin's $\pi_5(S^3)=0$ in two papers of G. W. Whitehead

- Konrad: put it into Dissent. G. W. Whitehead's papers on the orthogonal groups (1942) and on products in homotopy
  groups (1946) both use $\pi_5(S^3)=0$, citing Pontrjagin's 1938 notes; it is $\mathbb{Z}/2$ (Serre, Toda). Recorded as
  a resolved error (`pontryagin_pi_5_s_3_zero`), with the two papers as new references (read on OCR copies of Ranicki's
  scans, the passages on the page images). Found by the literature campaign's reading of cited classics.

## 2026-12-07 — Toda's 2003 3-primary tables; classical unstable window to stem 73

- Konrad: the window of the classical unstable atlas widens from stem 42 to stem 73, and Toda's 2003 report
  (`Toda2003`, an unrefereed university report) enters as two tables of 3-primary components of odd spheres: table 5.6,
  stems 43–55 (220 cells), and table 6.5, stems 56–73 (164 cells), the latter only in the stems $k\equiv0,1\bmod4$, where
  its groups "mod A" are the groups themselves (A, the unstable alpha families, vanishes there). Rows 76 and 77, "not yet
  fixed" by Toda, and the rows $k\equiv2,3\bmod4$ (quotients) are not entered.
- Part III's 3-primary table (`toda_1968_3_primary_stems_33_42`) gains its two missing cells, $(3,40)$ and $(15,42)$,
  from table 5.6; rows $k\leq42$ of table 5.6 agree with the atlas at 427 cells.
- The open disagreement on $\pi_{35}(S^5)$ and $\pi_{35}(S^3)$ (Toda's Parts I and II) gains Toda 2003 as a source: it
  sides with Part I. Still open; the atlas's values there are unchanged.
- Seven cells where Toda's table and his theorems disagree are left out and recorded under "Didn't understand":
  $(9,45)$; $(7,64)$ and $(9,64)$; $(23,72)$, $(25,72)$, $(31,72)$, $(23,73)$.

## 2026-12-07 — Dissent: "Didn't understand"

- Konrad: what needs a real expert is recorded "completely in the atlas", under Dissent, in a category "didn't
  understand". New erratum kind `unclear` (SPEC §13.14), shown on `/dissent/` as "Didn't understand" after the
  disagreements: a passage the atlas could not settle by reading it on the page, with what is unclear, the possible
  readings and what the atlas enters meanwhile; open until an expert or a later source settles it.
- The literature campaign's `needs_konrad` papers now go to a verifier, who reads the flagged statement on the page
  image; what stays unclear becomes such an entry (`research/literature/README.md`).
- First entries, each read on the page by a verifier: Asok–Fasel's Corollary 6 ($j\leq3$ or $j\geq-3$?),
  Asok–Bachmann–Hopkins' Theorem 7.2.2(1) (the range "$d\geq0$"), part ii) of the Appendix of Toda 1956 (neither reading
  of its subscripts fits the later tables), and Ormsby's "copy" of $\pi_\star H\mathbb{Z}_2$ over $p$-adic fields
  (quotient or subgroup?). New references `Toda1956` and `Ormsby2010Thesis`.

## 2026-12-07 — Lean sections show the proofs, and which cells are proved

- Konrad opened `toda_unstable_table#n1_i1` (π₁(S¹) ≅ ℤ) and saw `by …`: the cell was proved, but the site printed
  every proof as an ellipsis. Now each statement shows its proof as the Lean file holds it (`exact spherePi_one_one`)
  and above it "✓ proved" with the axioms of the audit, or "not proved yet" over `sorry`. A table's Lean column says
  "✓ proved" or "not proved yet" per cell instead of "statement"; the list's summary counts the proved ones.
- Below the statements, the definitions and lemmas of `lean/AtlasOfSpheres/TauCeti.lean` that they use (what
  `SpherePi` is, what `spherePi_one_one` rests on in TauCeti), their names linked from the statements.
  `lean_report.py` cuts that file into its declarations (`adapter_decls`); `build/lean.json` carries each statement's
  proof text, axioms and uses. SPEC §5.5 says so.

## 2026-12-07 — Pull requests beside the form, prepared for the public repository (not switched on)

- Konrad's idea: once the repository is public, contributions also come as pull requests, for data and code, under
  the same rules as the form (a source with its locator, `unverified` until the statement has been read at its locator,
  the checks green). `research/going-public.md`: the recommendation, an audit
  before going public (secrets and paths in the history, private files, licences, README, GitHub settings, Zenodo)
  and the ordered checklist with the steps that are Konrad's.
- `CONTRIBUTING.md`, pull-request and issue templates (data, site or code), `CODEOWNERS`; the README has a
  "Contributing" section.
- `PUBLIC_REPO` in `site/site.env`, empty while the repository is private: then no page links it. Set, `/contribute/`
  gets a section "As a pull request" (with the write path off too, and "Contribute" stays in the menu) and About a
  paragraph. The browser tests build a second tree with it set.

## 2026-12-07 — No expert review: the last step is a Lean proof

- Konrad: there is no expert-review step. `expert_reviewed` is retired from the schema, the cells schema, the code
  and the moderation texts (no item ever had it); the levels are `unverified` and `citation_checked`. Above them the
  site marks an item **proved in Lean** when the proof audit finds every Lean statement of it proved on mathlib and
  TauCeti with the standard axioms only (3 items so far: `classical_vanishing`, `classical_hopf_iso`,
  `pi_i_s1_vanishing`): a badge on item pages, "; proved in Lean" in a cell's Verification row, the count in each
  atlas's Reliability box and on About. CLAUDE.md, SPEC §2.2, `docs/VERIFICATION.md`, `/conventions/` and the plan
  say so; the TODO's two review items for Konrad are gone.

## 2026-12-07 — Lean on TauCeti: the classical spheres are real, 30 statements proved

- Konrad: the Lean track depends on TauCeti (`github.com/TauCetiProject/TauCeti`, Apache-2.0), pinned to the nightly
  tag `main-2026-12-06`; Lean `v4.37.0-rc1` and mathlib follow TauCeti's pin. SPEC §5.4 loosened from "a mathlib
  release tag" to a TauCeti nightly, moved by hand. TauCeti is built from source (its olean fetcher runs unpinned
  remote code); CI caches its build keyed on the manifest and the toolchain. Assessment:
  `research/archive/lean-tauceti-comparison.md`.
- `lean/AtlasOfSpheres/TauCeti.lean` (non-generated): `Sphere`, `SpherePi` (base point now TauCeti's north pole),
  `StableStem` as TauCeti's colimit of the $\pi_{k+j+2}(S^{j+2})$, and `stabClassical`, the real stabilization. The
  placeholders `axiom StableStem`, `StableStem.group` and `AtlasMap "stab_classical"` are gone: the 84 classical stable
  values and the three Freudenthal map rules are stated without placeholders (457 of 740 statements now need none).
- 30 statements proved with TauCeti's theorems, the audit finding only the three standard axioms: the rules
  `classical_vanishing` and `classical_hopf_iso`, the family `pi_i_s1_vanishing`, and 27 cells of Toda's table
  ($\pi_i(S^n)=0$ for $i<n$, $\pi_n(S^n)\cong\mathbb{Z}$, the circle row, $\pi_3(S^2)\cong\mathbb{Z}$). `/lean/` says so.
- The efforts `tauceti_*` point at the pinned tag and name the declarations used.

## 2026-12-07 — "Download raw data [JSON]" and "Download PDF" on every page

- Konrad: each page ends with two buttons. *Download raw data [JSON]* gives the page's own file under `/data/`
  (`/data/motivic-unstable/s/3-2.json` for $S^{3,2}$, `/data/refs.json` for the references, an item page's item with the
  values that rest on it; 410 files, schema `/data/page.schema.json`); text pages have none. *Download PDF* opens the
  browser's print dialog ("Save as PDF"), Konrad's choice over prebuilt PDF files: always current, nothing to store.
- The print layout printed the grids empty (their cells are buttons, and buttons were hidden on paper) and cut wide
  grids at the right edge: cells now print as text, a wide grid is scaled to the paper's width, and a line at the end
  names the page's address, release and commit (SPEC §13.26).
- Each page's head names the same file, `<link rel="alternate" type="application/json">`, for programs and agents
  that read the HTML. Konrad decided against an MCP server and an agent write path (`research/archive/data-api.md`).

## 2026-12-07 — the cells as data: `/data/`

- Konrad: a `/data/` folder with one file of every cell and one per atlas (`/data/cells.json`,
  `/data/motivic-unstable-cells.json`, …), the static answer to "should we serve the data via an API"
  (`research/archive/data-api.md`). `atlas.json` holds the items; these files hold the values after expansion, rules and
  transport, as the grids show them, with sources and locators, status and verification, localization, and each cell's
  address. 6,058 cells and 13,431 values; 19.9 MB, about 0.65 MB gzipped. Schema `/data/cells.schema.json`
  (`format_version` 1), a page `/data/` with an example, "Data" in the footer (SPEC §13.26). Live the same day; the
  server sends `Access-Control-Allow-Origin: *` on every `.json` outside `/api` and `/mod`, so notebooks and other
  sites can read the files (server repo, role `spheres`).

## 2026-12-07 — wild guesses in the drawer, not over the grid

- Konrad: the hover-only "Wild guesses" button of the console is gone. The drawer of a cell without a known value ends,
  after "All values here" and "Known", with a row *Wild guess*: the guess, the die ⚂ and its reason, "not
  mathematics", in the muted look of `/open/` (SPEC §6.3). Display only: no statement, no data.
- Konrad: a cell listed on `/open/` links from its drawer to its own row there (*Open problems*; rows have anchors
  `#cell-<atlas>-<cell>`). The drawer's Lean link of a map rule went to `/maps/#rule-…#lean`; it now goes to the
  statement on `/lean/`.

## 2026-12-07 — sixteen papers from the literature campaign's verifier

Konrad: "Include as suggested". One commit per paper, each read on the rendered pages, logged in `docs/VERIFICATION.md`:

- New values and rules: Ormsby–Østvær ($\pi_{1,0}$ in characteristic 2, 2- and 3-complete versions, rational vanishing
  over non-real fields); Ormsby 2011 (a `surjects_onto` bound over $p$-adic fields, residue characteristic odd);
  Asok–Fasel (two KO-degree families, $-3\leq j\leq3$); Asok–Bachmann–Hopkins Thm 7.2.1 (the first stem of
  $\mathbb{A}^d\smallsetminus0$ below $d-3$ contains $K^M/24$); Heller–Ormsby 2017 (six map rules on $C_2$ stable
  realization at $p=3,5,7$); Wickelgren–Williams (two complex realization rules on Morel's line).
- Errata: Toda's Part I and Part II disagree at two 3-primary cells (open Dissent entry; the atlas keeps Part II);
  Cohen 1966's stem 57 joins the resolved erratum (Ravenel Table A3.4); Behrens–Shah Thm 7.4's period is too small for
  $s\leq3$ (resolved by Iriye's table).
- Sources and notes: Serre 1953 (Cor. 1 on the Hopf splitting; a note on odd primes), Bachmann 2018 and Behrens–Shah
  on real realization, Asok–Wickelgren–Williams Thm 4.4.1 in the EHP technique, Bachmann 2022 and Bachmann–Hopkins on
  the note about characteristic $p$, Bachmann's Dedekind paper as a note on $\mathbb{Z}[1/2]$.
- Problems: Hill–Hopkins–Ravenel as the 2009 step of the Kervaire invariant problem; Minami's new doomsday conjecture
  (Li–Shi–Wang–Xu, Burklund–Xu) as a new open problem.

## 2026-12-06 (late) — map sources, two Isaksen–Wang–Xu tables, "≠ 0" across the Hopf fibration

- Five of the seven maps that named no source, or an unread one, now cite one read at a locator (log in
  `docs/VERIFICATION.md`): real realization (Asok–Fasel–Williams p. 14), complex and real realization of the stable stems
  and the underlying map (Heller–Ormsby 2014, Prop. 4.8, 4.13, Lemma 4.14), fixed points on the unstable side (May
  1996, I (2.2)). Motivic stabilization and the unstable underlying map are still definitions without one.
- The 2020 survey and the 2023 paper of Isaksen–Wang–Xu compared row by row: they differ in stems 40, 70, 71 and
  82–87. Two open Dissent entries: stem 40 (order $2^6$ in the survey, which the atlas follows, against $2^7$ in the
  paper, Ravenel and Kochman) and stem 85 (the paper adds a fourth alternative, now listed in the cell).
- An open "?" with bounds keeps them across an isomorphism rule: π₄(S³) and π₆(S³) no longer list a bare "?" from the
  Hopf fibration beside their values, but "≠ 0", Ivanov–Mikhailov–Wu's bound.
- A localized zero is not a second line under an open cell (π^s₁₂₆ showed "∧₅ 0" under "?"); the drawer still lists it.

## 2026-12-06 — sources not yet seen; tables that wrap; Strickland's Toda.m cross-checked; pages of sane size; cite a cell

- From the UX review (LMFDB editors, Pieter Belmans; SPEC §13.25): every cell's drawer has "Cite this cell", a
  plain-text citation and a BibTeX `@misc` with the cell (π_{6,4}(S^{3,2}) over ℂ, motivic unstable), its stable
  address, release, commit and the reader's access date, with copy buttons. Item pages and About (the atlas as a whole)
  use the same `@misc`, from one module (`web/assets/cite.js`); author, title and a future DOI come from
  `CITATION.cff`.
- `atlas.json` starts with `release`, `commit` and `built` (the commit date, so builds stay reproducible); the schema
  allows them. Item pages print their id; `/tables/` and the rows of a table page print theirs.
- Each atlas page has a box "About these values" under the grid: Source (the tables and the range each covers, the
  works cited), Reliability (verification levels of the atlas's results, and that all checks so far are Claude's) and
  Completeness (cells with a value, partial, open, nothing catalogued, for the base shown), all computed from the data.
  The coverage sentence moved there from the grid caption.
- Dissent (Konrad): each open entry has a "Resolve this" button to the contribution form, prefilled with the entry
  (a moderator amends it by its id) and its first cell, so that an author or an expert can settle it in a few words.
  The two open entries that rest on the atlas's own argument (Yiğit 2021; Asok–Wickelgren–Williams Conj. 5.2.10) say
  "Argument drafted by Claude, not expert reviewed". About shows the large logo.
- Pages of sane size (M10, SPEC §13.23): `/` from 20.0 MB of HTML to 0.9 MB (gzip 463 kB to 69 kB, plus 184 kB for
  its grid's data, which `/classical-unstable/` shares and the browser keeps), `/motivic-stable/` from 17.1 to 0.6 MB,
  `dist/` from 416 to 65 MB; no page above 2 MB (were 131), and the build fails on one. Simple formulas (12,422 of
  12,774) are plain HTML in KaTeX's fonts, checked against KaTeX's own reading of each; the grid's data and the
  console's previews are modules with hashed names beside app.js. The static table for readers without JavaScript
  stays, each value also as plain text. The preview images are redrawn (a pixel here and there).
- Values read as what they are (UX review, SPEC §13.24). In the ℤ view a cell with only a $p$-primary or rationalized
  value is muted with its mark before it (π₃₃(S⁸): "∧₃ 0"), and its drawer says "not catalogued integrally". A value
  that needs more of the base than the base gives carries † and names it in the drawer's Base row (π_{6,4}(S^{3,2}) =
  ℤ/3 under "perfect field k, with char k ≠ 2, k nonreal"). Groups are shown with equal summands merged and ordered
  by prime ((ℤ/2)³⊕(ℤ/2)² is (ℤ/2)⁵ in stem 33), and a bare cell symbol as the value of its cell: motivic stable over
  ℂ in weight 0 shows ℤ/24 at k = 3, not π^s_3; the drawer keeps the source's writing ("As printed") and names the
  cell read. Localized values along links say "⊗ℚ:" or "∧₂:" instead of "="; the localization's note is typeset; the
  classical atlases say "zero", not "zero sheaf"; a wild guess has the word "guess" in its cell. Display only: no
  value or verification changed.
- From a UX review with twelve personas and an SEO audit: the badges and the drawer say who set a verification
  level ("citation checked by Claude": so far all 262 checks; About counts them, none is expert reviewed yet); the
  home page says so too, with a "New here?" line to the stem-0 and Hopf notes. A value with an unknown part
  (π^s_n.? over fields of characteristic 0) now ranks after a complete one: over ℂ weight 0 shows π^s_n, over a field
  of characteristic 0 π_{0,0} shows GW(k). Bounds that only say "nonzero" read "≠ 0, bound only" instead of "? —
  open". Every page has a breadcrumb trail as structured data; long titles drop the site's name; Lean docstrings no
  longer say "Missing mathlib notions: none" above placeholders; `/lean/` links the axiom audit, says where the Lean
  sources are, names the problem among its targets and drops the empty Difficulty column; the efforts' notes lose
  their first-person research voice; plain-text labels keep ⊗, ⊕, →, ≡ and Greek letters (\beta was read as \b+η);
  long legend lines no longer widen the atlas pages; print styles; the ζ note says that −1/12 is the regularized value.
  The larger findings are in TODO (M13).
- Notes on the lowest stems (Konrad): "Stem 0 — degree, winding number, orientation" (classical stable stem 0 and
  $\pi_1(S^1)$), "Stem 1 — the rotation a spin structure sees" (its own note: the Arf note had no words left), and
  "$\pi_3(S^2)$ — the Hopf invariant, a linking number" (unverified: Hopf 1931 not yet read). An unstable cell's drawer
  also shows the notes of the stem that a proved, unlocalized suspension isomorphism sends it to, labelled "via
  suspension" (never the other way: a note about an unstable sphere says nothing about the stem).
- Lean placeholders over commutative rings, not only fields: the items over $\operatorname{Spec}\mathbb{Z}$ and
  $\mathbb{Z}_{(p)}$ get Lean statements (738, were 731).
- A logo (Konrad's idea): Sisyphus pushing a wireframe sphere up a staircase from old to new (leather tomes, cloth
  books, a stack of tablets on top), drawn by `scripts/logo.py` in three sizes (`logo.svg`, `logo-mark.svg` without the figure, `favicon.svg`); the mark stands in the header.
- Preview images for every page (`og:image`, 1200×630, `twitter:card`): each atlas's pages show a corner of its grid at
  low indices as the site draws it, each main section a card with its heading, the rest a default card. `web/og.mjs`
  draws them with Playwright from the built site; they are committed in `web/assets/og/` (the server has no
  browser), and `check.sh` fails when a card would show something else (`node web/og.mjs --check`).
- Write path decisions (Konrad, M12): abuse limits as they are; `spheres.db` is backed up (restic, at most six
  months; the privacy page says so in a new section "Backups"); splitting the site build from the deploy key comes later.
- The resolver ranks an open item that gives only "?" (with bounds or without) after every candidate with a value:
  $\pi_{25}(S^2)$ showed "?" from the Ivanov–Mikhailov–Wu bound beside $\pi_{25}(S^3)=\mathbb{Z}/210$, which the Hopf
  isomorphism carries across (Konrad). It was the only cell this changed.
- Over $\operatorname{Spec}\mathbb{Z}$ (Konrad): $\mathbb{A}^2\smallsetminus0$ is $\mathbb{A}^1$-connected (Antieau–Elmanto,
  after Morel–Voevodsky), so `spec_z_pi_2_2_of_s_3_2` is proved; the base notes Bouis–Kundu's shifted unstable
  connectivity over any qcqs base (2025); the degree $[\mathbb{A}^2\smallsetminus0,\mathbb{A}^2\smallsetminus0]$ stays open,
  its note naming the stable $\pi_{0,0}(\mathbb{1}_{\mathbb{Z}})\cong\mathrm{GW}(\mathbb{Z})$ (Röndigs 2026).
- First release tag `v0.1.0`, a preview on the staging site (Konrad: tags `vMAJOR.MINOR.PATCH`, start at 0.1.0;
  `v1.0.0` is the first public release). New order of work: the data (now M13) before going public (now M14), so
  that the project can pause after publication. `CITATION.cff` with version, ORCID, affiliation and website; the
  about page and the README link konradvoelkel.com; the README acknowledges Claude.
- Votes (M12 design, Konrad): no "I want this" vote, and votes change nothing. A doubt is counted and listed only
  once a moderator has shown it in `/mod/doubts` (or discarded it as spam); a changed reason waits again.
  Confirmations count at once. Column `votes.shown`, migrated on start.
- The about page states the size of the atlas (from the build's own counts) and roughly how long the checks take,
  split into Python, Lean, JavaScript and the browser (Konrad). A cell's drawer links its value to the item's
  Lean statements. The technique "Adams conjecture" cites Adams 1963 too.
- Going-public groundwork (M10, M11): the Lean library and namespace are `AtlasOfSpheres` (were `MotivicAtlas`,
  after the old repository), with the schema's file pattern and the data's declarations; the server notes are out
  of git and local paths out of the tracked files (they live in the gitignored `CLAUDE.local.md`;
  `docs/VERIFICATION.md` names library copies by SHA-256); `CITATION.cff`; `THIRD_PARTY_NOTICES.md`, generated
  from the lockfiles and checked by a test.
- The site: every footer names the release ("Unreleased" until the first tag `v1.0.0`) and the commit; a page
  "What's new" (`/news/`) whose first entry is the initial release, not yet made; an index of the 39 source tables
  (`/tables/`) with original, copy read, range and cell count; the coefficient buttons say in words what they do,
  and the console links to the legend. Open items whose bounds hold while their cells take the group from other
  sources are labelled "bound only", not "open" (the image of J in stems 15–87, and 14 more), and are no longer
  listed among the open problems.
- Write path hardened (review of 2026-12-06): a contribution can no longer add or change Lean source
  (`lean.statement`), and data text cannot leave a Lean doc comment; a Claude draft that fails after its request
  keeps its reservation booked, so failures cannot get around the $5 cap; one failing item no longer stops the
  publisher; oversized request bodies are drained before the 413, and server errors leave one line with the error's
  class, no traceback; the rate limiter forgets past clients once per window; the moderator's starting YAML is
  built as data.
- Faster checks: `check.sh` and CI build the site without the compressed siblings (`PRECOMPRESS=0`), `check.sh`
  runs `npm ci` only when the lockfile changed, CI caches npm; deploy builds compress in parallel. `deploy.sh`
  refuses a tree not built from HEAD with a clean tree; `deploy-app.sh` refuses uncommitted or unpushed code.
- One roadmap (Konrad): `DEVELOPMENT_PLAN.md` §2 orders the work as M10 (the site ready to show), M11 (the
  repository ready to publish), M12 (submissions, live on the staging site), M13 (public, `v1.0.0` with a DOI) and
  M14 (data); `TODO.md` is sorted under these milestones.
- Documentation refreshed: a README; `STATUS.md` with numbers generated from the data (`scripts/status_numbers.py`,
  checked by a test); SPEC v0.3 without the stale v0.2 passages; the about, Impressum and privacy pages describe the
  write path only where it runs; the conventions page has a legend of the grid marks, the coefficients view, the
  η-periodic atlas and one meaning per letter.
- The $C_2$-stable window reaches weight 16 (Konrad). Three cells of Iriye's Table 2 enter `iriye_stems_12_13`:
  $(12,15)=0$, $(13,15)=\mathbb{Z}/16\oplus\mathbb{Z}/2$, $(13,16)=\mathbb{Z}/3$, as Dugger–Isaksen's Table 1 prints them.
- PaperLib (Google DeepMind's `formal-papers`) is referenced, not depended on (Konrad): four `efforts` records
  `paperlib_*` (stable homotopy groups, the Hopf isomorphism, Milnor K / GW / W and the level of a field, the Adams
  denominator), and `Core.lean`'s placeholders name their counterparts there and in mathlib.
- Transport repeats until nothing new comes, so values travel along chains of maps (motivic → classical → stable),
  with the weakest status and verification of the chain and a cycle guard; map rules of homotopy sheaves carry sheaf
  values (`abh_p1_freudenthal_iso` now carries `rso_first_stem` to the unstable cells over ℂ). About 760 values are
  new or changed, none in conflict with a proved value. `frontier.py` counts a cell as derivable only along an
  unqualified isomorphism over its own base (now 0, the 711 before were misreadings); the windows no longer keep
  columns that only placeholders filled. `is_prime` in the expression language, used by the Miller–Ravenel–Wilson
  families.
- The literature campaign files a disagreement the literature has already settled (a misprint corrected later) as
  `compare: conflicts_settled` with the source that settles it; it goes to a verifier, not to Konrad. `lit.py check`
  keeps a proposal a verifier edited and writes its new draft beside it.
- The two tables after Hatcher (`toda_unstable_table`, `toda_stable_stems`) now follow SPEC §13.10: Hatcher is
  `transcribed_from`, Toda's *Composition Methods* `original`, with its Chapter XIV and, at chapter level, the chapters
  where the groups are computed (IV–VII, X, XII, XIII; located by the Contents and Introduction, not read);
  `toda_1962_unstable_tables` marks Toda's Tables I–III as `transcribed_from`.
- Kochman's 1990 stems and their corrections, read at the cited places (Kochman's Appendix 1, Kochman–Mahowald 1995,
  Isaksen's *Stable stems* §1.4, Wang–Xu 2017 and 2018, Isaksen–Wang–Xu): four errata, all resolved.
  `kochman_1990_stems_55_64` (corrected by Kochman–Mahowald), `kochman_mahowald_1995_stems_56_64` (Isaksen's
  $d_3(Q_2)=gt$, Isaksen–Wang–Xu), `kochman_1990_stem_51` (Wang–Xu's 2-extension) and
  `isaksen_stable_stems_eta_extensions_45_50` (Wang–Xu prove two $\eta$-extensions Isaksen had denied). New reference
  `KochmanMahowald1995`. The other errata the TODO listed (Mimura 1965, Oda 1977, Yiğit 2021, Dugger–Isaksen at
  $(12,6)$ and $(13,6)$) were already in the atlas since 2026-12-04.
- Konrad: every number in the stable stems should have a "why". The image of J is now recorded in the stems
  $15\leq4s-1\leq87$ (family `adams_image_of_j_summand`, from `adams_m`), so each drawer names its order: $\mathbb{Z}/65520$
  in stem 23, $\mathbb{Z}/16320$ in stem 31; the drawer lists an open value's bounds instead of a bare "?". The three
  image-of-J notes now cover every stem $4s-1$ to 123. Two new numerology notes after Ravenel's Theorems 1.1.13–1.1.14
  (read on p. 5): `real_j_and_mu_family` (the $\mathbb{Z}/2$ of stems $8k$, $8k+1$, $8k+2$) and
  `odd_torsion_outside_image_of_j` ($\beta_1$, $\alpha_1\beta_1$, …: every $\mathbb{Z}/3$ below stem 31 and every
  $p$-power summand, $p\geq5$, below stem 91, together with the image of J). The drawer merges map rules that differ
  only in the completion prime ("for p = 2, 3, 5, 7").
- Konrad: `/open/`, `/lean/`, `/notes/` and `/dissent/` get a subnavigation below the main menu in the console's look (links to the sections, no JavaScript needed), and `/open/` shows beside each open cell the explorer's wild guess, marked ⚂ "wild guess, not mathematics" (SPEC §13.22; Playwright test `subnavigation on …`).
- Konrad: works the atlas cites but nobody here has read, for want of a copy, are listed on `/refs/` under "Sources not
  yet seen", with what a copy would settle and where it was looked for, so that volunteers can help. Reference field
  `not_seen` (SPEC §13.10), E091 (a citation of such a work must be `second_hand`). First eight: Oda 1979 and Smith
  1970 (not found by Konrad), Thomeier 1966, Mahowald–Tangora 1967, Barratt–Mahowald–Tangora 1970, Tangora 1970,
  Miyauchi–Mukai 2017, Yang–Wu 2025; eleven citations marked second hand. Reference titles on `/refs/` render their
  mathematics. Checked by `tests/test_codes.py` (E091) and the Playwright test `references: …`.
- Barratt–Mahowald–Tangora 1970 and Thomeier 1966, from copies Konrad found, read at the cited places (pp. 315–316;
  Satz 1.2): the 33-stem and stem 41 at 2 and the eight-groups theorem agree; both leave "Sources not yet seen".
- Faster checks and deploys (Konrad: "we have to speed this up"): pytest runs in parallel (`pytest-xdist`, about 2
  instead of 8 minutes); `check.sh` builds Lean only when `lean/` changed; `site/quick-check.sh` and
  `DEPLOY_BEFORE_PUSH=1 site/deploy.sh` put committed data online before its push, whose full check follows. The
  literature campaign reads by relevance first, skims medium papers, triages in shards (`triage-batch --shard K/N`)
  and closes verified papers with `lit.py merged`.
- Miyauchi–Mukai 2017, Yang–Wu 2025 and Mahowald–Tangora 1967, from copies Konrad found, read at the cited places: the
  32-stem (every cell), $\pi_{42}(S^9)$, the 33-stem for $n=6,7,8$ and $\pi_{30}=\mathbb{Z}/2$ agree, and the citations are
  first hand; all three leave "Sources not yet seen". Mahowald–Tangora's Table 1.1.2 differs from the current groups in
  the stems 33, 34, 37, 38, 40, 41: erratum `mahowald_tangora_1967_table_1_1_2`, settled by Barratt–Mahowald–Tangora
  1970 and Isaksen–Wang–Xu.
- Hoyois, *Remarks on the motivic sphere without A¹-invariance* (arXiv 2410.16757): a note `beyond` on the motivic
  stable zero line (the Milnor–Witt relations hold before A¹-localization; over a field $K^{MW}_n$ is a direct summand of
  its non-A¹-invariant counterpart; rationally the plus part is Hℚ) and the open problem whether ⟨−1⟩ = 1 over ℤ/4
  with 2 inverted (Konrad: "as if there was a non-A¹-local atlas").
- Tables on a wide screen wrap long URLs, Lean names and paths instead of hiding a horizontal scrollbar at their
  bottom (Konrad, `/tools/`); a table that still scrolls (on a phone) shows a shadow at the edge.
- `strickland_toda_mathematica`: Strickland's `Toda.m` cross-checked against the atlas's Toda tables cell by cell, 391
  of 394 agree; the three others are slips in `Toda.m` (one checked against Toda's Theorem 12.7).
- Iriye, *Equivariant stable homotopy groups of spheres with involutions. II* (Osaka J. Math. 1982), from a scan Konrad
  supplied: the $C_2$-equivariant stable stems 12 and 13 enter (`iriye_stems_12_13`, 19 integral cells, status
  `announced`: one sentence of proof), from Table 1 and, at $(12,14)$, $(12,5)$, $(13,6)$, from Table 2 with Part I's
  Proposition 4.8. Their 2-primary parts agree with Guillou–Isaksen's 2-completed groups at all 18 shared cells. Iriye
  is now the cited original of the stems 9–11 (Theorems 1.9, 2.2, 3.16; every cell agrees), and his tables confirm all
  of stems 0–11. The two errata on Dugger–Isaksen's columns 12 and 13 are resolved by the original ($(12,6)$: $2^2$,
  not $2^2\cdot\pi_6$; $(13,6)$: $48=\lambda$, to which $\pi_7$ is added); a new misprint `iriye_1982_theorem_1_9_x`.
- Konrad: the 2-primary base of the classical atlases was empty below stem 20, though the 2-primary part follows from
  Toda's integral values. A completed base now shows, where it has no value of its own, the completion of the integral
  value, marked as computed by the atlas (SPEC §13.21). In the ℚ view a cell with only a 2-complete value showed it
  muted as "the integral value"; it now shows nothing, and Serre's rational groups (`serre_rational_*`, Serre 1951,
  Ch. V, Proposition 5) give every classical cell its value there: $\mathbb{Q}$ at $\pi_n(S^n)$ and, for $n$ even,
  $\pi_{2n-1}(S^n)$, else $0$. The validator now checks every integral value of the classical atlases against Serre
  (W068): no warning. Rationalized values appear in the grid only in the ℚ view and no longer widen windows (SPEC
  §13.20): the classical stable window ends at stem 127, not 142 (stems 127–141 held rational values only); the motivic
  stable window keeps stem 64 as its configured end.
- Bredon, *Equivariant homotopy* (Proceedings of the Conference on Transformation Groups, 1968), read from the
  proceedings volume Konrad supplied: Dugger–Isaksen cite its p. 284 for the splitting of the $C_2$ fixed point map for
  $s\geq2w$, but Bredon states only that it is onto there, and split for $w\leq0$; erratum
  `dugger_isaksen_2017_split_citation` (open: no source read splits it on $s=2w$, $w\geq1$). A note `beyond` on which
  classes the fixed point and underlying maps can reach (Theorems B and C, announced); his values at $(3,2)$, $(3,4)$,
  $(6,6)$, $(6,7)$ cited on the Araki–Iriye cells (all agree), and Theorem A in the history of Bredon's conjecture.
- Asok–Fasel–Hopkins, *Algebraic vector bundles and $p$-local $\mathbb{A}^1$-homotopy theory* (arXiv 2008.03363v3): complex realization is onto
  $\pi_9(S^3)=\mathbb{Z}/3$ from $\pi_{9,6}$ and $\pi_{9,5}$ of $\mathbb{A}^2\smallsetminus0$ (Lemma 2.2.10, map rule
  `afh_alpha1_squared_realization_onto_pi_9_s3`); rationally, $\mathbb{A}^q\smallsetminus0$ has no sheaves of weight above $q$
  over nonreal fields (Proposition 2.2.4, rule `afh_rational_vanishing_above_weight`); the 3-part of $\pi_{6,4}(\mathbb{A}^2\smallsetminus0)$
  is $\mathbb{Z}/3$ over nonreal perfect fields of characteristic $\neq2$ (Example 2.2.8, entry `pi_6_4_of_s_3_2_three_part`).
- Cohen's MIT thesis (1966) and Toda, *An important relation in homotopy groups of spheres* (Proc. Japan Acad. 1967): the
  thesis's nonzero 3-primary classes in the stable stems 33 ($\alpha_1\beta_1^3$) and 34 ($\gamma$) as a resolved erratum
  (`cohen_1966_three_primary_stems_33_34`), settled by Toda's Corollary $\alpha_1\beta_1^p=0$; the Toda 1968 3-primary tables
  now cite the note they relied on, which had not been read.
- Thomas–Zahler, *Nontriviality of the stable homotopy element $\gamma_1$* (JPAA 1974): a note `beyond`
  (`thomas_zahler_gamma_1`) on $\gamma_1\neq0$ for $p\geq5$, its stem $2p^3-2p^2-2p-1$ (189 at $p=5$), and Toda's
  contrary announcement of 1971; no new subgroup, since $\alpha_1\beta_{p-1}$ already marks that stem.
- Oka, *A new family in the stable homotopy groups of spheres II* (Hiroshima Math. J. 1976): a note `beyond` (`oka_rho_family`)
  on the nonzero elements $\rho_{t,0}$ of order $p$ in the stems $(tp+t-1)pq-2$, $p\geq5$, $t\geq2$ (from 438 on, beyond the
  window).
- Toda, *Generalized Whitehead products and homotopy groups of spheres* (1952): Appendix 2 cited on `toda_unstable_table`
  for stems 2–5 (all agree), and a misprint erratum (`toda_1952_pi_6_s_2`): e) prints $\pi_6(S^2)=Z_2$ where its own d)
  gives $\mathbb{Z}/12$.
- Stahn, *The motivic Adams and Adams–Novikov spectral sequences at odd primes* (arXiv v2): over $\mathbb{C}$ at odd $\ell$,
  $\tau$ is an isomorphism on the $\ell$-completed stems for $w\leq\frac12s+1$ (Proposition 5.9), Gheorghe–Isaksen's region at
  $\ell=2$; map rules `stahn_tau_local_betti_3`, `_5`, `_7` (complex realization an isomorphism there after $\ell$-completion).
- Röndigs–Spitzweck–Østvær, *The second stable homotopy groups of motivic spheres*, Theorem 1.1: cited on `rso_first_stem` for
  the sharper statement (short exact with $\mathbf{kq}$ for every $n$ in characteristic 0; Morel's $\pi_1$-conjecture).
- Ormsby–Röndigs–Østvær, *Vanishing in stable motivic homotopy sheaves*, Theorems 1.2 and 1.4: the wider $p$-local vanishing
  range for odd $p$ stated on `oro_vanishing_nonreal`, with a citation; not entered as cells (no $p$-local marker).
- Behrens–Mahowald–Quigley, *The 2-primary Hurewicz image of tmf*, Corollary 1.5: exotic spheres in 53 even classes mod 192,
  a step in the history of the problem `smooth_structures_on_spheres`.
- Kervaire–Milnor, *Bernoulli numbers, homotopy groups, and a theorem of Rohlin* (ICM 1958): the first lower bound for the
  image of J (denominator of $B_n/4n$) and the conjecture that it is exact, cited on the note `image_of_j_orders`.
- Mahowald, *On the order of the image of J* (Topology 1967): the 2-primary Kervaire–Milnor order in stems $8j-1$ in ranges
  (Theorems A–C), cited on the same note as history.
- Toda, *p-primary components of homotopy groups IV* (1959), Theorem 4.15: the original of $\beta_t$ and $\alpha_1\beta_t$ for
  $t\leq p-1$, where the $p$-component is exactly $\mathbb{Z}/p$; cited as original on `mrw_beta_family_nonzero` and
  `mrw_alpha1_beta_products_nonzero`.
- Heller–Ormsby, *Galois equivariance and stable motivic homotopy theory*, Proposition 2.12: rationally the $C_2$-equivariant
  stems of weight 0 are $\mathbb{Q}\oplus\mathbb{Q}$ in degree 0 and vanish otherwise (families
  `heller_ormsby_rational_c2_zero`, `heller_ormsby_rational_c2_integer_degrees`, ℚ view).

## 2026-12-05 (late) — the repository is `spheres`; literature packages: Barratt–Jones–Mahowald, Adams, Miller–Ravenel, Miller–Ravenel–Wilson, Voevodsky, Morel, Araki–Iriye, Bredon, Gheorghe–Isaksen, Gheorghe–Isaksen–Krause–Ricka, Déglise–Fasel–Khan–Jin, Asok–Doran–Fasel

- Konrad: the project is "Atlas of Spheres", short "spheres". The GitHub repository `konradvoelkel/motivic-sphere-atlas`
  is renamed to `konradvoelkel/spheres` (still private; GitHub redirects the old URL); the Python and npm package
  names follow (`spheres`, `spheres-web`).
- Plain-text titles (drawer, maps page, aria labels) render $\tau$, $\eta$, $\leq$ and $\frac{a}{b}$; the drawer of
  $\pi^s_3$ said "the -local region".
- Barratt–Jones–Mahowald, *Relations amongst Toda brackets and the Kervaire invariant in dimension 62* (J. London Math.
  Soc. 1984): the original construction of $\theta_5\in\pi^s_{62}$ (Theorem 2.1) on the $\theta_5$ entry and in the
  history of the Kervaire invariant problem; second sources, with their original attributions (Mahowald–Tangora 1967,
  Barratt–Mahowald–Tangora 1970, Tangora 1970), for the 2-primary stems 30, 41 and 45.
- Adams, *On the groups J(X)—I* (Topology 1963): the Adams conjecture as an open-problems entry with its history
  (stated 1963 with two cases proved; Quillen 1971), and a citation on the image-of-J table.
- Adams, *On the groups J(X)—III* (Topology 1965): the reference and, in the history of the Adams conjecture, Theorem 1.1
  ($J'(X)=J''(X)$ for every finite complex, so the conjecture would determine $J(X)$).
- Miller–Ravenel, *Mark Mahowald's work on the homotopy groups of spheres* (Contemp. Math. 146, 1993): an exposition
  source for the image-of-J table (the 2-primary order $2^{\nu(k)+4}$ in stems $8k-1$, the splitting off of $\pi_*J$) and
  for the note on Mahowald's family $\eta_j$.
- Miller–Ravenel–Wilson, *Periodic phenomena in the Adams–Novikov spectral sequence* (Ann. of Math. 106, 1977): the β
  family is nonzero for $p\ge5$ (Smith's theorem, with Smith 1970 as second-hand original) and the products
  $\alpha_1\beta_s$ for $p\ge5$, as two families of open cells of the classical stable atlas (new: $\mathbb{Z}/7$ in
  $\pi^s_{93}$); the γ family ($p\ge7$, from stem 573) in the statement; the technique "chromatic spectral sequence".
- Voevodsky, *Open problems in the motivic stable homotopy theory, I* (1998/2002): three problems with their history —
  the slices of the motivic sphere (Conjecture 9; Levine), $s_0(\mathbb{1})=H\mathbb{Z}$ (Conjecture 10; Voevodsky,
  Levine 2008, Bachmann–Elmanto–Morrow 2025) and convergence of the slice tower (Conjecture 13; refuted as stated and
  proved over fields of finite cohomological dimension, Levine 2013) — and the prediction $\pi_{p,0}(\mathbb{1})=\pi^s_p$
  as a source of `levine_weight_zero`.
- Morel, *On the motivic $\pi_0$ of the sphere spectrum* (2002/2004), Conjecture 1.1.4: the finite generation
  conjecture for stable motivic homotopy groups over finite fields as an open problem, with Wilson–Østvær 2017
  ($\ell$-primary finiteness, the weight-zero stems with $p$ inverted up to $n=18$) as partial progress.
- Araki–Iriye 1982 (`ArakiIriye1982`, Osaka J. Math. 19, 1–55), read on the page images of the journal scan: the original of
  `araki_iriye_low_stems` (Proposition 7.0, Theorems 7.6–13.12), now cited on the table and on each of its 63 cells with the theorem
  item and $n$; Dugger–Isaksen's Table 1 becomes the `transcribed_from` source. All 63 values agree. A misprint in Theorem 13.12 v)
  ($\pi^S_{n+6}$ for $\pi^S_{-8n+6}$) is recorded as the erratum `araki_iriye_1982_theorem_13_12_v`.
- Bredon 1967 (`Bredon1967`, Bull. AMS 73, 269–273), an announcement read on the page images: the original attribution for the
  $C_2$ fixed point map rules `fixed_points_negative` and `fixed_points_split` (now also cited to Araki–Iriye's proofs, Propositions
  7.0, 4.8, 4.2, 5.2), for the cells $\pi^{C_2}_{n,n}$, $1\le n\le7$, and for the note `bredon_landweber_coweight_zero`; the problem
  `bredon_fixed_point_image_conjecture` (stated 1967, proved by Landweber 1969). At $(8,8)$ a cell note sets Bredon's printed kernel
  $Z_{16}$ against Araki–Iriye's $\mathbb{Z}\oplus(\mathbb{Z}/2)^4$.
- Gheorghe–Isaksen, *The structure of motivic homotopy groups* (Bol. Soc. Mat. Mex., arXiv 1505.01476v1), over ℂ and after 2-completion: complex realization is an isomorphism on the whole τ-local region $w\leq\frac12s+1$ (map rule `gheorghe_isaksen_tau_local_betti`; it fills the motivic stable grid over ℂ with the 2-complete classical stems: 175 open cells in the old window, and the window widens to $m\leq64$), inverting η changes nothing above $w=\frac35s+1$ (map rule `gheorghe_isaksen_eta_local`, the first on η-periodization), and there is no homotopy in negative stems (vanishing rule `gheorghe_isaksen_negative_stems`).
- Gheorghe–Isaksen–Krause–Ricka, *C-motivic modular forms* (arXiv 1810.11050v1): Lemma 6.1 (Betti realization in non-positive weight over ℂ, 2-complete) as a second source on `gheorghe_isaksen_tau_local_betti`.
- Déglise–Fasel–Khan–Jin, *On the rational motivic homotopy category* (J. Éc. polytech. Math. 8, 2021; arXiv
  2005.10147v3): new reference `DegliseFaselKhanJin2021`, the symbol `KadamsQ` and the first rationalized data
  (SPEC §13.20): families `dfjk_rational_stems_spec_z` and `dfjk_rational_stems_fields` (Corollary 6.2: in Milnor–Witt
  stems $m\geq1$ and weights $w\leq-1$, $\pi_{s,w}(\mathbb{1})\otimes\mathbb{Q}$ is the Adams weight $-w$ piece of
  $K_{m-w}\otimes\mathbb{Q}$ of the base, over $\operatorname{Spec}\mathbb{Z}$ and over fields); the problem
  `morel_rational_witt_cohomology_conjecture` (Morel 2002/2004, after Theorem 5.2.2; proved by them in 2020); a second
  citation for the note `motivic_serre_finiteness`.
- Asok–Doran–Fasel, *Smooth models of motivic spheres and the clutching construction* (IMRN 2017; arXiv 1408.0413v3):
  new reference `AsokDoranFasel2017`, cited as the original source of the quadric model $Q_{2n}\simeq(\mathbb{P}^1)^{\wedge n}$
  (map rule `afh_hopf_quadrics_complex`, reference note of `AsokFaselHopkins2022Localization`, which also gets its journal
  data, Compos. Math. 158, 2022), and the problem `smooth_models_of_motivic_spheres` (partly: smooth models for
  $S^{2q-1,q}$ and $S^{2q,q}$, none for $p>2q$, conjectured none for $p<2q-1$).

## 2026-12-05 (evening) — modelling: completed map rules, rationalized values, direct sums, unnamed exponent bounds, p-adic base

Approved by Konrad ("Atlas modelling: yes to all your suggestions").

- One core, `coefficients.localize_nf`, brings an integral value to a completion at a prime, an inverted characteristic or a
  rationalization; W068, transport and direct sums use it. It fixes a latent bug: an isomorphism rule with a localization
  relabelled an integral value as localized without localizing it.
- Map rules and implications after localization (SPEC §13.19): field `localization` on them; along an isomorphism after
  2-completion a value arrives 2-completed ($\mathbb{Z}/24$ as $\mathbb{Z}/8$, marked ∧₂), never as an integral value;
  W065 compares both sides completed; E081 for a misplaced one. `dugger_isaksen_iso`, `dugger_isaksen_inj` and the
  implication of `motivic_stable_pi_3_2` now say `{kind: completion, at: 2}` instead of "after 2-completion"; the
  Belmont–Guillou–Isaksen rules keep "after completion at 2 and η". Their Lean skip category is now `localized`.
- Rationalized values (SPEC §13.20): `{kind: rationalization}`, the atom `Q`, E036 and E037, the mark ℚ, proved values in
  the coefficients view ⊗ℚ. No data uses it yet.
- Direct-sum rules (SPEC §2.4.2): `kind: direct_sum` with `summands`; a cell without a value gets the sum of its summands'
  values, a cell with one is compared (W065, W066). New rule `hopf_splitting_s4_s8` (Mimura–Toda, Theorem 6.5):
  $\pi_i(S^n)\cong\pi_{i-1}(S^{n-1})\oplus\pi_i(S^{2n-1})$ for $n=4,8$; it agrees with all 33 cells it can check and
  fills 12 cells $\pi_i(S^8)$, $33\le i\le49$, 3-completed.
- Exponent rules with an unnamed bound (SPEC §2.4.1): `exponent: {bound: unnamed, depends_on: [...]}`, E056 for a free,
  $p$-adic or rational summand. The note `uniform_torsion_bound_motivic_stems` (Ananyevskiy–Elmanto–Röndigs–Yakerson,
  Theorem A.2) became the rule `aery_uniform_torsion_bound`.
- Base `p_adic_field` on the motivic stable atlas, requirement `residue_char_odd` (SPEC §13.18); no values of its own yet.
- Asok–Bachmann–Hopkins: `abh_first_stem_punctured` and `abh_first_stem_s3` restricted to $j\geq d-3$ resp. $r\geq d-3$,
  where Theorem 7.2.2(3) makes the right map onto, as `abh_first_stem_suspended` already was. 15 cells lost their only
  value and are open; 4 cells now show only the Asok–Wickelgren–Williams conjecture.

## 2026-12-05 (night) — literature packages: Milnor–Moore, Mimura–Toda, Carrick–Davies, Bobkova–Quigley
- Milnor–Moore, *On the structure of Hopf algebras* (Annals of Math. 81 (1965) 211–264): the technique `milnor_moore`, the
  rational homotopy of a connected homotopy-associative H-space as the Lie algebra (Samelson product) whose universal
  enveloping algebra is its rational homology (Appendix, p. 263); background for the rational groups of spheres via
  $\Omega S^{n+1}$. No cells.
- Mimura–Toda, *Topology of Lie Groups, I and II* (AMS Transl. Math. Monographs 91, 1991): the suspension
  $\pi_{2n-1}(S^n)\to\pi^s_{n-1}$ is an isomorphism for $n=1,3,7$ (a map rule), and a note on the splitting
  $\pi_{i+1}(S^m)\cong\pi_i(S^{m-1})\oplus\pi_{i+1}(S^{2m-1})$ along the Hopf fiberings, $m=2,4,8$, checked against the
  atlas's groups of $S^4$ and $S^8$.
- Carrick–Davies, *On periodic families in the stable stems of height two* (arXiv 2506.20507, 2025): 125 nonzero
  192-periodic families that vanish in TMF, in nineteen classes of stems mod 192, as three families of open cells of the
  classical stable atlas by the order of their elements (8 in stems 23, 71, 170; 4 in 47, 74, 119; 2 in the other
  thirteen classes).
- Bobkova–Quigley, *New simple η-torsion families of elements in the stable stems* (arXiv 2410.21181, 2024): five
  192-periodic families of nonzero simple η-torsion elements outside the tmf Hurewicz image (stems 23, 73, 95, 120, 145
  mod 192; 73, 120, 145 new against Bhattacharya–Bobkova–Quigley), as a family of open cells of the classical stable
  atlas.

## 2026-12-05 (night) — formalization registers: formal-conjectures, Annals Challenge, Tau Ceti, Palomar

- 15 new `efforts` records (SPEC §13.17) from the sources of the Xena post of 2026-10-16 ("How to formalize all of
  mathematics"): the formal-conjectures project and its smooth Poincaré file (`FormalConjectures/Millennium/Poincare.lean`,
  the formal statement of `smooth_structures_on_spheres`; it cites only Wang–Xu), two formal-conjectures files of
  indirect bearing (regular primes and Kummer–Vandiver; Kaplansky's u-invariant), the Annals Challenge (no homotopy
  theory among its 50 statements), Tau Ceti as a project with its AnnalsDefinitions and six roadmaps not yet recorded
  (generalized cohomology, elliptic cohomology with the planned stems 3, 14, 20, 29, string orientation and tangential
  bordism with η³ = 12ν, bordism and formal groups, quadratic forms with the Milnor conjecture for the Witt ring,
  hermitian K-theory, K-theory of fields and integers), and the Palomar registry (no entry on spheres or stems).
- The record `tauceti_roadmaps_homotopy` carries the roadmaps' status of 2026-12-05.
- 3 new autoformalization targets: the Barratt–Mahowald exponents of odd spheres and the open stable stems as
  mathlib-only statements (through the stable range π_{2k+2}(S^{k+2})), and the link of `smooth_structures_on_spheres`
  to the formal-conjectures declarations.

## 2026-12-05 (night) — literature packages: Ormsby–Röndigs, Culver–Quigley, Asok–Fasel (two), Asok–Fasel–Hopkins, Quigley, Ananyevskiy–Elmanto–Röndigs–Yakerson

- Ormsby–Röndigs, *The homotopy groups of the η-periodic motivic sphere spectrum* (Pacific J. Math. 2020, arXiv
  1906.11670v2), on the η-periodic atlas: its Theorem 4.8 ($W(k)[\eta^{\pm1},\sigma,\mu]/(\sigma^2)$ for $\operatorname{cd}k<\infty$,
  characteristic $\neq2$, $-1$ a sum of four squares) is cited as an earlier confirmation of Bachmann–Hopkins' families and
  the connectivity rule; over $\mathbb{C}$ it prints the integral groups, so `bh_eta_periodic_over_c` and
  `bh_eta_periodic_over_c_zero` are now `citation_checked`. No value, base or status changed.
- Culver–Quigley, *kq-resolutions I* (arXiv 1905.11952v3): new reference `CulverQuigley2020kq`; its Theorem 5.3 (the
  2-complete η-periodic stems over algebraically closed fields of characteristic 0, $\mathbb{F}_2[\eta^{\pm1},v_1^4]\{x,y\}$) is cited as a
  confirmation on the two $\mathbb{C}$ families of the η-periodic atlas.
- Asok–Fasel, *Algebraic vs. topological vector bundles on spheres* (J. Ramanujan Math. Soc. 2017, arXiv 1402.4156v2):
  new reference `AsokFasel2017Spheres`; two map rules for complex realization over $\mathbb{C}$, onto $\pi_{10}(S^3)=\mathbb{Z}/15$
  from $\pi_{10,6}(\mathbb{A}^2\smallsetminus0)$ (with $p=3$, onto $\pi_6(S^3)$) and onto $\pi_{12}(S^5)=\mathbb{Z}/30$ from
  $\pi_{12,7}(\mathbb{A}^3\smallsetminus0)$ (Theorems 3.2.1, 3.3.1); the problem `af_lifting_first_p_torsion` (their Question 6,
  answered for odd $p$ by Asok–Fasel–Hopkins' Proposition 2.2.5).
- Asok–Fasel–Hopkins, *Localization and nilpotent spaces in $\mathbb{A}^1$-homotopy theory* (arXiv 1909.05185v3): new
  reference `AsokFaselHopkins2022Localization`; the note `beyond_rational_motivic_spheres` (over fields that are not
  formally real, $S^{2n-1,n}$ is rationally $K(\mathbb{Z}(n),2n-1)$ and $S^{2n,n}\to K(\mathbb{Z}(n),2n)\to K(\mathbb{Z}(2n),4n)$ a rational
  fibre sequence, §5.3) and the problem `afh_rational_vanishing_punctured_affine_space` (rational vanishing of the higher
  homotopy sheaves of $\mathbb{A}^n\smallsetminus0$, equivalent to Beilinson–Soulé, Corollary 5.3.7).
- Quigley, *Motivic Mahowald invariants over general base fields* (arXiv 1905.03902v2): new reference `Quigley2019Mahowald`
  and five families of nonvanishing, 2-completed: Adams' $v_1$-periodic classes $v_1^{4i}\eta$, $v_1^{4i}\tau\eta^2$, $v_1^{4i}\tau\eta^3$
  over $\mathbb{F}_q$ and $v_1^{4i}\tau\eta^2$, $v_1^{4i}\tau\eta^3$ over number fields are nonzero (Theorem 4.5), in cells
  $(8i+1,4i+1)$, $(8i+2,4i+1)$, $(8i+3,4i+2)$, $i\ge1$; the groups stay open.
- Asok–Fasel 2015 (`AsokFasel2015JAMS`, arXiv 1209.5631v4), §5: $\pi_{8,5}(\mathbb{A}^3\smallsetminus0)\cong\mathbb{Z}/24\times_{\mathbb{Z}/2}\W$ over infinite perfect
  fields of characteristic $\neq2$ (Proposition 5.2.1) and $\mathbb{Z}/24$ over $\mathbb{C}$, realized isomorphically onto $\pi_8(S^5)$ (Corollary 5.3.1);
  the map rule that real realization $\pi_{3+j,j}(\mathbb{A}^3\smallsetminus0)(\mathbb{R})\to\pi_3(S^2)$ is onto for $j\ge0$ (Corollary 5.4.1), which also
  sources the real implication of `pi_3_0_of_s_5_3`.
- Ananyevskiy–Elmanto–Röndigs–Yakerson, *The motivic Adams conjecture* (arXiv 2310.00974v2): new reference
  `AnanyevskiyElmantoRondigsYakerson2023` and the note `uniform_torsion_bound_motivic_stems` (Theorem A.2: above the zero
  line, Milnor–Witt stem and weight both positive, $\pi_{s,w}(\mathbb{1}_F)[1/e]$ is killed by one number $N(s-w,w)$ for all
  fields $F$; no value of $N$ given).

## 2026-12-05 (evening) — formalizations and computational tools

- What exists towards a Lean-checked atlas, and who works on it (Konrad, SPEC §13.17): a new collection `efforts` with 73 formalizations (20 in or near mathlib, 23 other Lean 4 projects, 30 in other systems: Cubical Agda, the Coq/Rocq HoTT library, UniMath, HoTT-Agda, agda-unimath, Lean 2, Isabelle, HOL Light, Mizar, Metamath, Arend, Rzk) and 22 computational tools (Ext and Adams-chart programs, lambda-algebra programs, Kenzo, GAP HAP, Sage), each with what it states or computes, where (repository, file, declarations, pull request), who, the atlas items it bears on, and the date and sources checked; 34 records are marked partly unconfirmed. 15 `formalization_targets`: atlas statements well posed with mathlib's own definitions, for formalization and autoformalization groups.
- `/lean/` gains "In mathlib and on the way", "Targets for autoformalization" (also as `/lean/targets.json` with the generated Lean statements and sources) and "Other proof systems"; a new page `/tools/` ("Tools" in the menu); 74 item pages link the efforts about them. Validator: E090 (an effort or target naming an unknown item).

## 2026-12-05 (afternoon) — literature packages: Hornbostel, Clausen, Ivanov–Mikhailov–Wu, Brunerie; local PDFs

- Hornbostel, *Some comments on motivic nilpotence* (arXiv 1511.07292v4, 2017, with an appendix by Zibrowius): an integral
  value at $(9,5)$ over $\mathbb{C}$, $\pi_{9,5}(\mathbb{1}_{\mathbb{C}})\cong(\mathbb{Z}/2)^3$ (Lemma 2.10: the
  integral group is the 2-completed one, so $\mu_9$ lifts uniquely; complex realization is nonzero on it), and the problem
  `motivic_nishida_nilpotence` on /open/ (Question 2.1; fails over $\mathbb{C}$ by $\eta$ and $\mu_9$, settled on the zero line by
  Zibrowius, linked to the failure of an unstable motivic Kahn–Priddy theorem at $p=2$).
- Clausen, *p-adic J-homomorphisms and a product formula* (arXiv 1110.5851, 2011): a new reference, cited on Adams's
  image-of-J table (stems 91–124) as a second proof of the odd-primary part (Theorem 4.4: the ℓ-completed image of J maps
  isomorphically to the homotopy of the K(1)-local sphere). No values changed.
- Ivanov–Mikhailov–Wu, *On nontriviality of certain homotopy groups of spheres* (HHA 2016, arXiv 1506.00952): π_i(S²)
  and π_i(S³) are nonzero for all i ≥ 2 (a family of bounds), with Z/3 in the stems i ≡ 1 mod 4 and Z/15 in i ≡ 1 mod 8
  from i = 9 and 17 on (two families); an erratum for the misprint "k ≥ 1" in the proof (false at π₅(S³)).
- Brunerie, *On the homotopy groups of spheres in homotopy type theory* (PhD thesis, Nice 2016, arXiv 1606.05916): cited
  as a synthetic, constructive second proof of π_{n+1}(S^n) ≅ Z/2 (n ≥ 3), of the connectivity of spheres, of the Hopf
  isomorphism π_i(S^2) ≅ π_i(S^3) and of the Freudenthal suspension theorem. No values changed.
- The literature campaign reads works without an arXiv version from Konrad's local library: `lit.py start ID --pdf PATH` (the PDF copied into the cache under its hash, `source_version: local:FILE (sha256 …)`); first use: James, *Reduced product spaces* (1955).
- `scripts/frontier.py` ranks the cells without a known value for a systematic literature search (Konrad: are they unknown, or only not yet found?): 6859 cells of the display windows, one row per cell with the bases where it is unknown, ranked by known neighbours, values carried by maps from other atlases, recorded bounds, size and base; 447 cells are `derivable` (an isomorphism from another atlas carries a proved value). Searches go to a local, gitignored record; "not found" means not found by our search on that date.

## 2026-12-05 — the η-periodic atlas

- An eighth atlas, `/eta-periodic/` ("Motivic, η inverted", SPEC §13.16; Konrad: "start the η-periodic atlas"): the groups $\pi_m(\mathbb{1}_k[\eta^{-1}])$, indexed by the Milnor–Witt stem $m$ alone, stems −1 to 24, one row per base (fields of characteristic $\neq2$: perfect, characteristic 0, ℂ, ℝ, number fields, $\mathbb{F}_q$). Values from Bachmann–Hopkins, *η-periodic motivic stable homotopy theory over fields* (arXiv 2005.06778v4, Theorem 8.1), `citation_checked` over every field of characteristic $\neq2$: $W$ in stem 0, $W[1/2]\otimes\pi^s_m\oplus W/2^{\nu_2(8n)}$ in stem $4n-1$, $W[1/2]\otimes\pi^s_m\oplus{}_{2^{\nu_2(8n)}}W$ in stem $4n$, $W[1/2]\otimes\pi^s_m$ otherwise, 0 below stem 0; the ℂ and ℝ specializations written out, `unverified` until checked. A map `eta_periodization` from the motivic stable atlas ($m=s-w$); maps may now list the `bases` they exist over. New symbols ($W[1/2]\otimes\pi^s_m$, ${}_NW$, $\pi^s_m[1/2]$), the expression function `two_part(n)`, the Lean placeholder `EtaPeriodicPi`. The note on the η-periodic stems moved from "Beyond the atlas" to Interpretation.

## 2026-12-05 — the Notes page in three sections

- `/notes/` is now in three sections, Numerology, Interpretation and Beyond the atlas, each ordered like a textbook from the oldest discovery to the newest; the year stands beside each title. It is the year of the oldest original source cited, or a note's new optional `discovered` year where it cites only later expositions (Bernoulli denominators and ζ-values 1966, framed manifolds and the Arf invariant in stems 1 and 2 1950). The six "Beyond the atlas" notes have their own kind `beyond` (schema, SPEC §13.7) and their own heading in the drawer. The line "quotations are marked and kept short" is gone from every note and technique summary; the page says once that the notes are written by Claude from the passages cited.

## 2026-12-04 (late night) — both values in a cell, and a coefficients view

- No value is hidden any more (Konrad: "Why does anyone have to 'win'? Can we not have both?", SPEC §13.11): the resolver still puts an integral value first, but the bundle keeps every other value known on a cell, level and base (`others`, best first). A cell with an integral and a localized value shows the integral one and, as a small second line, the localized one with its mark (`∧₂ ℤ/8`); the drawer lists all values ("All values here": value, localization, status, verification, source). No data is localized yet, so the real site looks the same; checked on a scratch atlas.
- A coefficients toggle in the explorer's console (SPEC §13.15; Konrad wanted "a toggle" to rationalize, localize and complete the groups at primes): ℤ · ℚ · ℤ₍ₚ₎ · ∧ₚ · [1/char], with the prime chosen beside it, kept in the address bar (`?coef=comp&p=3`). Each cell shows a value proved for that localization if a source gives one; else the group functor applied to an explicit finitely generated integral value, labelled "computed by the atlas" (`ℤ/24` gives `ℤ/8` at ∧₂, `0` rationally; `π^s_3` and other cell symbols are resolved first); else the integral value, muted, with the reason (GW(k), K^MW, extensions, `?`) and, for ∧ₚ, the Ext/lim¹ caveat. A proved value that disagrees with the computed one gets ⚠. Bases get a `characteristic` (0, a prime, or `{at_least: n}`: $\mathbb{F}_q$ odd 3, $\operatorname{Spec}\mathbb{Z}_{(p)}$ 7); W068 now also compares values with the characteristic inverted on bases that fix it; E034 reports a characteristic that is neither 0 nor a prime. The bundle grows by about 1 MB (structured `fg` forms); the arithmetic runs in the browser (`web/assets/coef.js`). Inverting η, ρ, τ or completing at (2, η) is not part of the toggle: those are other atlases, later.
- Wider display windows for the merge backlog (Konrad, 2026-12-04: "wider!"): the classical stable atlas to stem 126,
  the classical unstable atlas to $S^{35}$ and stem 42, the motivic stable atlas to Milnor–Witt stem 20 (for the
  weight-zero stems over $\mathbb{F}_q$). The literature packages that follow need these cells inside the grid (E032).
- Hu–Kriz–Ormsby, *Convergence of the motivic Adams spectral sequence* (J. K-Theory 2011): the $H\mathbb{F}_2$-nilpotent completion over a field of characteristic 0 is the completion at 2 and $\eta$, and the 2-completion when $\mathrm{cd}_2(F[i])<\infty$ (Theorem 1). Cited for the 2-completion of the ℂ-motivic Adams values (`dugger_isaksen_c_motivic_mw_stems_3_4`, technique `motivic_adams_spectral_sequence`) and, on the ℝ-motivic side, for `bgi_iso` and `bgi_inj` (there the completion at 2 and $\eta$ is the 2-completion of the Dugger–Isaksen rules).
- Beyond the atlas (Konrad's decision of 2026-12-04): six notes on what is computed for the motivic sphere in theories
  the atlas does not hold, each saying why it stays outside — stems completed at $\ell$ and $\eta$ (Kylling–Wilson,
  Bachmann–Burklund–Xu, with Hu–Kriz–Ormsby), the $\eta$-periodic stems over every field (Bachmann–Hopkins 2020, Wilson
  2018), a motivic K(1)-local sphere (Balderrama–Ormsby–Quigley), the sphere over $\mathbb{Z}[1/2]$ localized at 2
  (Bachmann–Østvær), characteristic $p$ completed at $p$ (Bachmann–Hopkins 2026), real closed fields 2-completed
  (Heller–Ormsby 2014). Eight references added, no values.
- Dugger–Isaksen, *The motivic Adams spectral sequence* (Geom. Topol. 2010, arXiv 0901.1632v1): Milnor–Witt stems 3 and 4 of the motivic stable atlas over ℂ, weights −4 to 6, read off the chart of the Adams $E_2$-term (table `dugger_isaksen_c_motivic_mw_stems_3_4`, 19 cells), as values of the **completed** sphere (Konrad's decision of 2026-12-04: completed values enter with a note); new technique `motivic_adams_spectral_sequence` and symbol `Zl` ($\mathbb{Z}_\ell$, for $\pi_{0,w}=\mathbb{Z}_2$).
- Isaksen, *Stable stems* (Mem. Amer. Math. Soc. 2019, arXiv 1407.8418v2): the table `dugger_isaksen_c_motivic_mw_stems_3_4` (Milnor–Witt stems 3 and 4 over ℂ) is now stated as values of the **2-completed** motivic sphere, its cells carry generators ($\tau^k$, $\eta$, $\nu$, $\sigma$, $\epsilon$, $\mu_9$), and Isaksen's tables confirm that no Adams differential or hidden extension touches these stems.
- Dugger–Isaksen, *Low dimensional Milnor–Witt stems over ℝ* (Ann. K-Theory 2017, arXiv 1502.01007v1): the 2-completed
  motivic stable stems over ℝ in Milnor–Witt stems 0–3, read off their Figure 4, at the 18 cells of the display window
  where the atlas had no explicit group over ℝ (table `dugger_isaksen_r_motivic_mw_stems_0_3`, marked completed at 2),
  among them $\hat\pi_{7,4}=\mathbb{Z}/32\oplus(\mathbb{Z}/4)^2$ ($\sigma$ of order 32) and $\hat\pi_{3,0}=(\mathbb{Z}/8)^3$; 9
  negative-stem cells deduced from their Ext tables, unverified (`dugger_isaksen_r_motivic_negative_stems`); new technique
  `rho_bockstein_spectral_sequence`.
- Ormsby–Østvær, *Stable motivic π₁ of low-dimensional fields* (Adv. Math. 2014, arXiv 1310.2970v2): the first Milnor–Witt stem over fields of cohomological dimension ≤ 2 (new requirement `cd_le_2`): $\pi_{1,0}$ as an extension of $K^M_1/2\oplus\mathbb{Z}/2$ by $K^M_2/24$, $\pi_{2,1}$, $\pi_{3,2}$, $\pi_{0,-1}$, vanishing for $n\ge3$ and $n<-4$, the second stem's vanishing in weight ≥ 5, $\pi_{1,0}=\mathbb{Z}/2$ over algebraically closed fields, and the whole 1-line over finite fields as a table (characteristic inverted).
- Wilson–Østvær, *Two-complete stable motivic stems over finite fields* (AGT 2017, arXiv 1601.06398v2): the weight-zero
  stems over $\mathbb{F}_q$, $q$ odd, are $\pi^s_n\oplus\pi^s_{n+1}$ with the characteristic inverted for $2\le n\le18$
  (Morel's connectivity theorem over finite fields by Hogadi–Kulkarni and Druzhinin); for $q\equiv1\bmod4$ the
  2-completed stems 19 and 20, where that pattern fails (new requirement `q_1_mod_4`); and the weight-zero row over an
  algebraically closed field of characteristic $p$ is the classical stems with $p$ inverted.
- Ormsby–Röndigs–Østvær 2017 (arXiv 1704.04744v1), Theorem 1.4 in positive characteristic: the vanishing range above the line $2w>\max\{3m+5,4m\}$ (Milnor–Witt stems $\equiv1,2\pmod4$) over $\mathbb{F}_q$ with the characteristic inverted (rule `oro_vanishing_fq`, the first localized vanishing rule).
- Ormsby–Röndigs 2020 (arXiv 1906.11670v2), Corollary 4.9 over finite fields: $\pi_{m+w,w}(\mathbb{1}_{\mathbb{F}_q})[1/p]\cong W(\mathbb{F}_q)$ in the η-periodic range for Milnor–Witt stems $m\equiv0,3\pmod4$ (family `or_eta_periodic_witt_fq`, characteristic inverted).
- Röndigs–Spitzweck–Østvær 2024 (arXiv 2103.17116v1) in odd characteristic, characteristic inverted: the first stem as an extension of $\pi_{n+1,n}\mathbf{kq}$ by $K^M_{2-n}/24$ for $n\le1$, $\pi_{3,2}=\mathbb{Z}/24$, $\pi_{6,4}=\mathbb{Z}/2$, and the second stem's vanishing in weight $\ge5$ (`rso_first_stem_char_p`, `motivic_stable_pi_3_2_char_p`, `motivic_stable_pi_6_4_char_p`, `rso_second_stem_vanishing_char_p`).
- Guillou–Isaksen, *$C_2$-equivariant stable stems* (arXiv 2404.14627v1): the last six empty cells of the $C_2$ stable grid,
  $(s,w)=(12,8),(13,9),(12,9),(13,10),(12,10),(14,10)$, as groups of the **2-completed** sphere (Konrad's decision of
  2026-12-04: 2-complete values enter with a note), read from the paper's Adams $E_\infty$ charts; the grid is full.
- The $C_2$ stable grid widened to Milnor–Witt degree $-3\le s-w\le7$ and weight $-9\le w\le14$ (264 cells), filled with the rest
  of Dugger–Isaksen's Table 1 after Araki–Iriye (52 integral values, table `araki_iriye_wide_stems`) and with Guillou–Isaksen's
  groups of the 2-completed sphere in stems $12\le s\le21$ (`gi_c2_stable_stems`, now 50 cells, marked 2-completed); 5 cells stay open.
- Asok–Fasel–Hopkins, *Algebraic vector bundles and $p$-local $\mathbb{A}^1$-homotopy theory* (arXiv 2008.03363v3, to appear in Ann. Sci. ÉNS): the corrected proof that complex realization $\pi_{5,3}(\mathbb{A}^2\smallsetminus0)(\mathbb{C})\to\pi_5(S^3)$ is an isomorphism (Asok–Fasel 2014's proof of Theorem 7.4 is mistaken there; the statement stands), and a map rule: over $\mathbb{C}$ complex realization hits $\Sigma^{2i+1}\eta$ on $\pi_{2q,q}(S^{2q-1,q})$ and $\Sigma^{2i}\eta^2$ on $\pi_{2q+1,q+1}(S^{2q-1,q})$, $q\ge2$ (polynomial maps of quadrics); the proof gap is recorded on /dissent/ (erratum `asok_fasel_2014_thm_7_4_proof`, resolved by the authors), and the technique "Complex realization" cites the corrected proof.
- May et al., *Equivariant homotopy and cohomology theory* (CBMS 91, 1996), read first-hand from Konrad's copy: the equivariant
  Freudenthal theorem (IX.1.4), the stable groups as a colimit (IX §2), the fixed point and orbit adjunctions (I (2.2), (2.3)) and
  $[S^{n+\sigma},S^{n+\sigma}]^{C_2}=\mathbb{Z}^2$ (XI §2, Lewis) now cite their source, not Yavuz's and Szymik's quotations. New: maps
  from $S^{a,1}$ and $S^{a,2}$ into a sphere with trivial action (rule `c2_trivial_target_sign_row`, 0; family
  `c2_trivial_target_two_sign_row`, $\pi_a(S^p)$), 94 more cells of the $C_2$ unstable grid (470 to 564 with a value); new cell
  symbol `pi_sphere`.
- tom Dieck, *Transformation groups* (de Gruyter 1987), read first-hand from Konrad's copy: Chapter II (2.5)–(2.10) (equivariant
  lifting, Whitehead-type bijections, the equivariant Freudenthal theorem) and (3.15) (relative obstruction theory for free
  complexes) now cited on the $C_2$ vanishing rule, the Freudenthal map rules and the fixed point rules, where Błaszczyk–
  Marzantowicz–Singh had quoted them. No new cells.
- Landweber, *On equivariant maps between spheres with involutions* (Ann. of Math. 1969), read first-hand from Konrad's copy:
  the image $b_n\mathbb{Z}$ of the fixed point map on $\pi^{C_2}_{n,n}$ (Theorem 2.2, integral, Bredon's conjecture) is now cited in
  the note `bredon_landweber_coweight_zero`, which had it from Guillou–Isaksen. No new cells.
- James, *Reduced product spaces* (Annals of Math. 62, 1955), read: cited as the origin of the James construction
  ($A_\infty\simeq\Omega\Sigma A$, Theorem (5.6)) in the technique "Simplicial EHP sequence".
- Wang–Xu, *The triviality of the 61-stem* (Ann. of Math. 2017): $\pi^s_{61}=0$ (with Ravenel at odd primes); over the
  new 2-primary base of the classical stable atlas the 2-primary $\pi^s_{60}=\mathbb{Z}/4$, $\pi^s_{61}=0$, and, as quoted
  there from Isaksen and Barratt–Mahowald–Tangora, $\pi^s_{56}$ and $\pi^s_{30}$ at 2; a nonzero class in $\pi^s_{125}$
  outside the image of $J$; the base `two_primary`, the technique "Adams spectral sequence", and the display window of the
  classical stable atlas widened to stem 126.
- Wang–Xu, *Some extensions in the Adams spectral sequence and the 51-stem* (AGT 2018): the 2-primary
  $\pi^s_{51}=\mathbb{Z}/8\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$ over the 2-primary base, and as a bound on the open
  integral cell.
- Xu, *The strong Kervaire invariant problem in dimension 62* (Geom. Topol. 2016): $\pi^s_{62}$ contains a Kervaire
  class $\theta_5$ of order 2, as a bound on an open entry of the classical stable atlas.
- Lin–Wang–Xu, *On the last Kervaire invariant problem* (arXiv 2024): $h_6^2$ survives, so $\pi^s_{126}$ contains a
  Kervaire invariant class $\theta_6$ and Kervaire invariant one occurs exactly in dimensions 2, 6, 14, 30, 62, 126; an
  open entry of the classical stable atlas.
- Bhattacharya–Bobkova–Quigley, *New infinite families in the stable homotopy groups of spheres* (Geom. Topol. 2026):
  seven 192-periodic families of order-2 elements outside the tmf Hurewicz image and nine tmf-detected families with
  simple 2-torsion lifts, as families of open cells of the classical stable atlas.
- Yang, Hirato, Lee, Miyauchi, Mukai and Ohara, *The Art of Toda Brackets* (arXiv 2610.28447, 2026): the 2-primary
  unstable groups $\pi_{n+k}(S^n)$ for stems $20\le k\le32$, $2\le n\le k+2$, and the known groups of stem 33 for
  $2\le n\le9$ (359 cells in six tables, each crediting its original computation: Mimura–Toda, Mimura, Mimura–Mori–Oda,
  Oda, Inoue–Miyauchi–Mukai, Miyauchi–Mukai, Yang–Wu), and the 2-primary stable stems 20–32; the classical unstable atlas
  gets the base `two_primary` and a display window up to stem 33 and $S^{34}$.
- Yang–Wu, *On the extension problems for three 33-stem homotopy groups* (arXiv 2406.08621, 2024): the 2-primary
  $\pi_{n+33}(S^n)$ for $28\le n\le35$ (new cells) and, as the read original, Oda's three extension problems
  ($n=6,7,8$) in the table of the 33-stem on low spheres; the 2-primary stable 33-stem $(\mathbb{Z}/2)^5$ (quoting
  Barratt–Mahowald–Tangora); the classical unstable display window widened to $S^{35}$.
- Isaksen–Wang–Xu, *Stable homotopy groups of spheres* (PNAS 2020): the stable stems $\pi^s_k$ for $20\le k\le90$ in the
  classical stable atlas, integrally (2-primary $v_1$-torsion, odd-primary $v_1$-torsion, $v_1$-periodic part); the
  stems 51, 60 and 62 now determined (superseding the 2-primary-only entries), and the nine stems with remaining
  alternatives (70, 71, 82–87, 90) as open entries with the alternatives as bounds.
- Burklund–Isaksen–Xu, *Classical stable homotopy groups of spheres via F₂-synthetic methods* (arXiv 2408.00987): the
  stable stems 82 and 83 determined (2-primary and integrally, superseding the open entries from Isaksen–Wang–Xu);
  their statement on the 70- and 71-stems added to the open entries, which stay open (not proved there).
- Serre, *Homologie singulière des espaces fibrés. Applications* (Annals 1951, his thesis): the original source of the
  finiteness of $\pi_i(S^n)$ (except $\pi_{4m-1}(S^{2m})$) and of "the prime $p$ first appears in stem $2p-3$", as two notes
  on the classical atlases.
- Serre, *Groupes d'homotopie et classes de groupes abéliens* (Ann. of Math. 58, 1953), read: the 1- and 2-stems as
  families ($\pi_{n+1}(S^n)\cong\pi_{n+2}(S^n)\cong\mathbb{Z}/2$ for all $n\ge3$), and Serre's statements on
  $\pi_6(S^3),\dots,\pi_{10}(S^3)$ cited at Hatcher's table.
- Serre, *Cohomologie modulo 2 des complexes d'Eilenberg-MacLane* (Comment. Math. Helv. 27, 1953), read: the 3- and
  4-stems as families ($\pi_{n+3}(S^n)\cong\mathbb{Z}/24$ for $n\ge5$, $\pi_{n+4}(S^n)=0$ for $n\ge6$), and Serre's
  original computations of $\pi_6(S^3)$, $\pi_7(S^4)$, $\pi_7(S^3)$, $\pi_8(S^4)$, $\pi_9(S^5)$ cited at Hatcher's table.
- Mimura and Toda, *The $(n+20)$-th homotopy groups of $n$-spheres* (J. Math. Kyoto Univ. 3, 1963), read in the original:
  the integral groups $\pi_{n+20}(S^n)$ for $2\le n\le22$ (21 cells, the first integral column beyond Toda's tables), and
  the original citation added to the 2-primary table of the same stem.
- Oda, *On the 2-components of the unstable homotopy groups of spheres* I, II (Proc. Japan Acad. 53, 1977), read in the
  original: the announcements of the 2-primary stems 25–31 and of parts of the stems 32 and 33 confirm 185 of the
  186 groups the atlas has from Yang et al. and Yang–Wu; they are cited at the cells. The one disagreement,
  $\pi_{39}(S^6)$ (order $2^7$ announced, $2^8$ in the later literature), is marked at the cell.
- Inoue and Mukai, *The 2-components of the 31-stem homotopy groups of the 9 and 10-spheres* (arXiv 1210.0995v1, 2012),
  read: the original determination of $\pi_{40}(S^9)$ and $\pi_{41}(S^{10})$ (2-primary), which Oda left open, now cited at
  Theorem 1.1 on the two cells of the 2-primary 25–31-stem table (values unchanged, both agree).
- Mimura, *On the generalized Hopf homomorphism and the higher composition. Part II* (J. Math. Kyoto Univ. 4, 1965),
  read in the original: the integral groups $\pi_{n+k}(S^n)$ for $k=21,22$, $2\le n\le k+2$ (45 cells of the classical
  unstable atlas, odd parts quoted there from Toda), and the original credited as read on the 2-primary table of the
  same stems; one misprint of the paper's appendix ($\pi_{36}(S^{14})$) is corrected from its Theorem B.
- Mimura, Mori and Oda, *Determination of 2-components of the 23 and 24-stems in homotopy groups of spheres* (Mem. Fac.
  Sci. Kyushu Univ. 29, 1975), read in the original: the 2-components of $\pi_{n+k}(S^n)$, $k=23,24$, $2\le n\le k+2$
  (49 cells of the classical unstable atlas, marked as completed at 2, with $\mathbb{Z}_2$ in $\pi_{47}(S^{24})$); all
  agree with the 2-primary table taken from Yang et al.
- Mimura, Mori and Oda, *On the homotopy groups of spheres* (Proc. Japan Acad. 50, 1974), read in the original: the
  announcement of the 2-primary 23- and 24-stems agrees with all 49 groups the atlas has from Yang et al. and is cited at
  the cells; the 2-primary stable stems 20 and 23–29 now cite their original sources (Mimura–Toda, Mimura–Mori–Oda,
  Oda).
- Selick, *Odd primary torsion in $\pi_k(S^3)$* (Topology 17, 1978): the first exponent rule of the atlas: for an odd
  prime $p$ the $p$-primary part of $\pi_i(S^3)$, $i>3$, has exponent $p$ (Barratt's conjecture; Toda had $p^2$), checked by
  the validator (E069) against every value the atlas has on $S^3$.
- Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres* (2nd ed., AMS Chelsea 2003): the 2-primary stable
  stems 34–39 and 41–45 (Table A3.3 with the $v_1$-periodic summands added), the technique "Adams–Novikov spectral
  sequence", and Ravenel's odd-primary tables as the read source for the odd-primary vanishing in $\pi^s_{61}=0$.
- Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres* (2nd ed.), Tables A3.4–A3.5: the 3-primary
  components of the stable stems 91–106 and the 5-primary components of 91–126, marked as completed at 3 and at 5 (the
  first odd-primary localized values in the classical stable atlas; no integral values follow, the 2-primary parts are
  not known to the atlas there).
- Kochman, *Stable Homotopy Groups of Spheres: A Computer-Assisted Approach* (LNM 1423, 1990): the 2-primary stable
  stems 46–50, 52, 53, 58, 59 (the stems of his table that later work confirms), and Kochman with the original
  attribution to Barratt–Mahowald–Tangora on Ravenel's 2-primary table of stems 34–45.
- Kahn–Priddy, *The transfer and stable homotopy theory* (Math. Proc. Camb. Phil. Soc. 1978): the note "Every 2-primary
  stem comes from $\mathbb{R}P^\infty$" (the Kahn–Priddy theorem) on the classical stable stems.
- Toda, *On iterated suspensions II* (J. Math. Kyoto Univ. 5, 1966): the odd-primary components of $\pi_{n+k}(S^n)$ for odd
  $n$ — 3-primary for stems 20–32 (172 cells), and the nonzero $p$-primary components for $p=5,7,11,13,17,19$ in stems
  20–42 — evaluated from Theorem 11.1, marked as localized at $p$; the classical unstable window grows to stem 42.
- Toda, *On iterated suspensions III* (J. Math. Kyoto Univ. 8, 1968): the 3-primary components of $\pi_{n+k}(S^n)$ for odd
  $n$ and stems 33–42 from Toda's table (88 cells and four families for the rows $n\ge19$, $n\ge23$), marked as localized
  at 3; where the table gives two cases, the one Toda says holds ($\alpha_1\beta_1^3=0$).
- Cohen, Moore and Neisendorfer, *Torsion in homotopy groups* and *The double suspension and exponents of the homotopy groups of
  spheres* (Ann. of Math. 109, 110, 1979): two references and a note on the exponent $p^n$ of $S^{2n+1}$ for $p>3$.
- Neisendorfer, *3-primary exponents* (Math. Proc. Camb. Phil. Soc. 90, 1981): reference and a note on the exponent $3^n$ of
  $S^{2n+1}$, with the cells where 3, 9 and 27 are reached.
- Selick, *2-primary exponents for the homotopy groups of spheres* (Topology 23, 1984): reference and a note on the 2-primary
  exponents of odd spheres (James's $2^{2n}$, the Barratt–Mahowald scheme, Selick's factor 2), with the orders 4, 8, 8, 16 seen
  on $S^3,\dots,S^9$.
- Gray, *On the sphere of origin of infinite families in the homotopy groups of spheres* (Topology 8, 1969): reference and a
  note on where the odd-primary image of J is born ($\mathbb{Z}/p^t$ on $S^{2t+1}$), with the cells where the atlas shows it.
- James, *On the suspension sequence* (Ann. of Math. 65, 1957): reference (the EHP sequence of the classical unstable atlas)
  and a note on James's bound for 2-primary orders on spheres.
- Browder, *The Kervaire invariant of framed manifolds and its generalization* (Annals 1969): the original source of the
  criterion "Kervaire invariant one in dimension $2^{j+1}-2$ iff $h_j^2$ survives", cited on the 126- and 30-stem entries;
  a note on the Kervaire invariant one dimensions 2, 6, 14, 30, 62, 126.
- Hill, Hopkins and Ravenel, *On the non-existence of elements of Kervaire invariant one* (arXiv 0908.3724v4), and
  Miller's Bourbaki exposé on it (arXiv 1104.4523v2), read: the exclusion of Kervaire invariant one from dimension 254 on is
  now cited first-hand (Theorem 1.1; Theorem 0.1) in the note "Kervaire invariant one — dimensions 2, 6, 14, 30, 62, 126".
- Mahowald, *bo-resolutions* (Pacific J. Math. 1981): the technique "bo-resolution", the spectral sequence that
  determines the $v_1$-periodic 2-primary stable stems.
- Mahowald, *The image of J in the EHP sequence* (Annals 1982): a family of the classical unstable atlas, $\pi_{n+k}(S^n)\neq0$
  for $n\equiv3,5\pmod 8$, $n>3$, $k\ge n$; the technique "EHP sequence".
- Ravenel, *Localization with respect to certain periodic homology theories* (Amer. J. Math. 1984): the original statement
  of the telescope and nilpotence conjectures, in a note on periodic families on the image-of-J stems.
- Burklund–Hahn–Levy–Schlank, *K-theoretic counterexamples to Ravenel's telescope conjecture* (arXiv 2023): the
  refutation at every prime and every height $\ge2$, added to the note on periodic families and the telescope conjecture; and the first four problems with a history on /open/: Ravenel's telescope and nilpotence conjectures, the Kervaire invariant one problem and Mahowald's $v_1$-exponent conjecture.
- Nishida, *The nilpotency of elements of the stable homotopy groups of spheres* (J. Math. Soc. Japan 1973): a note that
  every element of positive stem is nilpotent (Barratt's conjecture), with Ravenel's generalization and its proof; and Barratt's nilpotence conjecture as a problem on /open/, proved by Nishida.
- Quillen, *The Adams conjecture* (Topology 1971): the technique "Adams conjecture", which controls the image of the
  J-homomorphism in the stable stems.
- Adams, *On the groups $J(X)$—IV* (Topology 5, 1966), read: for the stems 91–124, where the atlas has no groups yet, the
  direct summands from the image of $J$ and the elements $\mu_k$ (21 cells with bounds, status open), with the orders
  $m(2s)$ computed from Bernoulli numbers; the same theorems agree with all 84 known integral stems below 91.
- Kervaire–Milnor, *Groups of homotopy spheres: I* (Ann. of Math. 1963): a note relating exotic spheres to the cokernel
  of J on the stems 2, 6, 7, 8, and the original source for the orders 28, 992, 8128 in the note on exotic spheres.
- Mahowald, *A new infinite family in ₂π_*^S* (Topology 1977): a note on the family η_j in the stems 8, 16, 32, 64.
- Mistakes in the literature: five more errata from the literature campaign. Mimura 1965's Appendix table prints $\pi_{36}(S^{14})$ with one $\mathbb{Z}/2$ too few (resolved by his Theorem B); Oda's 1977 announcement and Yang–Wu disagree on the order of the 2-component of $\pi_{39}(S^6)$ (open until Oda 1979 is read); Yiğit's example $\pi_{2+\sigma}(S^{4\sigma})\cong\mathbb{Z}$ (Topology Appl. 2021) against the vanishing of both cells (open); Dugger–Isaksen's Table 1 of Araki–Iriye's announced groups against Guillou–Isaksen at $\pi^{C_2}_{12,6}$ (open) and a lost $\pi_7$ at $\pi^{C_2}_{13,6}$ (resolved). New reference Yiğit 2021.
- Belmont–Isaksen, *ℝ-motivic stable stems* (J. Topol. 2022, arXiv 2001.03606v1): new reference; its ℝ-motivic groups
  for $s-w\le11$ are not printed in the paper (they are in the authors' separate Adams charts, not on arXiv), so only the
  one group it states outright enters: $\pi_{15,5}\cong\mathbb{Z}/32\oplus\mathbb{Z}/2$ over $\mathbb{C}$, 2-completed
  (`belmont_isaksen_c_motivic_pi_15_5`).
- Behrens–Hill–Hopkins–Mahowald, *Detecting exotic spheres in low dimensions using coker J* (J. London Math. Soc.
  2020, arXiv 1708.06854): nonzero 2-primary cokernel of J in the even stems 96–122 (a table of bounds, base 2-primary),
  the 3-primary class β_{6/3}β_1³ in stem 112, a class of Kervaire invariant 0 in stem 126 (Isaksen–Xu, resting on an
  unpublished analysis), and the problem "Which spheres have a unique smooth structure?" with its history.
- Druzhinin, *The homomorphism of presheaves $\mathrm{K}^{\mathrm{MW}}_*\to\pi^{*,*}_s$ over a base* (Ann. K-Theory 2021,
  arXiv 1809.00087v6): new reference `Druzhinin2021KMW`; its Theorem 5.8 (a partly alternative proof of Morel's
  $\mathrm{K}^{\mathrm{MW}}_n\cong\pi_{-n,-n}(\mathbb{1})$ over a perfect field or one of characteristic $\neq2$, via framed
  correspondences) is cited as a confirmation on the families `morel_stable_zero_line` and `morel_stable_zero_line_sheaf`.
  No value, base or status changed.
- Stem 126 (Behrens–Hill–Hopkins–Mahowald, Theorem 12.6): the 63-stem input that BHHM called unpublished is in
  Isaksen–Wang–Xu (Publ. IHÉS 2023, arXiv 2001.04511v3, Lemmas 5.40 and 7.19(2)); the entry
  `classical_stable_pi_126_two_primary_coker_j_kervaire_zero` and the problem `smooth_structures_on_spheres` cite it
  and drop the "unpublished" caveat (new history step, 2023). Values and statuses unchanged.
- Dissent: misprint in Behrens–Hill–Hopkins–Mahowald, Table 2, row 94, $p=3$ (`bhhm_2020_table_2_row_94_p3`): the paper
  prints $\beta_5$, which lies in stem 74; Ravenel's Table A3.4 has $\alpha_1\beta_1\gamma_2$ and $\beta_1^2\beta_5$ in
  stem 94, probably $\beta_1^2\beta_5$ was meant. Resolved by Ravenel and the paper's own Table 1 (row 84, $\beta_5\beta_1$).

## 2026-12-04 (late night) — schema requests from the literature lanes

- Exponent rules (SPEC §2.4.1): `kind: exponent` with `exponent: {prime: <p> | odd | all, power: <e or an expression>}` says that $p^e$ kills the $p$-primary part of every group in its region (Selick, Cohen–Moore–Neisendorfer, James). It gives no value; its cells show the bound in the drawer, and a value with a larger $p$-primary summand is an error (**E069**). No Lean statement yet. The expression language gains integer division by a positive constant and the functions `adams_m(k)` (Adams' $m(2s)$, $k=4s-1$) and `landweber_b(n)`.
- Status `announced` (SPEC §2.2.1): a result stated without a proof (a Proc. Japan Acad. note), between proved and conditional. It needs a located citation, may stand beside a proved value on the same cell without an E060 (the proved one is shown; **W043** if they differ), and is shown as `✓*` with a dotted badge, in the legend, the filters, the contribution form and the conventions.
- Templated bounds (SPEC §2.3.1): a family's `bounds` may use `@{expr}` in its parameters, e.g. `contains: ['\mathbb{Z}/@{adams_m(8*s - 1)}']`, so Adams' image of $J$ can be one family for all stems instead of a table per window. Bounds of entries, table cells and families now show in the drawer ("Known") and on table and family pages.
- Map-rule properties `nonzero` and `image_in: {multiple: n}` (SPEC §13.12), for Landweber's forgetful and fixed-point maps: a nonzero map into a 0 group, or an image in $n\cdot B$ ($n>1$) of a map that is also onto $B$, is an error (**E085**); an `image_in` on a target that is not $\mathbb{Z}$ is **W086**. Shown on `/maps/` and in the drawer; in Lean `AtlasMap … ≠ 0` and `AtlasMap … x = (n : ℤ) • y`.
- A family is compared with a localized entry or table cell only after localizing (SPEC §13.11): no **E062** for an open integral family against a 5-primary $0$; the cases are now tests.
- Problems without a cell (SPEC §13.13): a collection `problems` with status (open, proved, refuted, partly), a dated history whose steps cite located sources, and the atlases or cells it bears on. Listed first on `/open/` ("Problems and their history"), shown in the drawer of the cells named; **W087** for a history out of time order.
- Original sources for tables (SPEC §13.10): citations may say their `role` (transcribed from, original, exposition, confirmation) and that they are `second_hand`; a table cell may cite its own sources. A second-hand transcription source is **E088**, `citation_checked` on second-hand citations alone **E089**.
- SPEC §13.11: the motivic Adams spectral sequence's $H\mathbb{F}_2$-nilpotent completion is the 2-completion only over fields with $\operatorname{cd}_2(F[i])<\infty$ (Hu–Kriz–Ormsby 2011, Theorem 1, as reported by the literature lanes), elsewhere the $(2,\eta)$-completion; a later `eta` flag is noted, not built.
- Lean track: placeholder doc strings on `/lean/` show their notation as formulas; hypotheses lose repeats and weaker bounds (`(h : n ≥ 1) (h1 : 1 ≤ n)`); a map rule's doc string carries its title instead of "completion for completion". 17 statements regenerated; `lake build` passes.

## 2026-12-04 (late night) — the Lean page shows the whole Lean track

- `/lean/` shows what the generator writes, not only the 4 entries with a tracked `lean.status`: 443 statements in 17 files (300 on mathlib notions only, the classical unstable ones; 143 against placeholders), the 17 items without a statement with the generator's reason (6 over Spec ℤ, 6 open, 4 qualified map rules, 1 symbol without a rendering), the placeholders of `Core.lean` ranked by the statements that need them ("what mathlib would need", each linked to its items), one statement and a collapsed list per atlas, the map rules' statements, the toolchain (Lean and mathlib `v4.36.0`) and the checks. Every entry, table, family and rule page has a Lean section with its statement(s) or the reason there is none; table values link to their cell's statement. Data: `build/lean.json` (246 KiB, build time only) from `scripts/atlas/lean_report.py` over `lean.inventory`; the placeholders a statement needs agree with the `#print axioms` audit on all 441 audited statements (SPEC §5.5). The audit's own placeholder list no longer cuts `C2Pi` to `C`.

## 2026-12-04 (late night) — Dissent: mistakes in the literature

- New collection `errata` (SPEC §13.14), on Konrad's suggestion: misprints, errors, disagreements where it is unclear who is right, and wrong citations, each with what the sources say at their locators, the cells concerned, whether it is settled (open or resolved, and by what) and what the atlas enters. New page `/dissent/` ("Dissent", Konrad's name for it, in the navigation; open errata first, grouped by kind); a cell named by an erratum links to it from its drawer; `/refs/` counts the errata of each reference. Validator: references, cells and short quotations checked as for notes, new code E048 (a disagreement needs two sources, a resolved erratum what settles it); `apply_contribution` accepts `errata`. First item: Asok–Wickelgren–Williams' Conjecture 5.2.10, printed with $\pi_n$ for all $i\geq0$, which for $i\geq1$ does not fit Morel's values on those spheres (open; the atlas keeps $i=0$).

## 2026-12-04 (late night) — the étale atlas, by ℓ-completion

- The value language gets the ℓ-adic completion: `(A)^_l` ($A^\wedge_\ell=A\otimes\mathbb{Z}_\ell$) and `Z_l` ($\mathbb{Z}_\ell$), with $\ell$ a parameter of the base `l_adic`; normal form additive and idempotent, $\mathbb{Z}\mapsto\mathbb{Z}_\ell$, $\mathbb{Z}/p^e\mapsto(\mathbb{Z}/p^e)^\wedge_\ell$; Lean `ℤ_[ℓ]` and `TensorProduct ℤ A ℤ_[ℓ]` (SPEC §15.2). New map-rule property `completion` (E084 on any other map): along it values go forward only, completed. Map rule `bousfield_kan_completion` ($\pi_i((S^n)^\wedge_\ell)\cong\pi_i(S^n)\otimes\mathbb{Z}_\ell$, $n\geq1$; Bousfield–Kan, LNM 304, Ch. VI, 5.2) and family `etale_s1_aspherical` fill all 150 cells of the étale window from the classical tables, e.g. $\pi_6((S^3)^\wedge_\ell)=(\mathbb{Z}/12)^\wedge_\ell$; the map `completion` is citation-checked (with AFW Lemma 3.1.5 for étale realization).
- Localized values (SPEC §13.11): an item or a base may say `localization: {kind: completion, at: 2}` (values of the 2-completed sphere) or `{kind: inversion, at: char}` (characteristic inverted). Such a value ranks below every integral value of its cell, is compared with an integral one only after completing that at $p$ (W068: `Z/24` agrees with a 2-complete `Z/8`), gets no Lean statement, and shows a mark `∧₂` or `[1/p]` in the grid, the drawer and the item page. New built-in atom `Z_p` for a concrete prime ($\mathbb{Z}_2$), allowed only in items completed at $p$ (E035); E034 a misplaced localization. Prepared for the 2-complete ℂ-motivic and $C_2$ stems and the $\mathbb{F}_q$ values with the characteristic inverted; no data uses it yet.

## 2026-12-04 (late night) — new references

- Belmont–Guillou–Isaksen, *C₂-equivariant and ℝ-motivic stable stems, II* (arXiv 2001.02251v1): two map rules on $C_2$-realization over ℝ, an isomorphism of the stems completed at 2 and η for $2w-s<5$, $(s,w)\neq(0,2)$ (sharp, Example 4.3), and injectivity for $2w-s=5$ (`bgi_iso`, `bgi_inj`, Theorem 1.1); citation-checked.
- Röndigs, *The zeroth stable homotopy groups of motivic spheres over the integers* (arXiv 2610.03069v2): over $\operatorname{Spec}\mathbb{Z}$ the negative Milnor–Witt stems vanish (rule `rondigs_spec_z_vanishing`), $\pi_{0,0}(\mathbb{1}_{\mathbb{Z}})=\mathrm{GW}(\mathbb{Z})=\mathbb{Z}\oplus\mathbb{Z}$ and $\pi_{w,w}(\mathbb{1}_{\mathbb{Z}})=\mathbb{Z}$ for $w\neq0$, the first stem onto $\pi\mathbf{kq}_{\mathbb{Z}}$; in characteristic 2 Morel's zero line and the first stem (kernel $\KM_{2-n}/3$ after inverting 2). Theorems 5.1, 5.2, 5.8, Example 2.3; new symbol `pi_kq`; citation-checked.
- Ormsby–Röndigs–Østvær, *Vanishing in stable motivic homotopy sheaves* (arXiv 1704.04744v1): two vanishing rules for the motivic stable stems above the line $2w>\max\{3m+5,4m\}$ in Milnor–Witt stems $m\equiv1,2\pmod4$, over nonreal fields of characteristic 0 (Theorem 1.4; new requirement `nonreal`, in Lean `¬ IsFormallyReal k`) and over ℝ where $\pi^s_m$ has no odd torsion (Theorem 1.5, Example 1.6; stems $m\le19$ selected from the Toda table, and $m=61$); citation-checked.
- Ormsby–Röndigs, *The homotopy groups of the η-periodic motivic sphere spectrum* (Pacific J. Math. 2020, arXiv 1906.11670v2): family `or_eta_periodic_witt`, $\pi_{m+w,w}(\mathbb{1})\cong W(k)$ for $m\equiv0,3\pmod4$ and $w\geq\max\{3m+5,4m\}$ over fields of characteristic 0 of finite cohomological dimension with $-1$ a sum of four squares (Corollary 4.9; new requirement `finite_cd_level_4`, in Lean the placeholder `FiniteCdLevelFour`); citation-checked.
- Röndigs, *Remarks on motivic Moore spectra* (arXiv 1910.00834v1): entries $\pi_{1,0}(\mathbb{1})=\KM_2/24\oplus\mathbb{Z}/2\oplus\KM_1/2$ (as abelian groups) and $\pi_{2,1}(\mathbb{1})=\mathbb{Z}/2\oplus\KM_1/24$, the second stem $\pi_{w+2,w}=\KM_{4-w}/2$ for $w=2,3$ and $0$ for $w\geq5$ (Theorem 2.5, (2.3), Theorem 2.7, Proposition 4.1), characteristic 0; a second citation on $\pi_{6,4}$; citation-checked.
- Toda, *Composition Methods in Homotopy Groups of Spheres* (Annals of Math. Studies 49, 1962), Chapter XIV, read on the page images: new table `toda_1962_unstable_tables` with 222 values $\pi_{n+k}(S^n)$, $k\leq19$, $n\leq20$ (Tables I–III, pp. 186–188); Toda added as the original source of `toda_unstable_table` (all 49 overlapping cells agree with Hatcher) and of `toda_stable_stems`, whose cells now carry Toda's generators (p. 189). The display window of the classical unstable atlas grows to $n\leq20$, $k\leq19$ so that the whole table is shown.
- Morel, *On the motivic $\pi_0$ of the sphere spectrum* (in Axiomatic, Enriched and Motivic Homotopy Theory, Kluwer 2004, pp. 219–260), read as a scan: cited as the earlier statement of $\pi_{0,0}(\mathbb{1})\cong\mathrm{GW}(k)$ and $\pi_{w,w}(\mathbb{1})\cong\KMW_{-w}(k)$ on `morel_stable_zero_line` (Theorems 1.1.3, 6.2.1, 6.2.2), and new family `morel_stable_zero_line_sheaf`, the same line as sheaves (Corollary 6.4.1).
- Asok–Fasel–Williams, *Motivic spheres and the image of the Suslin–Hurewicz map* (Invent. Math. 2020, arXiv 1804.05030v2):
  $\pi_4((\mathbb{P}^1)^{\wedge3})\cong\KM_5/24\mathbin{.}\GWsh^3_4$ in characteristic $\neq2,3$ (supersedes `pi_4_0_of_s_6_3`),
  $\pi_{9,5}=\mathbb{Z}/24$ and $\pi_{10,6}=0$ there, the family $\KM_{n+2}/24\subset\pi_{n+1}((\mathbb{P}^1)^{\wedge n})$ for $n\geq4$,
  and two real-realization map rules (surjectivity on the Milnor–Witt line of $\mathbb{A}^n\smallsetminus0$ and on $\pi_3(\mathbb{A}^3\smallsetminus0)$),
  with the real realization of the Brouwer degree and of $\eta$ now recorded on two existing entries.
- $\pi_i(S^1)=0$ for all $i\geq2$ as a family (`pi_i_s1_vanishing`, Hatcher Proposition 4.1): the tables stop at $i=12$ for $n=1$, so the circle's cells $i=13..20$ in the widened window were shown as open.
- The references page sorts newest first by default, with buttons for alphabetical order (first author's surname) and for most cited (number of atlas items and notes citing a reference); the choice stays in the address (`/refs/?sort=alpha`, `?sort=uses`). Each reference shows how many items cite it. The guess-button smoke test moved to the $C_2$ unstable atlas, since the classical unstable window has no open cells left.
- The rows $S^{1,0}$ and $S^{1,1}=\mathbb{G}_m$ of the motivic unstable atlas are complete (Morel, ms Remark 8 and (2.8)): $S^1_s=K(\mathbb{Z},1)$ is $\mathbb{A}^1$-local, so only $\pi_{1,0}=\mathbb{Z}$ survives; $\mathbb{G}_m$ is discrete, with $\pi_{0,0}=\mathbb{G}_m$, $\pi_{1,1}=\mathbb{Z}$ (the degree) and $0$ elsewhere. New technique `a1_invariant_sheaves_are_local`.
- Stable stems 20 and 21 (Isaksen–Wang–Xu, PNAS 2020, Table 1): $\pi^s_{20}=\mathbb{Z}/24$, $\pi^s_{21}=(\mathbb{Z}/2)^2$, the last two open cells of the classical stable window; Mimura–Toda and Mimura recorded as the original computations.
- Cazanave, *Algebraic homotopy classes of rational functions* (Ann. Sci. ÉNS 2012, arXiv 0912.2227v2): $[\mathbb{P}^1,\mathbb{P}^1]$
  is the group completion of the monoid of naive homotopy classes of rational functions (cited on `pi_2_1_of_s_2_1_sections`),
  and $[\mathbb{P}^1,\mathbb{P}^1]\cong\mathbb{Z}\times k^\times$ over an algebraically closed field (new entry).
- Asok–Wickelgren–Williams, *The simplicial suspension sequence in A¹-homotopy* (Geom. Topol. 2017, arXiv 1507.05152v2):
  $\pi_{3+j,j}(\mathbb{A}^3\smallsetminus0)\cong\W$ for $j\geq6$, $\pi_{j+6,5}(S^{j+3,3})\cong\mathbb{Z}/24$ (generated by a suspension of $\nu$)
  and, with Asok–Fasel–Williams, $\pi_{j+1,0}(S^{j+3,3})\cong\KM_5/24\mathbin{.}\GWsh^3_4$ for all $j\geq4$; their conjecture on the first
  unstable stem of $S^{2n-1+i,n}$; rational non-triviality (a motivic Hopf invariant) recorded as bounds.
- Zargar, *Comparison of stable homotopy categories and a generalized Suslin–Voevodsky theorem* (Adv. Math. 2019, arXiv 1705.03575v3):
  over an algebraically closed field of characteristic $p>0$ the weight-zero stem $\pi_{n,0}(\mathbb{1})$, $n\geq1$, contains the
  prime-to-$p$ part $\pi^s_n[1/p]$ of the classical stem as a direct summand (new family; the $p$-primary part stays open).
- Asok–Bachmann–Hopkins, *On the Whitehead theorem for nilpotent motivic spaces* (Ann. K-Theory 2025, arXiv 2210.05933v3): the
  exotic equivalence $\Omega^{1,0}S^{3,1}\simeq\Omega^{1,1}S^{3,2}$ in characteristic $0$ (new technique `affine_grassmannians`), and from it
  with Asok–Fasel $\pi_{5,2}(S^{3,1})(\mathbb{C})\cong\mathbb{Z}/2$ and $\pi_{6,3}(S^{3,1})(\mathbb{C})\cong\mathbb{Z}/12$ (two new entries).
- Levine, *A comparison of motivic and classical stable homotopy theories* (J. Topology 2014, arXiv 1201.0283v4): the weight-0 row of the motivic stable atlas over an algebraically closed field of characteristic 0 is the classical stable stems (`levine_weight_zero`; over ℂ, $\pi_{1,0}=\pi^s_1$, `motivic_stable_pi_1_0_c`), complex realization is an isomorphism there over ℂ (map rule `levine_betti_weight_zero`), and the classical stem embeds into weight 0 over every field of characteristic 0 (`levine_weight_zero_faithful`).
- Burklund–Hahn–Senger, *Galois reconstruction of Artin–Tate ℝ-motivic spectra* (Geom. Topol. 2026, arXiv 2010.10325v2): $C_2$-realization is an isomorphism on the whole weight-0 row over ℝ, integrally (map rule `bhs_c2_weight_zero`, after Heller–Ormsby), and $\pi_{0,0}(\mathbb{1}_{\mathbb{R}})$ is the Burnside ring of $C_2$ (`motivic_stable_pi_0_0_r`); hence $\pi_{1,0}(\mathbb{1}_{\mathbb{R}})=(\mathbb{Z}/2)^3$ (`motivic_stable_pi_1_0_r`).
- Heller–Ormsby, *The stable Galois correspondence for real closed fields* (Contemp. Math. 707, 2018; arXiv 1701.09099v1): $C_2$-realization is an isomorphism on integral, uncompleted stems over ℝ for $w\ge0$, $s\ge3w-5$, and injective at $s=3w-6$ (map rules `heller_ormsby_iso`, `heller_ormsby_inj`; the first unqualified range of this map besides weight 0); hence $\pi_{2,1}(\mathbb{1}_{\mathbb{R}})$ and $\pi_{3,1}(\mathbb{1}_{\mathbb{R}})$ are $(\mathbb{Z}/2)^2$ (`motivic_stable_pi_2_1_r`, `motivic_stable_pi_3_1_r`).
- Röndigs–Spitzweck–Østvær, *The second stable homotopy groups of motivic spheres* (Duke 2024, arXiv 2103.17116v1), read in full at its main theorems: the second Milnor–Witt stem in weights $\le0$ over fields of characteristic 0 as an extension of a subgroup of $\pi_{w+2,w}\mathbf{kq}$ by $H^{1-w,2-w}/24\oplus K^M_{4-w}/2$ (`rso_second_stem_kernel`, new symbol `Hmot` for integral motivic cohomology), complex realization an isomorphism on that stem over ℂ for weights $-1$ to $4$ (map rule `rso_betti_second_stem`), $\pi_{1,-1}(\mathbb{1}_{\mathbb{C}})=\pi^s_1$ (`motivic_stable_pi_1_m1_c`), and the full proof as a second citation for `rondigs_second_stem` and `rondigs_second_stem_vanishing`.
- New base $\operatorname{Spec}\mathbb{Z}_{(p)}$, $p>5$, in the motivic stable atlas, with Röndigs 2026's results there (Theorems 4.5, 5.2): the negative Milnor–Witt stems vanish, $\pi_{w,w}$ is the naive Milnor–Witt K-theory of $\mathbb{Z}_{(p)}$ (the Witt group for $w>0$, $\mathrm{GW}(\mathbb{Z}_{(p)})$ for $w=0$), and the first stem surjects onto $\pi\mathbf{kq}$. New symbol `KMW_naive`.
- Błaszczyk–Marzantowicz–Singh, *Equivariant maps between representation spheres* (Bull. Belg. Math. Soc. Simon Stevin 2017,
  arXiv 1704.01656v2): the first rule of the $C_2$-equivariant unstable atlas, $\pi^{C_2}_{a,b}(S^{p,q})=0$ when $a-b<p-q$ and $a<p$
  (equivariant obstruction theory; new technique `equivariant_obstruction_theory`), 80 cells of the grid.
- Guillou–Isaksen, *The Bredon–Landweber region in $C_2$-equivariant stable homotopy groups* (arXiv 1907.01539v1): a note on why
  the geometric fixed points of $\pi^{C_2}_{n,n}$ hit only $2^{f(n)}\mathbb{Z}$ (Landweber's theorem, conjectured by Bredon), shown on the
  coweight-zero cells of the $C_2$ stable atlas.
- Dugger–Isaksen, Table 1 continued (arXiv 1603.09305v1, after Araki–Iriye): 39 more $C_2$-equivariant stable stems ($7\le s\le11$,
  $-3\le s-w\le4$, and the coweight-4 row), and the rule $\pi^{C_2}_{s,w}=0$ for $s<0$, $s<w$ (fixed points are an isomorphism in negative
  stems); the $C_2$ stable grid goes from 61 to 6 empty cells.
- Yavuz, *$C_2$-equivariant orthogonal calculus* (thesis, arXiv 2408.15891v1) and Szymik, *A stable approach to the equivariant
  Hopf theorem* (Topology Appl. 2007, arXiv 2002.04880v1): the equivariant Freudenthal suspension theorem as map rules on $C_2$
  stabilization (isomorphism for $a\le2p-2$, $a-b\le2(p-q)-2$, $a-b\le p-2$; onto at the edge), the fixed point map an isomorphism
  for $b=0$, and $[S^{n+\sigma},S^{n+\sigma}]^{C_2}=\mathbb{Z}^2$ ($n\ge3$); new technique `equivariant_freudenthal`. 352 more cells
  of the $C_2$ unstable grid (80 to 432 with a value).
- Błaszczyk–Marzantowicz–Singh (arXiv 1704.01656v2), Theorem 3.1 once more: the $C_2$ fixed point map
  $\pi^{C_2}_{a,b}(S^{p,q})\to\pi_{a-b}(S^{p-q})$ is an isomorphism for $a<p$ and onto for $a=p$ (relative equivariant obstruction
  theory), and $\pi^{C_2}_{a,b}(S^{q\sigma})=0$ for $a>b$ when $b=0$ or $a<q$. 38 more cells of the $C_2$ unstable grid (432 to 470).
- Asok–Bachmann–Hopkins, *On P¹-stabilization in unstable motivic homotopy theory* (arXiv 2306.04631v3, Theorem 6.3.3): the
  first map rules on $\mathbb{P}^1$-stabilization. Over a field of characteristic $0$, for $p-q\geq2$ and $q\geq2$,
  $\pi_{a,b}(S^{p,q})\to\pi_{a-p,b-q}(\mathbb{1})$ is an isomorphism for Milnor–Witt stem $m\leq\min(p-q,q)-2$ and onto one stem
  higher (`abh_p1_freudenthal_iso`, `abh_p1_freudenthal_edge`); 211 unstable cells now carry the stable value.
- Morel, *$\mathbb{A}^1$-algebraic topology over a field* (Lemma 2.36, Remark 5.42): the twisted spheres $S^{q,q}=\mathbb{G}_m^{\wedge q}$,
  $q\geq2$, are discrete, so all their cells of positive simplicial degree vanish, and so do the contractions $\pi_{b,b}$ for
  $b>q$ (`gm_smash_discrete_vanishing`, `gm_smash_higher_contractions`); 252 cells on the pages $S^{2,2}$ to $S^{7,7}$.
- Morel, *$\mathbb{A}^1$-algebraic topology over a field* (Remark 5.42): the contractions $\pi_{1+b,b}(S^{1+i,i})$, $i\geq3$,
  $b\geq1$, of the unknown fundamental sheaf of $S^1\wedge\mathbb{G}_m^{\wedge i}$ are open; each maps onto $\KMW_{i-b}$
  (`pi1_s1_gm_contractions_open`, 45 cells).
- Asok–Bachmann–Hopkins (arXiv 2306.04631v3, Theorem 7.2.2(3)) carried along simplicial suspension (Asok–Wickelgren–Williams,
  Theorem 3.2.1): over a field of characteristic $0$ the first Milnor–Witt stem of $S^{s+d,d}$, $s\geq4$, $d\geq2$, is an extension
  of $\GWsh^{d-r}_{d+1-r}$ by $\KM_{d+2-r}/24$ for $d-3\leq r\leq d+2$ (`abh_first_stem_suspended`, 137 cells).
- Asok–Wickelgren–Williams's Conjecture 5.2.10 (`aww_punctured_first_stem_conjecture`) restricted to $i=0$: printed as $\pi_n(S^{(n-1+i)+n\alpha})$ for all $i\geq0$, it contradicts Morel's connectivity and his computation of the first stem for $i\geq1$ (found by lane E's cross-check).
- Ananyevskiy, Levine and Panin, *Witt sheaves and the η-inverted sphere spectrum* (arXiv 1504.04860v1), read: a note
  "Torsion off the zero line — motivic Serre finiteness" on the motivic stable stems (torsion for Milnor–Witt stem ≠ 0 and
  weight ≥ 0; rationally the η-inverted sphere is the Witt sheaf; non-torsion for 0 > s > w in characteristic 0).
- Röndigs, *On the η-inverted sphere* (arXiv 1602.08798v3), read: a note "What survives when η is inverted" on the
  motivic stable stems (the Witt ring on the zero line, nothing in Milnor–Witt stems 1 and 2 over every field of
  characteristic ≠ 2, the input to Röndigs–Spitzweck–Østvær's first line).
- Asok and Fasel, *Toward a meta-stable range in A¹-homotopy theory of punctured affine spaces* (Oberwolfach report,
  June 2013), read: cited as the original of the conjecture on $\pi_n(\mathbb{A}^n\smallsetminus0)$, $n\ge4$
  (Conjecture 7) and for the announced surjectivity of the degree map after $(n-3)$-fold contraction (Theorem 3), on the
  conjecture family of Asok–Wickelgren–Williams.
- Stable connectivity of the motivic sphere (`motivic_stable_vanishing`) now cites sources that cover finite fields:
  Hogadi–Kulkarni (arXiv 1612.09393, Gabber's presentation lemma over finite fields) and Druzhinin (arXiv 1911.05014,
  stable connectivity over any field and over a base); previously only a characteristic-0 statement was cited.

## 2026-12-04 (night) — Lean for every item (SPEC §15, M8)

- `scripts/atlas/lean.py` renders a Lean statement for every entry, table cell, family, rule and map rule in all atlases, from the typed domain: 191 theorems (was 4), all checked by `lake build` and audited. The classical unstable atlas is stated against mathlib's homotopy groups of the unit sphere (`π₅(S³) ≅ ℤ/2` is `Nonempty (Additive (SpherePi 3 5) ≃+ ZMod 2)`) and needs no placeholder; the other atlases get placeholders per kind in `Core.lean` (`StablePi`, `StableStem`, `C2StablePi`, ...), values become `ℤ`, `ZMod n`, products, `ModN` and `IsExtension`.
- Families and rules are theorems quantified over ℤ with their `where` conditions as hypotheses; map rules say that a placeholder homomorphism is bijective, injective, surjective or split.
- Symbols carry their Lean rendering (`lean`, checked by E053). E071 now asks the generator. Six items have no statement yet (TODO).
- The publisher commits the Lean statements of accepted items together with `data/atlas.yaml`, so CI's `sync_lean_stubs --check` stays green after a contribution.
- Fixed on the way: `site/deploy-app.sh` shipped `scripts/atlas/` but not `fmt_atlas.py` and `validate_atlas.py`, which `apply_contribution` imports, so applying a contribution would have failed on the server (the write path there is still off); they ship now, with `sync_lean_stubs.py`, and a test imports the service from a copy of exactly the allowlist.

## 2026-12-04 (night) — typed domain and contracts (SPEC §15, M7)

- `scripts/atlas/domain.py`: after every clean validation the atlas is built into frozen dataclasses (entries, tables and cells, families, rules, map rules, notes, bases, maps, atlases; values with their terms) whose construction checks what the validator must already have established (ids unique, references resolved, indices of the kind, well-formed terms); a failure is a validator bug, not a finding.
- `deal` contracts on the core: terms (render and parse round trip, normal form well-formed and idempotent, `compare` symmetric, prime decomposition), expressions (only the allowed names are read), `transform` (target indices, stabilization keeps the stem), `weaker`, `resolve` (each pick is the best candidate on its base), `apply_contribution` (items not named keep their values), Lean blocks (the proof region comes back unchanged). Hypothesis property tests feed them (`tests/test_contracts.py`, `tests/test_domain.py`; 203 tests in all). `deal.has`/`deal.pure` are not used: they swap `sys.stdout` and `socket` process-wide.
- Found by the property tests: an opaque extension tensored with ℤ/n produced a malformed term. Normal forms now also split extensions that must split (free quotient, or coprime finite orders) and send `A/1` to 0. The browser bundle is unchanged.

## 2026-12-04 (night) — code quality, and values as terms (SPEC §15, M5–M6)

- Python follows the EiPy notes' standards: ruff (E, F, I, UP, B; line length 80) and mypy `strict` on every file, both in `check.sh` (so the pre-push hook) and CI; `.python-version`; ruff 0.17.6 and mypy 2.4.1 pinned. The mechanical reformat is its own commit (`03f2072`). No `# type: ignore` and no `cast` anywhere.
- Values are terms (SPEC §15.2, `scripts/atlas/terms.py`): the `plain` notation is parsed (sums, extensions `A . B`, quotients `A/n`, powers, `?`, and symbols from the vocabulary), with a normal form for the finitely generated part. New `vocabularies.symbols` for named groups and sheaves and for references to cells of other atlases (`pi^s_k`, `stable pi_{a,b}`). All 185 values parse; the browser bundle is unchanged.
- W063 and W065 compare groups instead of strings (`Z/24 + Z/3` equals `Z/8 + Z/3 + Z/3`; `pi^s_3` is resolved to its cell's value); new W066 (values that cannot be compared), W067 (a value that is not a term), E053 (a broken symbol pattern).

## 2026-12-04 (night) — UX review: a shorter drawer, a visible sphere selector, empty atlases explained

- From a UX review of staging (SPEC §13.9). The drawer puts "In other atlases" right after value and source, grouped by atlas and map, at most three links per atlas with the rest (and every link with nothing recorded about its map) behind "+N more"; notes collapse to title and first sentence; title and Close stay at the top. The drawer of $\pi^s_3$ shrinks from about 4,700 to about 2,200 px. Items are named by title instead of internal id in the drawer and on entry pages, `/open/`, `/refs/`, `/lean/` and technique pages (id as tooltip).
- Paged atlases: the sphere selector moves from a clipped table at the bottom of the sidebar to a popover next to the $S^{p,q}$ heading, naming each sphere, with its count of cells with a value as secondary text.
- `/c2-unstable/` and `/etale/` say that nothing is catalogued yet; home cards count cells with a value (classical unstable 97, not 150) and say "1 result". The grid caption says what the source table covers and links to the conventions; technique pages link to the atlases with the technique highlighted.
- Phone width: the console folds to one line, legend items wrap (no sideways scroll at 375 px), grid row and column numbers are sticky. Small fixes: no scrollbar on the drawer's value, 𝔾ₘ instead of "G_m" in a technique label, plain labels with Unicode sub- and superscripts (π₃,₂(𝟙)), coordinates in one order in every atlas (group, then sphere; no "row"), one row per open cell on `/open/` with all its bases and no "conjecture conjecture", clearer wording in the Toda table's statement, wild guesses marked ⚂ instead of ‽. Three new Playwright smoke tests (drawer order, sphere selector, phone width).

## 2026-12-04 (night) — search metadata (SEO audit, minor fixes)

- Titles and meta descriptions say what a mathematician would search for: "Motivic unstable homotopy groups of spheres", "Homotopy groups of S^{2,1}, motivic unstable", "π_{5,3}(𝔸²∖0) over ℂ" (indices keep their braces; σ and ≠ no longer vanish, so the C₂ pages of $S^2$ and $S^{2\sigma}$ have different titles). Item descriptions name the value, status, atlas and first source with its locator. The home title is "Atlas of Spheres: homotopy groups of spheres, with sources" instead of "Atlases".
- schema.org JSON-LD: the home page describes the atlas as a `Dataset` (CC BY 4.0, `atlas.json` as download, author, version and date); entry, family, table, rule and sphere pages carry a `BreadcrumbList`. Open Graph title, description and URL on every page.
- The sitemap lists only pages that are their own canonical (no longer `/motivic-unstable/` and `/c2-unstable/`, whose canonical is their default sphere) and none of the utility pages; `/contribute/`, `/submissions/` and the vote lists are `noindex` once public; the 404 page has no canonical to the non-existent `/404/`. The public `robots.txt` also disallows `/api/` and `/mod/`. Staging is unchanged (everything `noindex, nofollow`, robots.txt disallows all).
- The two most used KaTeX fonts are preloaded on pages with formulas (`katex.min.css` uses `font-display: block`). The home page's atlas cards are `h3` under "The atlases".
- `web/build.mjs` takes absolute `--out`/`--env`/`--bundle` paths (they were joined onto the repository) and refuses an output folder that contains the repository. The build now fails on invalid JSON-LD, duplicate titles, descriptions outside 50–170 characters, canonicals to non-canonical pages and a sitemap that is not exactly the indexable pages; one more smoke test.

## 2026-12-04 (night) — the selected cell is kept and carried across atlases

- Explorer (SPEC §13.8): a clicked cell stays framed (orange, light and dark), with its row and column numbers; the selection lives in the URL (`#cell=` with the drawer, `#sel=` without; Escape closes the drawer, Escape again clears). The console's atlas buttons then open the corresponding cell, chosen from the cell's recorded links (round trip first, then the map from the base shown, stabilization before realizations, same value, smallest indices: $\pi^s_3$ goes to $\pi_8(S^5)$), with the drawer if it is open; hovering outlines that cell in the preview. No link, no correspondence. Nothing stored in the browser: the reached-from cell rides in the URL. Unit test for the ranking, Playwright smoke test for the round trip.
- From the UX review of staging: links to other atlases (drawer and console) now open them over the right base (`?base=C` for $\pi^s_3\to\pi_{3,1}(\mathbb{1})=\mathbb{Z}/24$ instead of "nothing catalogued" over a perfect field; ℝ for real realization; the base shown here for stabilization); a clicked cell's address is in the URL and "Copy link" in the drawer copies it; console previews wait 250 ms of hovering (no accidental previews on the way to the grid) and the heading says "Preview" with the previewed atlas.

## 2026-12-04 (night) — interpretation notes: framed manifolds, K3, Arf, exotic spheres

- Four **interpretation** notes (SPEC §13.7), shown under "What it means" in the drawer (numerology stays under "Why this number?") and on `/notes/`: Lie groups with their left-invariant framing as generators of the low stems via Pontryagin–Thom (Freed, *Bordism: Old and New*, Lecture 5); Atiyah's K3 argument for $24\nu=0$ (same lecture); the twisted circle and the Arf invariant in stems 1 and 2, leading to the Kervaire invariant and dimension 126 (Mondal 2025, Isaksen–Wang–Xu); exotic spheres, where the numerators of $\zeta(1-2k)$ give $|\Theta^{bp}_{4k-1}|=28, 992, 8128$ while the denominators give the image of J (Kervaire–Milnor as stated by Isaksen–Wang–Xu, Theorem 1.5). All `citation_checked`; log in `docs/VERIFICATION.md`.

## 2026-12-04 (night) — notes: why 24, 240, 504, 480, 264

- New item kind **notes** (SPEC §13.7), short explanations attached to cells, shown under "Why this number?" in the drawer and on the new page `/notes/`. Three numerology notes on the image of J in the classical stable stems 3, 7, 11, 15 and 19: the orders $a_n$ and their prime rules ($264=2^3\cdot3\cdot11$), why Bernoulli numbers appear (the e-invariant, Hatcher's *Vector Bundles and K-Theory*, Theorems 4.7 and 4.9), and the link to $\zeta(1-2n)$ ($\zeta(-1)=-1/12$ and 24, Baez's Rankin lecture). The first two `citation_checked`, the third `unverified` (Euler's formula not read at a locator). Same brevity rules as technique summaries (E046, at most 160 words).

## 2026-12-04 (night) — every cell can be opened

- Cells with nothing catalogued and no link to another atlas (e.g. $\pi^s_{20}$) were left out of the page data and could not be clicked. Now every cell of the display window is in the bundle (6228 instead of 5896) and opens the drawer ("nothing catalogued in this atlas yet", and "Add information" where the write path is on). Smoke test added. Pages grow by at most 3 KB compressed.

## 2026-12-04 (night) — wider tables

- Every atlas's display window grows by one or two steps (SPEC §11a): motivic unstable to $p\le14$, $q\le7$, stems to 4, weight shifts to 4; $C_2$ unstable to $p\le8$, $q\le4$; motivic stable to stem 4 and weights $-5..6$; $C_2$ stable to stem 4 and weights $-6..10$; classical unstable and étale to $n\le10$, $k\le13$; classical stable to stem 21. 5896 cells instead of 2965. New cells beyond the sources stay empty, marked "nothing catalogued"; families and the Freudenthal range fill what they cover (e.g. $\pi_{17}(S^{10})=\mathbb{Z}/240$). The open cells grow from 36 to 45 only because the open family `pi1_s1_gm_open` and the conjecture `af_p1_smash_stable_conjecture` reach more cells. Compressed atlas pages grow by at most about 40% (largest: motivic stable, 77 KB gzipped).

## 2026-12-04 (night) — technique summaries

- Every technique page has a brief summary ("In brief"), written by Claude from the cited passages of its sources, read the same day (Morel's manuscript, Asok–Fasel 2014 and 2015, Asok–Bachmann–Hopkins, Röndigs–Spitzweck–Østvær 2019 and 2024, Dugger–Isaksen), with a locator for each source and a verification badge. The validator keeps them brief and their quotations short (new code E046: at most 90 words, at most two quotations of at most 15 words, a locator on every citation). Log in `docs/VERIFICATION.md`.

## 2026-12-04 (late night) — first values from the literature campaign

- **Motivic stable 2-line**, from Röndigs–Spitzweck–Østvær, Duke 2024 (read as arXiv v1): $\pi_{6,4}\mathbb{1}\cong\mathbb{Z}/2$ (Theorem 1.2), $\pi_{3,1}\mathbb{1}\cong K^M_3/2\oplus\mu_{24}$ over fields of characteristic 0 (§1 after Theorem 1.2), and over $\mathbb{C}$ the value $\mathbb{Z}/24$ with complex realization an isomorphism onto $\pi^s_3$ (Lemma 5.9). Proposed by the campaign's reader, read at the PDF by Claude (Opus), all `citation_checked`; log in `docs/VERIFICATION.md`.

## 2026-12-04 (late night) — literature campaign tooling

- **Literature campaign** (`research/literature/README.md`, `scripts/lit.py`): a resumable, best-first reading programme over seed authors, their coauthors and the authors they cite. Crawls arXiv (3 s between requests), queues papers by depth, relevance, keywords and citations, fetches PDFs into a cache outside the repo, and checks every reading mechanically: quotes must occur in the extracted text (their PDF page is recorded), drafted entries are `unverified` only and must validate as a contribution, and conflicts with the atlas go to Konrad. Reading runs in the subagent `literature-reader` (Sonnet, medium effort); `/literature` runs one session. The seeds and all campaign data stay local and gitignored (Konrad); a verifier reads each proposal at its locator before it is applied.

## 2026-12-04 (late night) — console design, deployed to staging

- **Console above every explorer** (Konrad's idea, then "tone it down"): rows of rounded buttons for the atlas, the base and sections/sheaves replace the breadcrumb. Hovering shows the view at once, another atlas included; clicking keeps it. Sections are the default view; the home page opens on the classical unstable atlas, with the atlas cards below.
- **Wild guesses**, a button that only works by hovering: every cell without a known value shows what another atlas has there, as if the map between were an isomorphism (a recorded conjecture first; ℤ/2 when nothing links). Hatched, italic, marked ‽ and counted as "not mathematics".

## 2026-12-04 (night) — site deployed without the write path; server role applied with the switch off

- **Reader contributions and expert votes** (SPEC §14). Every result and every cell has **Add information**: a form prefilled with atlas, cell, base and item, all editable, where a reference and a description suffice. Submissions go to a moderation queue (`/mod/`, behind basic auth) and are listed on `/submissions/` (metadata while pending). In moderation, **Draft with Claude** sends the submission to Claude Opus 5.5, which reads the cited source and proposes a contribution in YAML; the moderator edits, validates (findings and diff) and accepts. A publisher process commits accepted contributions to GitHub and rebuilds the site. Claude calls are capped at $5 per day through a ledger that books the worst case first.
- **Expert votes**: ✓ confirm and ⚑ doubt with counts on every entry, family, table value, rule and map rule; one vote per browser (random token, hashed on the server); `/votes/confirmations/` and `/votes/doubts/`; moderators resolve doubts with a public comment.
- `scripts/apply_contribution.py`: apply a contribution file to `data/atlas.yaml` (canonical position, format, validate). `service/`: web, moderation, drafting, publisher, local dev runner with a fake Claude.
- Privacy notice and Impressum describe the write path (local storage only after a vote, what is public when, Claude API, e-mail deleted six months after the decision).
- Hardening after comparing with the sibling projects: at most 16/8 handler threads and a 30 s socket timeout per connection (compete's pattern), rate limits count IPv6 clients per /64 (hAInrich2 D26), a doubt's reason stays private until a moderator publishes it, and accept refuses a contribution that marks an item above `unverified` unless the moderator states what was read; that statement goes into `docs/VERIFICATION.md` with the commit. The smoke test checks that nothing is stored in the browser before the first vote.
- Moderation listens on a socket file (`service.mod --socket`), so other services on the server cannot reach it past basic auth; `site/deploy-app.sh` delivers the service code and its hashed, wheel-only dependencies (`service/requirements.txt`, kept equal to `uv.lock` by a test) and restarts the three units. Server patch `0003` updated to both.
- Licence of contributions (Konrad): senders are at least 18 and dedicate descriptions, values and doubt reasons to the public domain under CC0 1.0; consent version 2 in the form, next to the doubt reason, in the privacy notice, About and Impressum; stored per submission and per reason.
- `SPHERES_WRITE=0` builds the site without the write path (no vote buttons, no "Add information"), for a server that has no `/api` yet; `site/deploy.sh` in files mode refuses any other tree. Found by the live smoke: the first deploy of these pages asked `/api/votes` under a CSP that forbids it.
- `site/deploy.sh`: `DEPLOY_MODE=rebuild` (the server builds `origin/main`) for when the publisher runs; the upload mode now refuses a tree whose `data/` differs from `origin/main`.

## 2026-12-04 (evening)

- **Atlas of Spheres**: schema 2, a family of seven atlases (motivic, classical and $C_2$, unstable and stable, plus étale) joined by 15 maps. Tables and map rules as new item kinds; values carried across proved isomorphisms; W065 when two atlases disagree across one.
- New sourced data: Hatcher's tables after Toda (unstable $n\le8,i\le12$; stable stems $\le19$), Freudenthal; Morel's stable zero line and Röndigs–Spitzweck–Østvær's first stem; Dugger–Isaksen's comparison theorem and part of their Table 1 (Araki–Iriye); Quick's étale realization of spheres.
- Site: home with all atlases, explorers per atlas, cell links to other atlases (also as `#cell=` addresses), `/maps/`, `/open/`; About and Conventions rewritten.
- Impressum: the address lines showed as `<br>` text; fixed, and the build now fails on escaped tags. Citation box: sources first (with `\cite[locator]`), then the atlas page without a `note` field.

## 2026-12-04 (later)

- DNS for `spheres.konradvoelkel.com` live: A, AAAA and the Fastmail MX pair, applied from the server repo.
- Server role `spheres` applied: HTTPS, strict CSP, `noindex`.
- First deploy: https://spheres.konradvoelkel.com live as staging, dataset `498ae0f`. The Playwright smoke can now run against a live origin (`SMOKE_BASE_URL`, optional `SMOKE_PIN_IP`).

## 2026-12-04

- Specification v0.2 (`SPEC.md`) with the decisions of the day.
- JSON Schema, validator (35 codes), formatter, Python tests.
- Seed atlas read against Morel (author manuscript), Asok–Fasel (Duke 2014, JAMS 2015, ICM survey), Asok–Bachmann–Hopkins (v3) and Hatcher; log in `docs/VERIFICATION.md`.
- Static site (explorer, entry/family/rule pages, techniques, references, projection, Lean roadmap), build and deploy scripts, Playwright smoke.
- Lean 4 statement registry against placeholders, sync script with axiom audit, CI workflow.
