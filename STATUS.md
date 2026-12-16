# Status

What exists, what is checked, what is not. The numbers below are generated from `data/atlas.yaml` by
`scripts/status_numbers.py` (`tests/test_status_numbers.py` fails when they are stale). What happened when is
in `CHANGELOG.md` and in git; open tasks are in `TODO.md`.

## The data in numbers

<!-- status-numbers:begin -->
| What | Count |
|---|---|
| Atlases | 8: motivic_unstable, motivic_stable, eta_periodic, classical_unstable, classical_stable, c2_unstable, c2_stable, etale |
| Entries | 98 (proved 74, open_unknown 24) |
| Families | 141 |
| Tables | 41, with 2066 values |
| Rules | 25 |
| Maps | 16 |
| Map rules | 46 |
| References | 242 (7 not yet seen) |
| Techniques | 29 |
| Notes | 64 (interpretation 30, beyond 18, numerology 16) |
| Problems | 20 (proved 9, partly 6, open 4, refuted 1) |
| Errata | 58 (resolved 55, open 3) |
| Efforts | 118 (formalization 96, tool 22; 45 partly unconfirmed) |
| Formalization targets | 18 |
| Lean statements | 2170 generated, 108 items skipped (localized 76, open 18, symbol 9, map 2, qualifier 2, expression 1) |

Verification levels (`verification.level`, docs/VERIFICATION.md):

| Section | `citation_checked` | `unverified` |
|---|---:|---:|
| Entries | 97 | 1 |
| Families | 139 | 2 |
| Tables | 40 | 1 |
| Rules | 25 | 0 |
| Map rules | 45 | 1 |
| Maps | 16 | 0 |
| Notes | 58 | 6 |
| Problems | 20 | 0 |
| Errata | 58 | 0 |
<!-- status-numbers:end -->

## What exists

| Part | What it is | Checked by |
|---|---|---|
| `SPEC.md` v0.3 | the specification: conventions (§1), data model (§2), the family of atlases (§13), write path (§14), contracts and Lean (§15) | Konrad's decisions, dated in the text |
| `data/atlas.yaml`, `schema/atlas.schema.json` | the single source of truth, schema 2 | the validator; `scripts/fmt_atlas.py --check` |
| `scripts/validate_atlas.py`, `scripts/atlas/` | schema, references, index sanity, status logic, cell consistency, cross-atlas comparison (W065 and the localized comparisons), values as terms, a typed domain with contracts | `tests/test_codes.py` (one mutation per finding code), the other `tests/test_*.py`; the real atlas is clean with `--strict` |
| `scripts/build_browser_data.py` | the bundle: cells per atlas and page, transport along isomorphisms and completions, links between atlases, the coefficients' structured form | Python tests on the bundle and the transport |
| `web/` | the static site: one explorer per atlas (console with atlas, base, coefficients and level; drawer, with a wild guess for a cell without a known value; selection carried across atlases), item pages, `/maps/`, `/open/`, `/lean/`, `/tools/`, `/tables/`, `/notes/`, `/dissent/`, `/refs/`, text pages (with `/news/`, what's new); the release or "Unreleased" and the commit in every footer; "Cite this cell" in the drawer and the same `@misc` on item pages and About; per atlas a Source / Reliability / Completeness box; `atlas.json` with release, commit and build date; `/data/` with every cell as JSON, one file for all atlases and one per atlas, and each page's raw data, schema-checked (`tests/test_export_cells.py`, `tests/test_export_pages.py`), readable from other sites (CORS); "Download raw data [JSON]" and "Download PDF" (print layout) at the end of every page; with the write path also `/contribute/`, `/submissions/`, `/votes/` | Node unit tests (`web/test/`), Playwright smoke (`web/e2e/`), the build's own checks (links, scripts, escaping, titles, descriptions, canonicals, sitemap, JSON-LD, no page above 2 MB, every plain-HTML formula read as KaTeX reads it); looked at in light, dark and phone width |
| `lean/` | `Core.lean` the notions of the motivic atlases (definitions; no placeholder is left); `BousfieldKan.lean` the homotopy groups of the completed spheres (étale atlas); `TauCeti.lean` the classical objects on TauCeti (homotopy groups of spheres, stable stems, stabilization); `Equivariant.lean` the unstable $C_2$ groups of representation spheres and the fixed-point map, `RepSphereSmash.lean` the smash of representation spheres, `EquivariantSmash.lean` and `EquivariantHomotopy.lean` their identification with homotopy classes of maps, the group law and the underlying map, `EquivariantSuspension.lean` the trivial and sign suspensions, `EquivariantStable.lean` the $C_2$ stable stems as their colimit; `EquivariantFixedPoints.lean` their fixed-point map to the classical stable stems; `SmoothNisnevich.lean` the abelian Nisnevich sheaves on smooth $k$-schemes (`AbSheaf`) and their operations; `SmFtSite.lean` the essentially small site of smooth schemes of finite type; `MotivicSpace.lean` the pointed motivic spaces (simplicial presheaves on it) and spheres $S^{p,q}$; `GmProduct.lean` the functor $\mathbb{G}_m\times-$ on the site; `MotivicFibrant.lean` the maps $J$ whose injective objects are the motivically fibrant spaces (closed under $\mathbb{G}_m\times-$), and the fibrant replacement by the small object argument; `MotivicHomotopy.lean` the homotopy sheaves $\pi_{a,b}$ for $a\ge b+1$ from it, `MotivicHomotopySet.lean` the sheaves of sets for $a\ge b$ and `MotivicPoint.lean` the point as a first value; `MilnorSymbols.lean` the sheaf of Milnor symbols (not the placeholder `KM`) and why it is not $\mathbf{K}^M$ over $\mathbb{F}_2$; `MilnorUnramified.lean` the unramified Milnor K-groups of an integral scheme with their restriction along dominant morphisms that keep codimension at most one (no closed immersions, so not `KM` yet); `MilnorSections.lean` the same for schemes with several components, as a presheaf on the smooth $k$-schemes with flat morphisms; `MilnorNisnevich.lean` its sheaf condition for Nisnevich coverings of schemes with regular local rings (separated, and compatible sections glue); `MilnorSheaf.lean` the Nisnevich topology on the smooth $k$-schemes with flat morphisms and the sheaf `unramifiedMilnorSheaf` there (Morel's Proposition 1.8; not `KM`, no closed immersions); `MilnorSpecialization.lean` the specialization of unramified classes in codimension one (Morel's (D3) and (A3)) and the restriction of a section to the generic points of a scheme mapping into codimension at most one (not known to be unramified: his (A4)); `MilnorKM.lean` the definition `KM` (that sheaf on flat morphisms, zero in negative degrees) and its sections over the field; `MilnorComparison.lean` the restriction of sheaves to the flat morphisms and the comparison from the sheaf of symbols to `KM` (an isomorphism exactly when the symbols map locally bijectively to the unramified classes, the Gersten statement, not proved); `MilnorWitt.lean` the Milnor–Witt K-theory ring by Morel's presentation, his Lemmas 2.5 and 2.7, the groups $K^{MW}_n$ for every integer $n$, and Serre's extension of a ring with a sign involution; `MilnorWittResidue.lean` the residue and the specialization of Milnor–Witt K-theory at a discrete valuation (Morel's Theorem 2.15 by Serre's method), his Lemma 2.19 for extensions of valuations, and the unramified classes; `UnramifiedSheaf.lean` Morel's Proposition 1.8 for any theory of unramified classes on fields (`UnramifiedTheory`: sections, presheaf on the flat morphisms, Nisnevich sheaf, sections over the field); `MilnorWittSheaf.lean` the definition `KMW` (the unramified sheaf of Milnor–Witt K-theory on flat morphisms, every integer degree) and its sections over the field; `MilnorWittGrading.lean` the grading ($K^{MW}_*(R)$ is the direct sum of its degrees; the residue lowers the degree by one); `MilnorWittToMilnor.lean` the map $K^{MW}_*(R)\to K^M_*(R)$, surjective with kernel generated by $\eta$ (Morel's Remark 2.2), compatible with the residues; `MilnorWittComparison.lean` the map of sheaves `kmwToKM k n : KMW k n ⟶ KM k n`; `QuillenK.lean` Quillen's K-groups of an exact category, $K_n(E)=\pi_{n+1}(BQ(E))$ on TauCeti's Q-construction, with the map of an exact functor; `KRing.lean` the K-groups of a ring, $K_n(R)$, a functor on the commutative rings by extension of scalars; `VectorBundleExact.lean` the exact category of vector bundles on a scheme and its K-groups as a presheaf; `VectorBundleSheaf.lean` their essential smallness and the Nisnevich sheaves of the K-groups; `MilnorWittForms.lean` Morel's Lemma 2.10 with 2 invertible ($GW(F)\cong K^{MW}_0(F)$, $W(F)\cong K^{MW}_n(F)$ for $n<0$, with TauCeti's rings of forms and Witt's chain theorem); `WittSheaves.lean` the definitions `GW` and `WittSheaf` ($\mathbf{K}^{MW}_0$ and $\mathbf{K}^{MW}_{-1}$ on flat morphisms) and their sections over the field; `MilnorImproved.lean` Kerz's improved Milnor K-theory (the rings $A(t)$, $A(t_1,t_2)$, the kernel, its Nisnevich sheaf `KMImproved` on all morphisms, the map from the sheaf of symbols) and its comparison with `KM` as a statement (`ImprovedIsUnramified`, Kerz 2010, Proposition 10 (8); not proved); `MilnorPointwise.lean` the sheaf of Milnor symbols up to pointwise vanishing (its own object, not `KM`); `MotivicCotensor.lean` cotensors of motivically fibrant spaces by simplicial sets (path objects); `MotivicLoops.lean` pointed mapping spaces and the loop object $\Omega^{2,1}$ of a motivically fibrant space; `MotivicSuspension.lean` (with `PointedZero.lean`) the map $R E\to\Omega^{2,1} R E'$ of a map $S^1\wedge E\wedge\mathbb{G}_m\to E'$ (a chosen extension to the fibrant replacement); `ForTauCeti/AlgebraicTopology/KanComplex/Fibration.lean`, `PointedPaths.lean`, `MotivicLoopsPi.lean` the map $\pi_{n+1}(\Omega^{2,1}Z)\to\ker(\pi_{n+2}Z(\mathbb{G}_m\times-)\to\pi_{n+2}Z)$ by the path fibration of a pointed Kan complex; `MotivicSuspensionMap.lean` the suspension map $\pi_{a,b}(E)\to\pi_{a+2,b+1}(E')$ of a map $S^1\wedge E\wedge\mathbb{G}_m\to E'$ on the presheaves of groups; `MotivicStable.lean` the stable sheaf $\pi_{s,w}(\mathbb{1})$ as the colimit along these maps for the spheres (`StablePi`), on the spheres as smash powers of the circle $\Delta[1]/\partial\Delta[1]$ (`PointedCircle.lean`); `MotivicLiftUnique.lean` that the suspension map does not depend on the chosen extension to the fibrant replacement (`ForTauCeti/AlgebraicTopology/KanComplex/PathHomotopy.lean`: maps of Kan complexes joined by a path agree on $\pi_{n+1}$), and `PointedLoops.lean`, `MotivicLoopsPi.lean` that its second half is an isomorphism $\pi_{a,b}(\Omega^{2,1}Z)\cong\pi_{a+2,b+1}(Z)$ (based maps from the circle are the fibre of the path fibration; the homotopy fibre of $Z(\mathbb{G}_m\times V)\to Z(V)$ has the kernel of the restriction as its homotopy groups); `MotivicSpectrum.lean` the $S^1\wedge\mathbb{G}_m$-spectra, $\pi_{s,w}$ as a functor on them and the sphere spectrum, of which `StablePi` is the homotopy sheaf by definition (`MotivicNaturality.lean`: the suspension map is natural), and $\mathrm{SH}(S)$ as the localization of the spectra at the $\pi_{*,*}$-isomorphisms, to which the homotopy sheaves descend (a definition; no structure on it yet); `MotivicStabilization.lean` the suspensions by $S^1$ and by $\mathbb{G}_m$ one at a time and the stabilization $\pi_{a,b}(S^{p,q})\to\pi_{a-p,b-q}(\mathbb{1})$ (`motivicStab`, the atlas map `stab_motivic`); `EtaMotivic.lean` multiplication by $\eta$ on the presheaves behind $\pi_{a,b}$ and the sheaves $\pi_m(\mathbb{1}[\eta^{-1}])$ (`EtaPeriodicPi`), `ForTauCeti/AlgebraicTopology/KanComplex/Commutative.lean` that $\pi_n$ of a Kan complex is commutative for $n\geq2$; one generated statement per item or table cell that can be stated; 30 classical proofs from TauCeti, the rest `sorry`; TauCeti pinned to a nightly tag, mathlib through it | `lake build`; `scripts/sync_lean_stubs.py --check`; the axiom audit (`--status-from-lean`); `tests/test_lean_*.py` |
| `efforts`, `formalization_targets` | formalizations and computational tools elsewhere, each checked against its sources on a date; targets for autoformalization; on `/lean/` and `/tools/` | `tests/test_efforts.py`, E090 |
| `service/` | the write path (SPEC §14): public API, moderation with Claude drafts, publisher, local dev runner | `tests/test_service.py` (fake Claude only), Playwright write-path tests against `service.dev`, Caddy in a container in front of `service.mod` |
| `scripts/lit.py`, `research/literature/` | the literature campaign: crawl, triage, read, mechanical checks, proposals; campaign data local and gitignored | `tests/test_lit.py` (offline) |
| `scripts/frontier.py` | the unknown cells ranked for a literature search | `tests/test_frontier.py` |
| `scripts/apply_contribution.py` | applies a contribution file to `data/atlas.yaml` | `tests/test_service.py`, fixture `tests/fixtures/contribution_ok.yaml` |
| `site/` | build, quick check, deploy (`DEPLOY_MODE=rebuild`: the server's publisher builds `origin/main`; `files` uploaded the static tree before the write path), delivery of the service code (`deploy-app.sh`) | `./check.sh` (CI and pre-push hook); live smoke after each deploy |

## What is live

The site at `spheres.konradvoelkel.com` is public and indexed since 2026-12-07, with the write path on since 2026-12-06 (server TODO
B57): `/api`, the contribution form, `/submissions/` and `/mod` (behind a login) answer. The publisher on the server
builds the site from `origin/main` and owns the docroot; `site/deploy.sh` asks it to rebuild. The service code on the
server comes from `site/deploy-app.sh`, last run 2026-12-07 at `1fdc119`.

## What is checked

- Every item at `citation_checked` was read at its locator; `docs/VERIFICATION.md` records what was read. The table
  above gives the counts per section. There is no expert-review level (Konrad, 2026-12-07); an item whose Lean
  statements are all proved is shown as "proved in Lean".
- Every finding code of the validator has a failing fixture. The Python code passes ruff and mypy `strict`.
- The Lean statements type-check against mathlib and TauCeti; no axiom of our own is left (2026-12-16). 32 are
  proved: 31 classical unstable ($\pi_i(S^n)=0$ for $i<n$, $\pi_n(S^n)\cong\mathbb{Z}$ for every $n\geq1$, the circle,
  $\pi_3(S^2)\cong\mathbb{Z}$ and the Hopf isomorphism
  $\pi_i(S^2)\cong\pi_i(S^3)$) and $\pi^s_k=0$ for $k<0$, from connectivity; the audit finds only the three standard
  axioms under them. Every other proof is `sorry`.
- The motivic sheaves are a real category since 2026-12-10 (`SmoothNisnevich.lean`: sheaves of abelian groups on
  smooth $k$-schemes with the Nisnevich topology, abelian through sheafification), with sections, sums, $\otimes\mathbb{Z}/n$,
  extensions, $\mathbb{Z}$, $0$ and $\mathbb{G}_m$ (`GmSheaf.lean`: the sheaf of units, with sections $k^\times$ over $k$); the pointed motivic
  spaces (simplicial presheaves on smooth schemes) and the spheres $S^{p,q}$ too (`MotivicSpace.lean`), over any base;
  over `Spec k` on the smooth separated schemes of finite type (separated since 2026-12-15), an essentially small site (`SmFtSite.lean`).
  The unstable homotopy sheaves $\pi_{a,b}$ are definitions for $a\ge b+1$ since 2026-12-10 (`MotivicHomotopy.lean`:
  homotopy groups of the fibrant replacement, $\mathbb{G}_m$-loops as kernels, sheafified; that this is the sheaf of the
  literature is not formalized, and the abelian level is the sheaf of the abelianizations). The stable
  $\pi_{s,w}$ is a definition since 2026-12-10 too (`MotivicStable.lean`: the colimit of $\pi_{s+2n,w+n}(S^{2n,n})$
  along the suspension maps of the structure maps of the spheres, which are the suspension maps in adjoint form up to
  a proved isomorphism; it is $\pi_{s,w}$ of the sphere spectrum by definition, `MotivicSpectrum.lean`, where
  $\mathrm{SH}(S)$ is the localization of the spectra at the $\pi_{*,*}$-isomorphisms, a definition without structure
  yet). The stabilization `stab_motivic` is a definition since 2026-12-11 (`MotivicStabilization.lean`: suspensions by
  $S^1$ and by $\mathbb{G}_m$ to a sphere $S^{2M,M}$, then the inclusion into the colimit; that it does not depend on
  $M$ is not formalized), so the $\mathbb{P}^1$-Freudenthal rule `abh_p1_freudenthal_edge` mentions no placeholder.
  The set level $\pi_{a,b}$, $a\ge b$, is a definition since 2026-12-11 (`MotivicHomotopySet.lean`: the sheaf of
  the homotopy classes of the values of the derived $\mathbb{G}_m$-loops of the fibrant replacement, for $a=b$ the
  connected components; for $a\ge b+1$ it is the underlying sheaf of sets of the group level, proved). A first value
  is checked from the definitions (`MotivicPoint.lean`): the homotopy sheaves of the point, trivial for $a\ge b+1$
  on the presheaves and zero as an abelian sheaf; $a=b$ for the point is not proved.
  The sheaf of Milnor symbols (`MilnorSymbols.lean`, 2026-12-11: the sheafified $U\mapsto K^M_n(\Gamma(U))$, in
  degrees 0 and 1 the sheaves $\mathbb{Z}$ and $\mathbb{G}_m$, proved) is a first coefficient sheaf, but not
  `KM`: on rings it is proved that near an $\mathbb{F}_2$-point the symbol $\{a,a\}$ of a unit with non-zero
  derivative is not zero while it vanishes at the generic point. `KM` is a real definition since 2026-12-11
  (`MilnorKM.lean`; Konrad's decision, `research/lean-k-theory-sheaves.md` §4.1): Morel's unramified sheaf on
  the smooth $k$-schemes with flat morphisms, zero in negative degrees, with sections $K^M_n(k)$ over the field
  (proved); the 6 statements that use these sections mention no placeholder. Its extension to all morphisms over a
  perfect field is the real definition `KMSm` since 2026-12-14 (`SmKTheory.lean`), used by 7 statements about
  extensions of sheaves; on the flat morphisms it is `KM` (proved).
  The sheaf of symbols, restricted to the flat morphisms, maps to `KM` (`MilnorComparison.lean`,
  `kmSymbolsToKM`); that this is an isomorphism is proved equivalent to a statement of the Gersten theorem
  (`SymbolsLocallyBijective`, Kerz 2009 over infinite fields), which is not proved.
  `KMW` is a real definition since 2026-12-11 too (`MilnorWittSheaf.lean`, the pattern of `KM`): Morel's
  unramified sheaf of Milnor–Witt K-theory on the smooth $k$-schemes with flat morphisms, for every integer
  degree, with sections $K^{MW}_n(k)$ over the field (proved). Neither mathlib nor TauCeti has Milnor–Witt
  K-theory: the ring is built by Morel's presentation (`MilnorWitt.lean`), with its residue at a discrete
  valuation and the unramified classes $K^{MW}_n(\mathcal{O}_v)$ (`MilnorWittResidue.lean`), and the sheaf by
  Morel's Proposition 1.8 for any theory of unramified classes (`UnramifiedSheaf.lean`). The 2 statements that
  use its sections mention no placeholder; the 5 statements about sheaves on all morphisms use `KMWSm`, a real
  definition over a perfect field since 2026-12-14 (on the flat morphisms it is `KMW`, proved). Proved since 2026-12-14: the ring is the direct sum of its graded
  pieces and the residue lowers the degree by one (`MilnorWittGrading.lean`); Morel's Remark 2.2, as the
  surjection `toMilnor` from $K^{MW}_*(R)$ to TauCeti's $K^M_*(R)$ with kernel generated by $\eta$, for every
  commutative ring, and its compatibility with the residues (`MilnorWittToMilnor.lean`); with them the map of
  sheaves `kmwToKM k n : KMW k n ⟶ KM k n`, which over the field is $K^{MW}_n(k)\to K^M_n(k)$
  (`MilnorWittComparison.lean`). Not proved: Morel's Theorem 2.22, and that `kmwToKM` is an epimorphism of
  sheaves with kernel $\eta\,\mathbf{K}^{MW}_{n+1}$.
  `GW` and `WittSheaf` are real definitions since 2026-12-11 as well (`WittSheaves.lean`): `GW k := KMW k 0`
  and `WittSheaf k := KMW k (-1)`, as Morel has them and as the atlas's vocabulary reads $\mathbf{K}^{MW}_0$ and
  $\mathbf{K}^{MW}_n$, $n<0$ (Claude's reading of "the same pattern", kept by Konrad on 2026-12-11). For
  a field with 2 invertible their sections over the field are TauCeti's Grothendieck–Witt ring and Witt ring
  (proved: Morel's Lemma 2.10, `MilnorWittForms.lean`). In characteristic 2 the names contain that lemma
  unproved (neither library has the rings of symmetric bilinear forms there), and in every characteristic it is
  not proved that the unramified classes are those with zero second residue in the Witt ring. The 3 statements
  that use these sections over a field mention no placeholder for them. Of the 7 statements about sheaves on all
  morphisms or over $\mathbb{Z}_{(r)}$, the 5 over a perfect field use the real definitions `GWSm k` and
  `WittSheafSm k` (`KMWSm` in degrees 0 and $-1$) since 2026-12-14; the 2 over $\mathbb{Z}_{(r)}$ use
  `GWSmOverRing` and `WittSheafSmOverRing`, since 2026-12-15 the Nisnevich sheaves of the Grothendieck–Witt and Witt
  groups of symmetric complexes of vector bundles ($2$ is invertible for the $r>5$ of the statements); that the first
  agrees over a perfect field with `GWSm` is a statement, neither proved nor assumed (`GW00EqGWSm`).
  Kerz's improved Milnor K-theory is its own object since 2026-12-11 (`MilnorImproved.lean`): `KMImproved k n`,
  the Nisnevich sheaf of $U\mapsto\ker\bigl(K^M_n(\Gamma(U)(t))\to K^M_n(\Gamma(U)(t_1,t_2))\bigr)$ on all
  morphisms, with the map from `KMSymbols`. Its comparison with `KM` is a statement, `ImprovedIsUnramified k n`
  (Kerz 2010, Proposition 10 (8), read; neither proved nor assumed); the map to `KM` is not constructed.
  `GWSheaf k j n` (8 statements) is a real definition since 2026-12-15 (`GrothendieckWittHigher.lean`, after
  Schlichting): for $n\ge2$ the sheaf of $\pi_n$ of the Grothendieck–Witt space of the bounded complexes of vector
  bundles with the duality shifted by $j$, for $n=0$ that of the Grothendieck–Witt groups. Two cases are fixed by
  definition: for $n=1$ it is $\pi_2$ of the next space of Schlichting's spectrum, whose comparison with $\pi_1$ is the
  Prop `GW1Comparison`, and for $n<0$ it is the sheaf of the Witt groups $W^{[j-n]}$. Proved: the dual of a
  quasi-isomorphism is one (`dualPreservesQuasiIso`, on every scheme). Not proved: that $\mathbf{GW}^0_0$ is `GWSm`
  (`GW00EqGWSm`, a Prop). `KSpSheaf k n` is $\mathbf{GW}^2_n$. `TprimeSheaf` and `FSheaf` (`AsokFaselSheaves.lean`) are the cokernels by
  which Asok and Fasel define them, of maps of homotopy sheaves of homogeneous spaces of $\mathrm{Sp}$ and
  $\mathrm{SL}$; the identification of source and target with sheaves of K-theory is not formalized.
  There are since 2026-12-14 also Quillen's
  K-groups of an exact category (`QuillenK.lean`): `QuillenK E n`, the map of an exact functor, functoriality,
  and that isomorphic functors induce the same map; and the K-groups of a ring (`KRing.lean`), a functor on the
  commutative rings. Since 2026-12-15 also the vector bundles on a scheme (`VectorBundleExact.lean`): the exact
  category of finite locally free sheaves, pullback exact along every morphism, and `X ↦ K_{n+1}(X)` as a presheaf
  on all schemes; and (`VectorBundleSheaf.lean`) that the category is essentially small and the Nisnevich sheaf
  `vectorBundleKSheaf S n` of `K_{n+1}` on the smooth `S`-schemes; no section of it is computed.
  Of the unramified sheaf the groups of sections exist (`MilnorUnramified.lean`, 2026-12-11): the classes of
  $K^M_n$ of the function field of an integral scheme with residue zero at every point whose local ring is a
  discrete valuation ring, with the map from the symbols of global units, and the restriction along a dominant
  morphism that sends such points to points whose local ring is a field or a discrete valuation ring (functorial,
  natural for the symbols; open immersions and smooth morphisms of smooth schemes over a field are such
  morphisms, proved). For schemes with several components the sections are the families of classes over the
  generic points of the components, and they are a presheaf on the smooth $k$-schemes with the flat morphisms,
  with the natural map from the symbols (`MilnorSections.lean`, 2026-12-11; on an integral scheme the same groups,
  proved). For a Nisnevich covering of schemes with regular local rings the sections are separated and
  compatible sections glue (`MilnorNisnevich.lean`, 2026-12-11), so the presheaf is a sheaf for the Nisnevich
  topology on the smooth $k$-schemes with flat morphisms (`MilnorSheaf.lean`, `unramifiedMilnorSheaf`; Morel's
  Proposition 1.8 for Milnor K-theory). Of the restriction along closed immersions the first step exists
  (`MilnorSpecialization.lean`, 2026-12-11): the specialization of a section at a point of codimension one,
  equal to the evaluation on symbols and compatible with flat morphisms. Over a perfect base field the rest is
  proved since 2026-12-14: Morel's Lemma 1.12 (`MorelSheafSm.lean`), (A4) from the axiom (B5)
  (`MorelTheorem146.lean`), and (B5) for Milnor and Milnor–Witt K-theory over every field, through a power series
  model of the divisor and Weierstrass preparation (`MorelTransversalModel.lean`; the arrangement is ours, Morel
  uses Gabber's presentation lemma). So the sheaves on all morphisms exist (`SmKTheory.lean`).
  A sheaf on all smooth schemes that should be the same exists (`MilnorPointwise.lean`, 2026-12-11):
  `KMPointwise k n`, the sheafified $U\mapsto K^M_n(\Gamma(U))$ modulo the classes that vanish in the residue
  field of every point, with the epimorphism from the sheaf of symbols and the map to the unramified groups.
  That its stalks are the unramified classes is not proved (an induction with specializations, and Kerz 2010).
  It is not the definition of `KM` (Konrad, 2026-12-11): `KM` stays Morel's sheaf.
  No motivic statement of the atlas is proved.
- The 4 statements on the η-periodic sphere rest on a real definition since 2026-12-15 (`EtaMotivic.lean`): `EtaPeriodicPi k m`
  is the colimit of $\pi_{a,b}(S^{2M,M})$, $a-b-M=m$, along the suspension followed by $\eta$, with $\eta$ the map
  $x\mapsto\mu^*x-p_1^*x-p_2^*x$ on $\mathbb{G}_m$-loops. Proved: $\eta$ is a homomorphism, natural, and commutes with the
  suspension. Not formalized: that it is the Hopf map, and that the colimit is the homotopy sheaf of $\mathbb{1}[\eta^{-1}]$
  in $\mathrm{SH}(k)$. None of the 4 statements is proved.
- The unstable $C_2$ statements rest on real definitions (`Equivariant.lean`, mathlib and TauCeti): 9 of 11 without
  placeholders, 11 of 11 since the stabilization `stab_c2` is the real `c2Stab` (`EquivariantStable.lean`). The $C_2$ stable stems
  are a real definition too (`EquivariantStable.lean`, the colimit under the $\rho$-suspension, Dugger–Isaksen's
  indexing): the 176 table cells and the vanishing rule without placeholders. Its fixed-point map
  $\phi\colon\pi^{C_2}_{s,w}\to\pi^s_{s-w}$ is a real definition since 2026-12-11 (`EquivariantFixedPoints.lean`,
  `c2StableFixedPoints`: the unstable fixed points followed by the classical stabilization, a map out of the colimit
  because the sign suspension does not change the fixed points and the fixed points of the trivial suspension are
  TauCeti's suspension of the fixed points, both proved), so the two fixed-point map rules mention no placeholder;
  neither is proved.
- The stable complex and $C_2$ realizations are real definitions since 2026-12-15 (`StableRealization.lean`,
  `StableC2Realization.lean`: `motivicComplexStable`, `motivicC2Stable`), with their compatibility with the suspensions
  proved, so their 5 map rules mention no placeholder; none is proved. No atlas map is a placeholder any more.
- The effective cover $f_0E$ of a motivic spectrum is defined for every spectrum (`EffectiveCover.lean`, 2026-12-15); that it
  is the one of the slice filtration is not proved.
- The hermitian K-theory spectrum $\mathbf{KQ}$ is defined over every base since 2026-12-16 (`HermitianKSpectrum.lean`: in level
  $n$ the Grothendieck–Witt space $GW^{[n]}$ of bounded complexes of free modules over $\mathcal{O}(U)[\Delta^\bullet]$, with the product
  with the Bott element as structure map). `PiF0KQ` is $\pi_{s,w}$ of its effective cover, so no statement mentions a placeholder
  any more. Not formalized: that this is $\mathbf{KQ}$ of the literature (argued in the file, for $2$ invertible), and the
  statement itself (`rso_first_stem`).
- The unstable complex and real realizations are real definitions since 2026-12-15 (`RealizationMaps.lean`:
  `motivicComplex`, `motivicReal`, `motivicRealGrp`), so their 9 map rules mention no placeholder; none is proved, and that
  the maps are those of the realization functor of the literature is not formalized.
- The two statements of the étale atlas rest on real definitions since 2026-12-15 (`BousfieldKan.lean`): `EtalePi ℓ n i` is
  $\pi_i$ of the Bousfield–Kan $\mathbb{Z}/\ell$-completion of $S^n$, and the map `completion` is induced by the natural map
  of $S^n$ to it. Neither statement is proved, and the link to the étale homotopy type of schemes is not formalized.
  `EquivariantSmash.lean` proves, without `sorry`, that $\pi^{C_2}_{a,b}(S^{p,q})$ so defined is the set of based
  $C_2$-homotopy classes $[S^{a,b},S^{p,q}]^{C_2}_*$ (the exponential law and $S^N\wedge S^{b\sigma}\cong S^{N+b\sigma}$);
  `EquivariantHomotopy.lean` that the classes are those of $C_2$-homotopies, that the group law is the pinch, and
  defines the underlying homomorphism to $\pi_a(S^p)$; `RepSphereSmash.lean` that
  $S^{V}\wedge S^{W}\cong S^{V\oplus W}$ for representation spheres (the case $S^N\wedge S^{b\sigma}$ is the one
  above); `EquivariantSuspension.lean` defines the trivial and sign suspensions as homomorphisms, all without `sorry`.
- Four companions (SPEC §5.6, `lean/AtlasOfSpheres/Companions.lean`) prove motivic values on TauCeti's definitions,
  without placeholders: GW(ℝ) ≅ ℤ², W(ℝ) ≅ ℤ, W(ℂ) ≅ ℤ/2, K₂ᴹ(𝔽_q) = 0. They back items, not prove them.

## What is not

- The write path's live checks (a vote and a doubt through moderation, a test submission rejected, the Playwright smoke
  against the live origin) and the first real "Draft with Claude" are still to do (`TODO.md`); the privacy text for
  the write path awaits Konrad's review.
- The items left `unverified` (table above) say why in their `verification.note`; every map has a
  source read at a locator.
- The $C_2$-unstable atlas has structure and links but no sourced values of its own. The étale atlas is filled by
  ℓ-completion of the classical values; Galois weights over finite fields are not modelled.
- Problems (`problems`) are not in the typed domain (`scripts/atlas/domain.py`) yet.
- Computed values in the coefficients view and on completed bases are display only: no statement, no transport, no
  Lean.
- The Lean job's TauCeti cache in CI (keyed on `lean/lake-manifest.json`, `lean/lean-toolchain` and the imports of
  `TauCeti.lean` and `Companions.lean`) has not run on GitHub yet; the build was checked locally only.
