# Lean files prepared for mathlib and TauCeti

**Status (2026-12-16): prepared only.** No fork, no branch elsewhere, no pull request and no issue; Konrad decides about each
step outside of this repository. How TauCeti takes work, and what that means for the files below, is the next section: a
ready file alone is not something TauCeti accepts. The strategy is in `lean-plan.md` §6.

## How TauCeti takes work (read 2026-12-21)

Read from TauCeti's roadmap repository (`README.md`, "Writing a roadmap", "Porting existing work", "Coordinating work";
`CONTRIBUTING.md`) and its code repository (`AGENTS.md`, `COORDINATION.md`, the pull request template, `README.md`) at
`main` of 2026-12-21 (TauCeti `ef272cc`).

### The rules that matter here

- **The roadmap gates new mathematics.** A new definition, theorem, instance or file goes into TauCeti only when it advances
  a named target of a roadmap, or is a prerequisite that such a target needs. Improving code that is already there
  (refactoring, simpler proofs, a modest generalisation of an existing lemma, documentation) is always in scope and needs no
  roadmap. A pull request says `Roadmap: <name>` or `Roadmap: none`, the latter only for general, infrastructure or
  dependency work.
- **A port is a roadmap, not a file drop.** "Porting existing work" asks to specify the mathematics, not the existing code;
  to coordinate with the authors first (here: Konrad, so consent is given); and to improve rather than canonize, with any
  file-by-file map in a secondary provenance section. The code is then written against TauCeti `main` by AI agents, citing
  the source. Roadmaps for material already formalized are welcome.
- **Who opens what.** Anyone opens a roadmap pull request; it merges after one approval by the roadmap reviewers and a green
  build. Agents must never open pull requests or issues in the roadmap repository: roadmaps and intention issues are
  Konrad's to open. Code pull requests in TauCeti are written and opened by AI agents (from the contributor's account), and
  the contributor pays for that inference.
- **Claims.** Before substantial work, an **Intention** issue in the roadmap repository names the targets; it claims them
  for 30 days by default, 90 at most, and TauCeti's automated workers respect it. A code pull request carries the target
  marker of `COORDINATION.md` §4.
- **Code rules beyond ours.** No `sorry`, only the three standard axioms (no `native_decide`); no `set_option`; mathlib's
  linters; **no aliases, wrappers or deprecations** (a rename updates every use in the same pull request); one topic per
  pull request and **no stacked pull requests** (prerequisites land first); at most 3000 added and 2000 removed lines, new
  files at most 1250 lines; the quality pass Q1–Q5 in the description (no duplicate in mathlib, none in TauCeti `main` or
  its open pull requests, every hypothesis needed, section variables, **proofs of at most 50 lines**); Verso docstrings
  where a module has been converted; the use of AI named (models). Review is by AI against eleven rubrics, four of them
  blocking (correctness, reuse, scope, attribution); a green pull request merges by itself.
- **TauCeti follows mathlib `master`** (the pin moves hourly) and is large (about 78,000 Lean files on 2026-12-21, growing
  daily). It never sends anything to mathlib; mathlib contributors may take from it. So our `ForMathlib/` files go either to
  mathlib directly, under mathlib's rules, or to TauCeti under a roadmap target.
- **Scope.** Foundational material, "what a graduate student at a subject conference would know", built as a library
  rather than raced to one theorem. Frontier results are not roadmap material.

### Where our material falls

**A. Targets that exist already.** The classical side is on TauCeti's roadmaps. By a search by name in TauCeti `main` of
2026-12-21, Freudenthal's theorem and the stems are not built there yet (`Suspension.lean` and `StableStem.lean` define the
maps and the colimit only); the other rows were not checked target by target:

| Roadmap, section | Target | Ours |
|---|---|---|
| `GeneralizedCohomology` G2.5 (owner), used by `HomotopySpheres` 3A.4 | Freudenthal's theorem for `(k−1)`-connected pointed CW spaces | ours is the case of spheres only, through the connectivity of `Sⁿ → ΩSⁿ⁺¹`: `Classical/Freudenthal.lean`, `FreudenthalEven.lean`, `Foundations/ConnectedMapHomology.lean`, `Foundations/ConnectedCW.lean` |
| `HomotopySpheres` 9.1, 9.4 | the first and second stable stems, `ℤ/2{η}` and `ℤ/2{η²}`; the compatible table of stems | `Classical/FirstStem.lean`, `SecondStem.lean`, `SecondStemValue.lean`, `HopfBundle.lean`, `HopfSplitting.lean` |
| `HomotopySpheres` 3C, 4C | Hopf invariants, EHP; stable J | `Classical/FirstUnstable.lean`, `Groups/J*.lean` (to compare target by target) |
| `AlgebraicTopology` 8.2 | the Kan/cubical comparison "with compatibility with boundary maps and basepoint change", the comparison in the right order of products | `ForTauCeti/AlgebraicTopology/KanComplex/*`, `Homotopy/SingularSetReverse.lean`, `HomotopyGroup/Reverse.lean` |
| `AlgebraicTopology` 5.2, `SpectralSequencesAndConvergence` | the Wang sequence; spectral sequences and their convergence | `Foundations/FibreHomology.lean`, `Classical/SuspensionKernel.lean`; `SpectralSequence/TwoRowsApart.lean`, `ShiftFiltration.lean` |
| `GeneralizedCohomology` G2.1–G2.4 | pointed simplicial sets, symmetric spectra, the stable model structure | not ours: our sequential spectra of an endofunctor are another notion (see `SequentialSpectrum.lean` above) |

The roadmap prescribes the statement and often the route (`HomotopySpheres` 9.2 goes through Gray's EHP calculations);
our proofs are a source to cite, and a pull request implements the target as the roadmap states it, on TauCeti `main`.

**B. No roadmap.** No roadmap of 2026-12-21 mentions motivic homotopy theory (𝔸¹-homotopy, Morel–Voevodsky), Milnor–Witt
K-theory, genuine `C₂`-equivariant homotopy, homotopy groups of the classical and exceptional Lie groups, or Ext over the
Steenrod algebra as a computation. Our Morel, MilnorWitt, Motivic, Stable/Motivic, Equivariant, Stable/C2 and Groups files
could go only after a new roadmap exists. Candidates, each foundational and published long ago enough: (i) unstable and
stable motivic homotopy theory over a base (the Nisnevich site, `𝔸¹`-localization, motivic spheres, Milnor–Witt K-theory,
Morel's computation of `π₀` of the motivic sphere); (ii) genuine `C₂`-equivariant homotopy theory (presheaves on the orbit
category, fixed points, representation spheres, the sign and the degree); (iii) homotopy groups of `SU(n)`, `SO(n)`,
`Sp(n)`, `G₂` in low degrees, beside `Completed/OrthogonalSpinGroups` and `RepresentationTheory`. The recent computations
the atlas cites (motivic stems, `C₂` stems) are frontier work and stay in the atlas. A roadmap of TauCeti's form is a long
document (their topology roadmaps run to 1,700–6,300 lines) and must have no gaps down to mathlib and TauCeti.

**C. Improvements of TauCeti's own code, no roadmap needed.** Files that only add API to TauCeti's existing definitions:
`HomotopyGroup/LoopSpace.lean` (functoriality of `congrEquiv`), `HomotopyGroup/Cast.lean`, the generalisation `TwoRowsApart.lean` of `TwoRows.lean`, the
convergence after a shift (`ShiftFiltration.lean`). Each is one small pull request with `Roadmap: none` or the roadmap that
motivates it.

**Stays here in any case:** the interface files, the generated statements and tables, everything that names the atlas, and
the parts of B until a roadmap exists.

### What has to happen for one pull request

1. Re-pin a copy to TauCeti `main` of that day (mathlib `master` with it) and search for duplicates on `main` and in the open
   pull requests: TauCeti grows daily, and our searches of 2026-12-16 to 2026-12-20 are stale.
2. Rewrite to their rules: proofs of at most 50 lines (many of ours are longer and must be split into lemmas), no
   deprecated names, Verso docstrings where the neighbouring module uses them, one topic.
3. For new mathematics, Konrad files the Intention issue for the targets; the pull request carries the target marker.
4. The description: `Roadmap:` line, the quality pass, the use of AI (models), our repository as the source.
5. Answer the AI reviews until all rubrics are green; each round costs our budget.

## The prepared files

Each file below imports only its target library (or another file of the same folder), is a `module`, has a copyright header,
the namespace of its subject and no `set_option`, and its docstrings do not mention the atlas. The atlas uses these files itself,
so a copy cannot go stale unnoticed. Path: `lean/AtlasOfSpheres/`.

**Licence.** Apache 2.0, like both libraries (the whole code of this repository since 2026-12-16, Konrad). mathlib also asks that
the use of AI is named in the pull request.

**Counterparts.** "None" means: no counterpart found by text search in the version pinned at the time, from 2026-12-16 on
(mathlib of 2026-11-30, TauCeti of 2026-12-06) to 2026-12-20 (TauCeti `main-2026-12-17`, mathlib `b19a33d`). TauCeti grows
daily: search the current versions again before a pull request. Not every new file is general; the files with nothing to
offer are listed at the end, with the duplicates of library lemmas found on the way. What the two pins since then mean for our
files is in "Since the pin of 2026-12-20", "Since the pin of 2026-12-24", "Since the pin of 2026-12-25" and "Since the pin of 2026-12-26".

## `ForMathlib/`

| File | What | Counterpart |
|---|---|---|
| `CategoryTheory/Sites/OverForget.lean` | pullbacks in `P.Over ⊤ S` along a morphism in `P`; the forgetful functor `P.Over ⊤ S ⥤ Over S` is continuous | mathlib has the continuity only if `P` has the postcomposition property (`MorphismProperty.isContinuous_comap_forget`), which smooth morphisms do not have. The general statement could replace it |
| `CategoryTheory/Sites/NonabelianCohomology/H1Site.lean` | the first cohomology of a presheaf of groups at an object of a site: mathlib's Čech cocycles on the arrows of a covering sieve, up to being cohomologous on a smaller covering sieve; the map of a morphism of the site; trivial for the trivial presheaf | mathlib has the cocycles on one family (`PresheafOfGroups.H1`) and names the colimit over the coverings as a TODO of that file (pin `b19a33d`, searched 2026-12-18). Not a functor yet (identities and composition are not proved), and not compared with torsors: TauCeti has torsors under a sheaf of groups and their classes (`Sheaf.Torsor G`, `NonabelianH1 G`, `Torsor.overMapPullback`, `NonabelianH1.map`; found by the review of 2026-12-18), so `NonabelianH1 (G.over X)` is a second candidate for the same set, and which of the two the definition of strongly `𝔸¹`-invariant uses is a decision (`lean-plan.md` §2, decision 26) before this file is offered anywhere |
| `CategoryTheory/SmallObject.lean` | a small family of maps with presentable domains permits the small object argument | none in general; TauCeti has the finitely presentable case for free cells of symmetric spectra (`hasSmallObjectArgument_freeCells`) |
| `CategoryTheory/SequentialSpectrum.lean` | sequential spectra of an endofunctor: levels, colimits, suspension spectra, shifts, free spectra with their adjunction | none; TauCeti's `SymmetricSpectrum` is a different notion (symmetric spectra of pointed simplicial sets), so its roadmap should be asked first |
| `CategoryTheory/SequentialSpectrumHomotopy.lean`, `CategoryTheory/Action/OrbitCategory.lean` | the stable homotopy of sequential spectra from homotopy data (the sequence, its colimit, the `π`-isomorphisms, the localization), with `SH(S)` its first instance; the orbit category of a group | mathlib has `Action` and localizations, no sequential spectra; TauCeti's `OrbitCategory` is another notion. `SH(C₂)` is the second instance (`Theory/Stable/C2/C2HomotopyData.lean`, `homotopyData`; `C2Spectrum`, `C2Fibrant`, `C2Loops`, `C2Suspension`, `C2LoopsHomotopy`, `C2Homotopy` are instances of this row, of `SequentialSpectrum.lean` and of the frame below, and stay for `C₂`: `signSphere` and the free shift are built for `{±1}`, so `SH(G)` would be a redesign). Open before offering: `Theory/Stable/Motivic/StableEta.lean` builds `η` on `π_{s,w}` by hand from a map into the shifted sequence (`shiftBy`, `colimMap ≫ colimit.pre`); that is a general map of `HomotopyData` from a compatible family of unstable maps, to be stated here first |
| `CategoryTheory/SequentialSpectrumCylinder.lean` | a cylinder for a sequential spectrum from any homotopy data: its projection is a `π`-isomorphism, and two maps joined by a homotopy through it are equal in the stable category (`Cylinder.toStable_map_eq`; used for `SH(S)`, ready for `SH(C₂)`) | none; goes with `SequentialSpectrumHomotopy.lean` |
| `CategoryTheory/SequentialSpectrumSmash.lean` | smashing a sequential spectrum levelwise with an object along a left strength of the endofunctor (the braided one for `X ↦ (c ⊗ X) ⊗ g`), the cylinder of an interval, and maps joined by a homotopy through it equal in the stable category (used for `SH(S)` and `SH(C₂)`) | none; goes with `SequentialSpectrumCylinder.lean` |
| `CategoryTheory/SequentialSpectrumFrame.lean` | a stable frame: homotopy data with a left strength of the suspension, an interval and a sphere; from it once the sphere in the stable category, the cylinder of a spectrum and maps joined by a homotopy through it equal in the stable category (`StableFrame.Homotopy.toStable_map_eq`; both `SH(S)` and `SH(C₂)` are instances) | none; goes with `SequentialSpectrumSmash.lean` |
| `CategoryTheory/SequentialSpectrumCompletion.lean` | the completion at a property of objects for homotopy data with preadditive targets: "`ℓ` acts invertibly on all homotopy groups" (`HomotopyData.IsLocalAway`), complete objects, completions, the completed sphere of a stable frame and its homotopy groups | none; goes with `SequentialSpectrumFrame.lean` and `Localization/Completion.lean` |
| `CategoryTheory/Limits/PresheafProdComparison.lean` | a natural transformation between colimit-preserving functors out of presheaves is an isomorphism if it is one on representables (`Presheaf.isIso_of_isIso_app_uliftYoneda`); such a functor into a cartesian monoidal category whose products preserve colimits preserves binary products if it does on representables (`Presheaf.isIso_prodComparison_of_uliftYoneda`) | mathlib has the density of representables (`Mathlib/CategoryTheory/Limits/Presheaf.lean`), not these two tests; to search again before a pull request |
| `Theory/Foundations/ConnectedCW.lean` (to move first) | a relative CW model without cells below dimension `c + 2` of a map that is bijective on `π_j` for `1 ≤ j ≤ c` and onto on `π_{c+1}` | TauCeti's CW approximation attaches a circle for every loop; for TauCeti, and it would replace our `HighCW` (the case `c = 0`). Checked 2026-12-20: imports only TauCeti, universe-polymorphic, no `set_option`, used by `SuspensionKernel.lean`; before offering: the namespace, the copyright header, `module`, and the docstring lines that name the atlas and `HighCW` |
| `Theory/Presheaf/SPshFrame.lean`, `Theory/Presheaf/SPshCotensor.lean`, `Theory/Presheaf/SPshPointed.lean`, `Theory/Presheaf/SPshMaps.lean`, `Theory/Presheaf/SPshHomotopy.lean` (to move first) | a frame of fibrant simplicial presheaves on any category (small representatives, generating maps with the horns, a shift adjunction): the small object argument, the fibrant replacement, the cotensor theorem, the pointed layer, mapping spaces, homotopy fibres and loops, pointed homotopies (`PtHomotopy`, `PtHomotopy.π_map_eq`; two maps out of a fibrant replacement that agree on `X` are pointed homotopic, `nonempty_ptHomotopy_of_comp_eq`); the motivic and the `C₂` spaces as instances | none in this form; mathlib has the small object argument and pushout products, not the frame; TauCeti's pointed homotopies are those of based spaces (`PointedHomotopyCat.lean`). Belong to it as well: the mapping cylinder of `Theory/Motivic/MotivicFibrant.lean` and `MotivicFibrantCriterion.lean` (`SPsh.cyl`, `mapCyl`, `rlp_map_mapCylι`, `hasLiftingProperty_mapCylι`: stated on `SPsh S`, free of the site), the exchange of loops (`SPshFrame.mapsFromSwap`, `loopsExchange` in `PointedLoopsExchange.lean`), and `MonoidalClosed (SPsh S)` by transport (`MotivicCotensor.lean`, which is otherwise an instance), for any essentially small category. Before moving (2026-12-20): the frame imports `Theory/Motivic/PointedPaths`, `PointedZero` and `PointedCircle` (zero morphisms of `PointedSSet`, the circle in every universe), which go with it; docstrings name decisions and the motivic and `C₂` uses; `SPshMaps` puts `basedMaps_isPullback_pre` into TauCeti's namespace |
| `oneLocus` in `Theory/Motivic/OneLocus.lean` (to move first) | the points where a function is locally `1`: open, and closed (so clopen) on a locally Noetherian scheme whose stalks are domains | none. Would go with it (2026-12-20): the locus of germs of units, `unitLocus` with `unitLocus_one`, `unitLocus_inv`, `unitLocus_mul_subset`, `preimage_unitLocus_subset` (`GmSmashModel.lean`), and from `GmSmashSheaf.lean` `mem_oneLocus_of_isOpenMap`, `mem_unitLocus_mul_inv_of_germ_eq`, a function that is `a` on a clopen and `b` off it (`exists_piecewise`, `IsPiecewise`). TauCeti's `Functor.unitLocus` is another notion: a name to change |
| `joined_one_SU` in `Theory/Groups/G2PiFive.lean` (to move first) | every `SU(n)` is path connected | none for `Matrix.specialUnitaryGroup` |
| `mulVec_cross_mulVec`, `star_mulVec_cross_star_mulVec` in `Theory/Groups/G2Stabilizer.lean` (to move first) | `Ax × Ay = adj(A)ᵀ (x × y)` over any commutative ring; for unitary `U`, `conj(Uz) × conj(Uz') = conj(det U) • U (conj z × conj z')` | beside `Mathlib/LinearAlgebra/CrossProduct.lean` |
| `CategoryTheory/Monoidal/ConstFunctor.lean` | `Functor.const J : D ⥤ J ⥤ D` is monoidal | none |
| `Algebra/Category/GrpColimits.lean` | the category of groups has all colimits | none; TauCeti has some filtered ones (`GrpStalk.lean`) |
| `AlgebraicGeometry/Separated.lean` | a scheme that is separated over a separated scheme is separated | none |
| `Topology/LocalHomeomorphSection.lean` | a section of a local homeomorphism over a closed set extends to a neighbourhood | none |
| `RingTheory/LocalizationSurjective.lean` | a surjective ring homomorphism stays surjective on the localizations at a prime and its preimage, with the extended kernel | mathlib has the parts (`IsLocalization.ker_map`), not the statement at a prime |
| `Algebra/Exact/Basic.lean` | an exact sequence of groups whose first term is trivial has an injective second map (`Function.MulExact.injective_of_subsingleton`, with its additive form) | none found in `Mathlib/Algebra/Exact/Basic.lean` of the pin |
| `Algebra/Exact/Coprod.lean` | a split exact sequence of groups with commutative middle is a product (`MonoidHom.bijective_coprod_of_mulExact`) | none found by name in the pinned mathlib (`b19a33d`); to search for the splitting lemma again before a pull request |
| `CategoryTheory/Localization/Reflection.lean` | a reflection of an object into a property of objects (`ObjectProperty.IsReflection Q c`: the target satisfies `Q`, and `c` is local for `Q`), with the factorization, its uniqueness and the unique isomorphism between two reflections; the objects that receive at most one map from every object of `P` (`ObjectProperty.rightOrthogonal'`), and a completion as a reflection into them | mathlib has the local maps (`ObjectProperty.isLocal`) and proves both fields for the unit of a reflective subcategory (`isLocal_adj_unit_app`) and for the orthogonal reflection, and states the pair as a corepresentability (`OrthogonalReflection.corepresentableBy`, with uniqueness as `CorepresentableBy.uniqueUpToIso`), so `IsReflection` duplicates it by statement; the bridge is there (`isReflection_iff_exists_corepresentableBy`, `IsReflection.corepresentableBy`, `IsReflection.of_corepresentableBy`), with a bundled `ObjectProperty.Reflection` and `complete_iSup`. `rightOrthogonal` needs zero morphisms (`complete_eq_rightOrthogonal` ties the two); `complete` is the orthogonal, and a completion only in a stable setting. A right adjoint keeps complete objects complete when its left adjoint keeps the class (`complete_obj_of_adjunction`). Target: an addition to `Localization/Bousfield.lean`, if at all. `Theory/Stable/C2/C2Completion.lean` is an instance (`isIso_of_isComplete` is `IsReflection.isIso`) |
| `GroupTheory/Subgroup/Simple.lean` | a homomorphism from a simple group that takes a value other than `1` is injective (`MonoidHom.injective_of_isSimpleGroup`), and bijective if it is onto; additive forms | none found in `Mathlib/GroupTheory/Subgroup/Simple.lean` of the pin; to search again before a pull request |
| `ClosedSwap.ihomSwap` in `Theory/Simplicial/PointedLoopsExchange.lean` (to move first) | `[K, [L, X]] ⟶ [L, [K, X]]` in a braided monoidal closed category, natural, with its compatibility with `pre` and the unit (`ihomSwap_naturality`, `pre_app_ihomSwap`, `unitNatIso_hom_app_ihomSwap`) | mathlib has `MonoidalClosed.ihomCurry` (`Monoidal/Closed/InternalCurrying.lean`) without the naturality; TauCeti has the equivalence for simplicial sets (`ihomSwapEquiv` in `Quasicategory/FullyFaithful.lean`). The frame's half of the file stays with the frame |
| the `General` section of `Theory/Motivic/LocallyTorsion.lean`, and `subsingleton_tensorProduct_rat_of_add_self` in `Theory/Equivariant/EquivariantSignDegree.lean` (to move first) | the sieve on which a section is torsion and the locally torsion presheaves of groups (`torsionSieve`, `IsLocallyTorsion`); the sheafification is zero iff every section is locally zero, when `W` is the locally bijective maps (`isZero_presheafToSheaf_iff`); `a ⊗ 1 = 0` in `A ⊗ ℚ` iff `a` is torsion (`tmul_one_rat_eq_zero_iff`), so `A ⊗ ℚ` vanishes for a group of exponent two | TauCeti has the vanishing of the sheafification for topological spaces only (`TopCat.Presheaf.isZero_presheafToSheaf_obj_iff`); none found for the torsion statements by `IsOfFinAddOrder` with `tmul`. To state for any torsion group (the exponent-two form is a corollary) and to search for `A ⊗ ℚ` as a localization first. The docstrings name decisions and `TODO.md`; `IsLocallyTorsion` is on `AddGrpCat` although its docstring speaks of groups |
| `sum_range_two_mul` in `Theory/Equivariant/SignHopf.lean`, `continuous_quaternion_mk` in `Theory/Groups/G2Sphere.lean` (to move first) | a sum over `range (2 i)` is the sum of the pairs over `range i`; a map into `ℍ[ℝ]` is continuous if its four coordinates are | none found by name; `sum_range_two_mul` is stated over `ℝ` and should be stated for an `AddCommMonoid` with its `prod` form; `Analysis/Quaternion.lean` has the continuity of the coordinates, not of `mk` |

## `ForTauCeti/`

| File | What | Counterpart |
|---|---|---|
| `Algebra/Homology/SpectralSequence/TwoRowsApart.lean` | the exact sequence of a converging spectral sequence with two nonzero rows `d` apart, and its splice (C3.1, the algebra of the Gysin sequence) | generalises TauCeti's `TwoRows.lean` (adjacent rows); a candidate beside it |
| `Algebra/Homology/SpectralSequence/ShiftFiltration.lean` | renumbering the filtration of a filtered object by an integer, and a converging spectral sequence converging after a shift of the filtration degree by a function of the total degree (C3.2a, what a reindexing leaves to be done) | completes TauCeti's `Convergence/Basic.lean` and its `reindex`; a candidate beside them |
| `AlgebraicTopology/KanComplex/GroupOne.lean` | the class of the constant simplex is the unit of the group `π (n + 1) X x` | not to be offered: since Lean v4.38 the two elements `1` are equal by `rfl` outside of module files. Our module files (`Commutative.lean`, `PathHomotopy.lean`, `Fibration.lean`) still need the lemma |
| `AlgebraicTopology/KanComplex/Fibration.lean` | the connecting map is natural, and bijective for a total space with trivial homotopy groups; base change | none. The degree-0 complement belongs here: `δ` from `π_1` of the base to `π_0` of the fibre is bijective when the total space has trivial `π_0` and `π_1` (`KanDegreeZero.δ_zero_injective`, `δ_zero_surjective`, `δEquivZero`, `subsingleton_π_zero_of_rlp` in `Theory/Simplicial/PointedLoopsZero.lean`, to move first); TauCeti's `HomotopySequence.lean` defines `δ` there without it |
| `AlgebraicTopology/KanComplex/MayerVietoris.lean` | the boundary, exactness at the base and gluing of the Mayer–Vietoris sequence of a pullback along a Kan fibration, down to degree 0; two classes with the same image under the connecting map differ by a class of the total space | none found in TauCeti's `HomotopySequence.lean`, which it extends; not searched for further |
| `AlgebraicTopology/Quasicategory/NerveLocalization.lean` | the localization of the nerve of a category at a class of morphisms has the localization of the category as its homotopy category; the equivalence `C ⥤ ho (N C)` that sends a morphism to the class of its edge | none found; TauCeti has the statement for simplicial sets (`IsLocalization.isLocalization_mapHomotopyCategory`), and this is the step to categories |
| `CategoryTheory/SequentialSpectrumQuasicategory.lean` | `StableCategory D` of our sequential spectra is the homotopy category of the localization of spectra as a quasicategory, and is preadditive if that is stable | none; for the atlas, meant to make a later change to TauCeti's ∞-categories easier |
| `AlgebraicTopology/KanComplex/PathHomotopy.lean` | maps of Kan complexes that a path joins agree on homotopy groups | none |
| `AlgebraicGeometry/FiniteTypeSmall.lean` | quasi-compact schemes locally of finite type over a base are essentially small | a TODO of mathlib; the proof uses a lemma of TauCeti (`Scheme.exists_family_Spec_locallyOfFiniteType`), which would have to go to mathlib first |
| `RingTheory/RegularLocalRing/Parameters.lean` | regular systems of parameters of a local ring: quotients, transversal parameters | none as a notion |
| `RingTheory/RegularLocalRing/EtaleCoordinates.lean` | a regular system of parameters gives étale coordinates, after an essentially étale extension that contains the residue field | none; imports the file above |
| `RingTheory/MilnorK/RatFuncResidueAtX.lean` | in degree 0 the map `K^M_0(F) → K^M_0(F(T))` is onto; the residue at `T` of `α{T}` and of `{T}α` for a constant class `α` | Until 2026-12-18 this file proved Milnor's exact sequence for `F(T)`; TauCeti has it since `main-2026-12-17` (`RingTheory/MilnorK/BassTate.lean`, with the splitting), so only what that file does not state is kept |
| `RingTheory/Valuation/OrdExtension.lean` | the order along an extension of `ℤᵐ⁰`-valued valuations is multiplied by the ramification index, and conversely; equivalent valuations that take the order one are equal | none |
| `Topology/Homotopy/SerreFibration/FiberSequence.lean` | fibre sequences (`IsFiberSequence`): the long exact sequence in degrees `ℕ` or any pair of index types, naturality, the consequences of trivial groups, and that the fibre inclusion is injective on `π_n` when the projection is onto on `π_{n+1}` (`injective_map_incl_of_surjective_map_proj`) | TauCeti has the sequence for the fibre and `N`/`Option N` (`SerreFibration/Exact.lean`) and repeats the three exactness statements per fibration; no structure, no statement in degrees `ℕ` |
| `Topology/Grassmannian/SphereBundle/FiberSequence.lean`, `Topology/ComplexProjectiveSpace/Hopf/FiberSequence.lean`, `Topology/QuaternionicProjectiveSpace/Hopf/FiberSequence.lean`, `Topology/Homotopy/MappingPath/FiberSequence.lean` | the fibre sequence of that fibration (`SO` and `SU` over the sphere, the two Hopf fibrations, the homotopy fibre) | import the file above |
| `Topology/Homotopy/HomotopyGroup/LoopSpace.lean` | `HomotopyGroup.congrEquiv` is functorial in the equivalence of index types (identity, composition, inverse) | none in TauCeti's file of that path. `congrMulEquiv_finCongr_self` in `Theory/Groups/JStableHom.lean` is its identity case and should use it |
| `Topology/Homotopy/HomotopyGroup/Cast.lean` | `π_m ≃ π_n` along `m = n`, as a group isomorphism for positive degrees | none; TauCeti has `congrEquiv` for any equivalence of index types |
| `Topology/Homotopy/HomotopyGroup/Reverse.lean` | the reversal of a coordinate of the cube on loops and on homotopy groups (`GenLoop.reverse_transAt` is the lemma behind the next file) | none |
| `AlgebraicTopology/Homotopy/SingularSetReverse.lean` | the simplicial homotopy groups of a space as a group isomorphism to its homotopy groups in every positive degree, natural (`toSSetPiMulEquivHomotopyGroupReverse`) | TauCeti has the comparison into the opposite group in every degree (`toSSetPiMulEquivHomotopyGroupMulOpposite`) and into the group only in degree ≥ 2, by commutativity; in degree ≥ 2 ours differs from that one by the degree of the reversal (not proved). The degree `0` is missing on both sides: `TopCat.toSSetPiZero` (`Theory/Realization/ComplexRealizationSet.lean`, to move first) would complete TauCeti's `toSSetPiEquivHomotopyGroup` (degrees `n + 1`), rebuilt as an `Equiv` from `π.zeroEquiv`, mathlib's `TopCat.zerothHomotopyEquiv` and `homotopyGroupEquivZerothHomotopyOfIsEmpty` |
| `Topology/Algebra/GroupAction/OrbitFiberSequence.lean` | the orbit map of a continuous action with a local section near one point is a fibre sequence with the stabilizer as fibre (`isFiberSequence_orbitMap`); a global section splits the group, `G ≃ₜ X × H`, and its homotopy groups (`orbitSplittingHomeomorph`, `orbitSplittingMulEquiv`) | TauCeti has the trivialization and the Serre fibration of an orbit map (`GroupAction/OrbitTrivialization.lean`); new is the step from a section near one point to one near every point, and the fibre sequence. Goes after `FiberSequence.lean`, which it imports |
| `Theory/Foundations/FibreHomology.lean`, `Theory/Classical/SuspensionKernel.lean` (not yet under `ForTauCeti/`) | the cubical exact sequence of a triple (`exists_homologyMap_innerToTotal_eq`); the comparison of the filtrations by skeleta from any skeleton (`FibreHomology.isIso_complex_of_lt`); the kernel of the homology suspension over one cell, from TauCeti's Wang map | TauCeti has the Wang map and the cell pullbacks these use; candidates for TauCeti once this kernel is known for several cells, and the files would first move to `ForTauCeti/`. `Theory/Classical/CoverHomology.lean` adds to the cluster: the cubical connecting morphism is natural (`cubicalHomologyδ_naturality`, one line beside TauCeti's `cubicalHomologyδ_def`, for `TopPair.{0}` only), and for a relative CW complex whose `(m+1)`-skeleton is a point, the Wang map of a cell is that connecting morphism and the paths into the `(m+2)`-skeleton have trivial homology (`wangMap_eq_cubicalHomologyδ`, `isZero_homology_pathsInto`); universe 0, on the definitions of `SuspensionKernel.lean` |
| `Theory/Classical/SuspensionKernel.lean`, `Theory/Stable/Motivic/EtaPeriodicComparison.lean` (general lemmas in theory files, to move first) | every class of a coproduct lies in the span of the images of the summands (`mem_span_range_of_isColimit`); the colimit of the diagonal of a functor on `J × J`, `J` filtered, is the iterated colimit (`colimitDiagUncurryIso`, from mathlib's `Functor.final_diag_of_isFiltered`); for TauCeti: the fibre conditions of the path fibration of an `(m+1)`-connected space (`fibre_conditions`) and a public form of its private identification of the cell pullbacks (`sigmaPairHom`) | mathlib has both halves of `colimitDiagUncurryIso`; new is the composite |
| `Theory/Classical/SphericalProducts.lean`, `Theory/Classical/FirstUnstable.lean` (general lemmas in theory files, to move first) | mod-2 Hurewicz in degree two for loop spaces (`reductionModTwo_mem_span_sphereImages`, `span_sphereImages_mooreLoopSpace_eq_top`); over a field, a map nonzero on a homology class is nonzero on cohomology (`exists_singularCohomologyMap_ne_zero`) | next to TauCeti's `Homotopy/Hurewicz/Spherical.lean` and `Cohomology/UniversalCoefficient.lean`. Would go with them only after generalizing (universe 0, degree 2 over `ZMod 2`, the atlas's `LoopCup.Hom'`): `SecondStem.singularCohomologyMap_eq_zero_of_span_sphericalProducts`, `CoverProducts.kronecker_cube` |
| `piIteratedLoopSpaceMulEquiv_mk`, `sphereSuspensionHom_piGenLoopMulEquiv` in `Theory/Groups/JSuspension.lean` (to move first) | TauCeti's shift `π_{m+1}(Ω^k X) ≅ π_{m+1+k}(X)` on representatives; the suspension of spheres on a family suspended in its last direction | next to TauCeti's `piIteratedLoopSpaceMulEquiv` |
| `familyJ_eq_of_homotopy`, `map_conjMap`, `homotopyGroupTransport_eq_of_family` in `Theory/Groups/JSuspensionHomotopy.lean`; `skeletonLT_killHomotopyGroupsCWComplex` in `Theory/Classical/CoverModel.lean` (to move first) | the J-construction is the same for homotopic families, also when the base loop moves; conjugation is trivial on the homotopy groups of a path-connected group; below dimension `n + 1` the skeleta of `killHomotopyGroups n X x` are those of `X` | none in TauCeti |
| `Algebra/CayleyDickson/Automorphism.lean` | an automorphism of the octonions over any field preserves trace and norm form and the imaginary part; over `ℝ` it is an isometry; left multiplication of the second coordinate by a unit quaternion is an automorphism (`mulSndLinearEquiv_mem`) | TauCeti has this for the split octonions only. Belong here (2026-12-20): an automorphism is determined on the imaginary part (`G2.ext_of_imIso` in `Theory/Groups/G2Spin7.lean`, to restate for `automorphismGroup R (CayleyDickson ℍ[R])`), and continuity of a map into `CayleyDickson A` from its coordinates (`continuous_octonion_mk` in `G2Sphere.lean`, for `ℍ[ℝ]` only: generalize, beside TauCeti's `Analysis/CayleyDickson/Basic.lean`, which has `continuous_fst` and `continuous_snd`) |
| `CategoryTheory/Limits/Constructions/EventuallyConstant.lean` | a functor from a succ-archimedean order whose successor maps are isomorphisms from `m` on has the term `m` as its colimit (`Functor.isIso_ι_of_isIso_map_succ`); the same for injective, surjective and bijective maps in a concrete category; the forms for `Functor.ofSequence` | mathlib has `IsEventuallyConstantFrom.isIso_ι_of_isColimit`, TauCeti `isEventuallyConstantFrom_of_isIso_map_succ`; new are the two put together, the generalization to a multiplicative class of maps (`map_mem_of_map_succ_mem`) and the injective and surjective statements, these for any filtered index category (`Functor.injective_ι_of_injective_map`, `surjective_ι_of_surjective_map`; mathlib's `IsColimit.mono_ι_app_of_isFiltered` is the injective half in another form). An addition to TauCeti's file of the same path |
| `Topology/Homotopy/HomotopyGroup/LoopSpaceFlip.lean` | flipping a set `S` of the coordinates of the loops acts by `(−1)^{|S|}` on the homotopy groups of an iterated loop space (`HomotopyGroup.map_flipOn`) | TauCeti has the case `π₁(ΩX)` of one coordinate in the path model (`HomotopyGroup.fundamentalGroupLoopSpaceMulEquiv_fromPath_mk_map_symm`, `LoopSpace/Reversal.lean`; found by the review of 2026-12-18); `Reverse.lean` above reverses a coordinate of the cube of the homotopy group, not of the loops |
| `Topology/Homotopy/SerreFibration/BoundaryLift.lean` | for any `IsFiberSequence`: the boundary of a class with a boundary lift is the class of the end of the lift (`IsFiberSequence.boundaryOf_refl_mk`, `boundaryOf_refl_projGenLoop`) | the only way found to compute a boundary on the interface; belongs in `FiberSequence.lean` above |
| `Topology/Algebra/Matrix/UnitaryGroup/CharacteristicMap.lean`, `…/SpecialUnitaryGroup/CharacteristicMap.lean` | the reflection `1 − 2 v v*`, the map `x ↦ r_x r_w` of the sphere into `U(n)` (and `SU(n)` over a commutative field), and the boundary of the cone loop in the fibration of the first column as its class (`boundaryOf_refl_coneGenLoop`, `boundaryOf_refl_specialConeGenLoop`); its classes die one group up. Written over `ℝ`, `ℂ`, `ℍ`, with content over `ℝ` only: over `ℂ` and `ℍ` both sides are trivial (review of 2026-12-18), so before it is offered it is restricted to `ℝ` or says so | no characteristic map or clutching function of a sphere bundle found in TauCeti; TauCeti has `reflectionMatrix v c` over commutative rings, ours is `unitaryReflectionMatrix`; its determinant and its action re-prove TauCeti's `det_one_sub_vecMulVec` and `one_sub_smul_vecMulVec_mulVec` (to be used instead) |
| `AlgebraicTopology/Sphere/ReflectionMap.lean`, `Topology/Algebra/Matrix/SpecialOrthogonalGroup/CharacteristicMap.lean` | on the unit sphere of a real inner product space of dimension `m ≥ 3`: `x ↦ r_x(u)` has degree `1 + (−1)ᵐ` up to the choice of generators (`exists_generators_map_sphereReflectionMap`); a loop with invertible Hurewicz class generates (`exists_eq_zpow_of_isIso_hurewicz`); a linear isometry fixing a point acts on the top homotopy group by the sign of its determinant (`homotopyGroupMap_unitSphereMap`); the first column of the characteristic map of `SO`, and the boundary of a generator is the characteristic map of a generator (`exists_generators_boundary_eq_map_characteristicMap`) | TauCeti has the action of an isometry on homology (`singularHomologyFunctor_map_unitSphereMap`, used), not on `π_n(Sⁿ)`. TauCeti has an integer degree (`HomologicalOrientation.degree`), where the integer statement could live. Not proved: the sign between the two base points, the circle |
| `Topology/Algebra/Group/CoveringOfDiscreteKer.lean` | a continuous surjective homomorphism of topological groups with discrete kernel that is open, or closed, is a covering map; so is one from a compact group with finite kernel (`MonoidHom.isCoveringMap_of_finite_ker`); additive forms | mathlib has the theorem for a quotient map (`IsQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom`, used); TauCeti asks for a local homeomorphism. Imports only mathlib and fits there, beside `Topology/Covering/Quotient.lean`. Used by `SpinCover.lean` and `SpinSix.lean` |
| `Analysis/Normed/Algebra/StarNormSq.lean` | the class `StarNormSqClass`: `star a * a = ‖a‖²` in a normed `ℝ`-algebra, with instances for `RCLike` and `ℍ` | none; mathlib has `CStarRing` (`‖ā a‖ = ‖a‖²`, not that `ā a` is real). Rather for mathlib than TauCeti, if a class is wanted at all; the alternative is the identity as a hypothesis (Konrad's, before anything is offered) |
| `Topology/Algebra/Matrix/UnitaryGroup/FirstColumn.lean` | the fibration `U(n) → U(n+1) → S(Kⁿ⁺¹)` by the first column for such `K`, its local section, the connectivity of the block embedding, as a fibre sequence (`isFiberSequence_unitaryFirstColumn`) | generalizes TauCeti's quaternionic first-column file (the case `K = ℍ`) and the case `r = 1` of its `RCLike` frame map; adds the connectivity for `U(n)` over `ℂ` and `O(n)` over `ℝ`. To offer as a replacement of the quaternionic file |
| `Topology/Algebra/Matrix/SpecialUnitaryGroup/FirstColumn.lean` | `specialUnitaryOneBlockSucc`, the fibration of `SU(n+1)` and its connectivity | TauCeti has the block only as `fromBlocksOne α 1 m` on `Fin (1 + m)`, and no connectivity over `ℂ`. A wish that would remove our two bridge lemmas: `fromBlocksOne α 1 m` is `cornerBlockSucc 1 B` after reindexing, for all `m` |
| `Theory/Groups/ExceptionalFreudenthal.lean`, `ExceptionalAdjoint.lean`, `ExceptionalJacobi.lean`, with the definitions of `ExceptionalGroups.lean` they use (to move first, as one package) | the Freudenthal–Tits construction over the complex Albert algebra: the cross product `X × Y`, `X ∨ W`, the Freudenthal space `𝔍 ⊕ 𝔍 ⊕ ℂ ⊕ ℂ` with its skew form and cross product (Yokota's Lemma 4.1.1), the adjoint identity `(X × X) × (X × X) = det X · X` and its polarization, the nondegeneracy of the trace form, `A ∨ B ∈ 𝔢₆`, and the Jacobi identity of `𝔢₈` (`e8Bracket_jacobi`) | TauCeti has the Albert algebra (`CompactAlbertAlgebra R`, `trace`, `spur`, `det`, the cubic equation) and `Jordan.traceForm`; none of the cross product, the Freudenthal space or an `𝔢₇`, `𝔢₈` from it (`Algebra/Lie/E8/Vinberg.lean` counts dimensions; mathlib's `LieAlgebra.e₈` is the Serre construction). Offered only as a whole. Needs: from `ℂ` to a commutative ring with `2` and `3` invertible; the nondegeneracy, proved through a Hermitian form, an algebraic proof; the private normal-form helpers (`tri`, `quad`, `pent`) kept local; `trace_mul_self_eq` and `mul_self_mul_mul_self` are TauCeti's `two_mul_spur` and power-associativity, to be used instead |
| `Theory/Groups/SpinSix.lean` (to move first) | `SU(4) → SO(6)` on the real form of `Λ²ℂ⁴`: orthogonal, of determinant `1`, onto, with kernel `{±1}`, a covering map (`rotSO`, `surjective_rotSO`, `coe_ker_rotSO`, `isCoveringMap_rotSO`); for `4 × 4` skew matrices, `pf² = det` and the adjugate (`pfaffian_skew`, `det_skew`, `skew_mul_adjugate`) | TauCeti has `Spin(6) ≃ SL(4)` for the split form (`spinGroupEquivSpecialLinearGroupOfFinrankEqSix`) and the `4 × 4` Pfaffian (`pfaffian_fin_four`), no `pf² = det` and no compact form. Needs: the Pfaffian lemmas over any commutative ring; the atlas's `SU`, `SO` unfolded; the import of `SpinFive` dropped; the `(4, 6)` instance `spinCoverSU*` stays in the atlas |
| `SmFtSite.DistSquare` lemmas in `Theory/Motivic/GmSmashSheaf.lean` (to move first) | for an elementary distinguished square: the two maps are jointly surjective, `p` is injective off the open part, points of the pullback, and sets and clopens glue along the square (`jointly_surjective`, `p_injective_off`, `exists_glue_set`, `isClopen_of_preimage`) | they use only the square (`D.Q`); TauCeti's `ElementaryDistinguishedSquare` (`AlgebraicGeometry/Sites/Nisnevich/DistinguishedSquare.lean`) has nothing like them. To restate on TauCeti's structure |
| `ProjectivePlane.exists_extension` and `CoverProducts.exists_extension` (to move first) | a map `ℂPⁿ → X` extends over `ℂPⁿ⁺¹` when `π_{2n+1}(X)` is trivial | none for `ℂPⁿ` found beside TauCeti's `exists_extension_skeletonLT_of_nullhomotopic` (`Topology/CWComplex/Classical/Extension.lean`). The general form in `CoverProducts` replaces the one of `ProjectivePlane`; `X : Type` to generalize |

## Not prepared yet

| To | What | Why not |
|---|---|---|
| TauCeti | `π_{n+1}(Map_*(S¹, K)) ≃ π_{n+2}(K)` (`PointedLoops.lean`) | rests on our circle in every universe (`PointedCircle.lean`); TauCeti's lives in universe 0 because mathlib's `SSet.S1` does (`PointedSSet.circle : PointedSSet.{0}`, checked 2026-12-20). First make both polymorphic. Go with it: `PointedPaths.lean` (the path fibration, `Map_*(∂Δ[1], K) ≅ K`, `loopPi`) and `PointedLoopsZero.lean` (`π_0(Map_*(S¹, K)) ≃ π_1(K)`, natural), whose degree-0 connecting map goes to `Fibration.lean` above |
| TauCeti | smash products of one-point compactifications | not built (`lean-plan.md` §3.5) |
| mathlib | `π_n(X, e)` of an H-space is commutative for `n ≥ 1`, so `π₁` of an H-space is abelian (`TopologicalGroupPi.lean`, mathlib only, for mathlib's `HSpace`) | not moved to `ForMathlib/` yet: it needs mathlib's names and a decision whether the instance is global (for `n ≥ 2` it overlaps with `HomotopyGroup.commGroup`) |
| TauCeti | maps that compress cubes relative to their boundary (`CubeCompression.lean`): an `m`-connected map compresses `n`-cubes for `n ≤ m`, and a map that compresses `n`- and `(n+1)`-cubes is bijective on `π_n` at every base point. A form of connectivity without base points or exact sequences; the equivariant suspension theorem uses it cell by cell | not moved to `ForTauCeti/` yet (2026-12-18): it rests on `CubeLifting.lean` and `CubeExtension.lean`, which would have to go with it, and its names and the place next to `IsNConnected` should be agreed first; the converse (compressing cubes up to `m` gives `m`-connected) is not proved |
| mathlib | a nontrivial quotient of `ℤ` in which every element has order two is `ℤ/2` (`FirstStem.nonempty_addEquiv_zmod_two`); an epimorphism between modules isomorphic to `ℤ` is a monomorphism (`Freudenthal.mono_of_epi_int`); the kernel of a homomorphism from a group isomorphic to `ℤ` onto one isomorphic to `ℤ/2` consists of squares (`exists_mul_self_of_map_eq_one`, `Theory/Equivariant/EquivariantStemOne.lean`) | seen on the page of the first stem (2026-12-18, `lean/STYLE.md` §6) and not moved. Whether mathlib has them in another form was not searched |
| mathlib | the reflection of `ℝⁿ⁺¹` in its first coordinate, in coordinates and with its determinant (`flipFirst`, `flipFirst_apply`, `det_flipFirst` in `Theory/Foundations/FlipFirst.lean`) | the same. mathlib has `Submodule.det_reflection`, so only the form in coordinates may be new |
| TauCeti | the reversal of loops acts on `π_{m+1}(Ω_x X)` by inversion (`FirstStem.map_reverseLoop`); two pointed maps `Sⁿ → X` with the same class in `π_n(X)` are homotopic relative to the base point (`FirstStem.homotopicRel_of_map_eq`) | the same; both hold for every space and are stated so |
| TauCeti | discrete simplicial sets (`IsDiscreteSSet`, `DiscreteSSet.lean`: a Kan complex, every simplex degenerate from a vertex) and the smash product of discrete pointed ones (`IsDiscreteSSet.tensor` in `GmSmash.lean`) | small, and no such class in mathlib or TauCeti; only if a second user appears |
| TauCeti | strongly `𝔸¹`-invariant sheaves of groups (`IsStronglyA1Invariant`, `FreeStronglyA1Invariant` in `Theory/Motivic/StronglyA1Invariant.lean`) | Morel's notion, but on our sites (`SmSite`, `SmFtSite`); waits for decision 26 (`H1Site` or TauCeti's `NonabelianH1`) and for a smooth Nisnevich site in TauCeti |
| later | `MilnorWittK` with grading and residues | after the grading comes from the universal property (`lean-plan.md` §3.7) |

## Library lemmas we duplicate (found 2026-12-20)

Not for upstream: the other way round. Each can be replaced by the library lemma.

| Ours | Use instead |
|---|---|
| `kanComplex_of_isTerminal` (`Theory/Motivic/MotivicFibrantCriterion.lean`) | TauCeti's `SSet.kanComplex_of_isTerminal` (`AlgebraicTopology/SimplicialSet/Fiber.lean`) |
| `TopCat.toSSetπ₀ToZerothHomotopy` (`Theory/Realization/ComplexRealizationSet.lean`) | the inverse of mathlib's `TopCat.zerothHomotopyEquiv` (`Topology/Homotopy/TopCat/ZerothHomotopy.lean`) |
| `subsingleton_of_joined` (`Theory/Classical/CoverProducts.lean`) | TauCeti's `subsingleton_homotopyGroup_of_pathConnectedSpace` (`Topology/Homotopy/HomotopyGroup/BasepointChange.lean`) |
| `subsingleton_pi_projective` (`CoverProducts.lean`, `π_k(ℂP³)` for `k ≠ 2`) | TauCeti's `ComplexProjectiveSpace.subsingleton_homotopyGroup` (`Topology/ComplexProjectiveSpace/Hopf/Exact.lean`) |
| `subsingleton_homotopyGroup_mooreLoopSpace` (`Theory/Classical/CoverOfSphere.lean`) | nearly a corollary of TauCeti's `forall_subsingleton_homotopyGroup_iff` (`Topology/PathSpace/Moore/Comparison/HomotopyGroup.lean`) |
| `bijective_units_smul` (`Theory/Groups/JStable.lean`) | mathlib's `MulAction.bijective` |
| `injective_of_surjective_of_addEquiv_zmod_two`, `eq_one_of_isOfFinOrder_of_addEquiv_int` (`EquivariantStemOne.lean`) | `Finite.injective_iff_surjective_of_equiv`; `IsOfFinOrder.eq_one'` after transporting `IsMulTorsionFree` |
| `nonempty_tensor_padic_of_int`, `nonempty_tensor_padic_of_unit` (`Theory/Groups/G2LowHomotopy.lean`; the prime hypothesis is unused) | `TensorProduct.lid` |
| `SPsh.exists_path_of_comp_eq` (`Theory/Motivic/MotivicLiftUnique.lean`) | `SPshFrame.exists_path_of_comp_eq` (`SPshHomotopy.lean`), its general form |

## Since the pin of 2026-12-20

Read on 2026-12-21 in TauCeti `main-2026-12-20` (rev `9417c6f`), for the files most likely to be there already and for a search by
declaration name over `ForTauCeti/` and `ForMathlib/`. None of them replaces one of ours outright; each row says why.

| Ours | TauCeti now | Verdict |
|---|---|---|
| `ForTauCeti/Topology/Homotopy/SerreFibration/BoundaryLift.lean` | `TopCat.fibrationBoundary`, `TopCat.IsBoundaryLift` (`Topology/Homotopy/SerreFibration/Boundary.lean`, `Exact.lean`) | ours already rests on them: the same computation, read for a fibre sequence (`IsFiberSequence.boundaryOf`) instead of the fibre `p⁻¹(b)`, and for the loop `p ∘ G`. TauCeti has nothing for fibre sequences here; kept |
| `ForTauCeti/Topology/Algebra/GroupAction/OrbitFiberSequence.lean` | `Topology/Algebra/GroupAction/Orbit/Trivialization.lean` (moved from `OrbitTrivialization.lean`): `orbitMapTrivialization`, `orbitMapHomeomorph`, `orbitMap_mem_serreFibrations` | TauCeti still asks for a local section near every point; ours derives that from one section near `x₀` and a surjective orbit map, and gives the fibre sequence and the splitting `G ≅ X × H` for any `H` embedded onto the stabilizer (`orbitMapHomeomorph` is the case `H` = the stabilizer). Kept; the import moved |
| `ForTauCeti/Topology/Algebra/Matrix/UnitaryGroup/FirstColumn.lean`, `…/SpecialUnitaryGroup/FirstColumn.lean` | `Topology/Grassmannian/StiefelFibration/Unitary.lean`, `…/SpecialUnitary.lean` (`unitaryFrameMap`, `specialUnitaryFrameMap` to `r`-frames in `Fin (r + m)`); `Topology/Grassmannian/SphereBundle/Basic.lean`, `…/SpecialUnitary.lean` (`specialOrthogonalSphereMap`, `specialUnitarySphereMap` on `Fin (1 + n)`); `Topology/Algebra/Quaternion/Symplectic/FirstColumn.lean` (`quaternionUnitaryFirstColumn`) | not the same statements: TauCeti indexes by `Fin (1 + n)` and `Fin (r + m)` where ours uses `Fin (n + 1)`, maps to frames or to the sphere of `RCLike` scalars, and treats `ℍ` in a file of its own; ours is one statement for every normed division ring with a star (ℝ, ℂ, ℍ). Replacing ours means transporting along `Fin (n + 1) ≃ Fin (1 + n)` in the nine files that use them (`ClassicalGroups`, `BottMap`, `G2Sphere`, …): a package of its own |
| `mem_boundary_of_tangentCircleGenLoop_eq` (`ForTauCeti/AlgebraicTopology/Sphere/ReflectionMap.lean`) | a lemma of the same name in `AlgebraicTopology/Sphere/TangentCircle.lean` | TauCeti's is private; kept |
| `ForTauCeti/Algebra/CayleyDickson/Automorphism.lean` | `Algebra/Octonion/Automorphism.lean` (`trace_map_of_mem_automorphismGroup`, `norm_map_of_mem_automorphismGroup`) | the same facts for TauCeti's split octonions `Octonion R`; ours are for the Cayley–Dickson double `CayleyDickson ℍ[R]`. Kept |

## Since the pin of 2026-12-24

Read on 2026-12-25 in TauCeti `main-2026-12-24` (rev `4cab274`): every declaration name that TauCeti or mathlib gained since the pin before,
compared with the names in `Theory/`, `ForTauCeti/` and `ForMathlib/` (11 names in common, the ones that matter in the table), and the
headers of the new files near the atlas. A duplicate under another name can have been missed.

| Ours | TauCeti now | Verdict |
|---|---|---|
| `Theory/Steenrod/DualSteenrod.lean` (`DualSteenrod`: `𝔽₂[ξ₁, ξ₂, …]` with Milnor's coproduct, a bialgebra) | `Algebra/HopfAlgebra/Milnor.lean` (`MilnorHopfAlgebra R p`, [5869b26](https://github.com/TauCetiProject/TauCeti/commit/5869b26fab)): the same formula for every ring of exponential characteristic `p`, with the antipode | the same object. `MilnorHopfAlgebra (ZMod 2) 2` can replace ours; it is a structure around the polynomial ring where ours is a type synonym, so the files on grading, weights and primitives, which see through ours, have to follow. A package of its own (S to M): the Ext statements rest on it |
| `cubeLeftHalf_update` (`ForTauCeti/AlgebraicTopology/Sphere/ReflectionMap.lean`) | a lemma of the same name in `Topology/Homotopy/Cube/Basic.lean`, for an update of any point | ours was the case of a point's own coordinate, doubled. **Dropped**; `ReflectionMap.lean` uses TauCeti's |
| `realizationPoint` (`Theory/Simplicial/BousfieldKan.lean`) | `PointedSSet.realizationPoint` (`AlgebraicTopology/SimplicialSet/Pointed/HomotopyGroup.lean`, [219d2ce](https://github.com/TauCetiProject/TauCeti/commit/219d2ce9ac)), with the homotopy groups of a pointed simplicial set as functors | the point for a pointed simplicial set, ours for a vertex; kept |

What an open item could use: the James reduced product as a CW complex, the connectivity of its stages and their relative homology
([7761895](https://github.com/TauCetiProject/TauCeti/commit/7761895112), [9884e91](https://github.com/TauCetiProject/TauCeti/commit/9884e912a5), [41c8218](https://github.com/TauCetiProject/TauCeti/commit/41c8218308)). They are steps towards `J(Sⁿ) ≃ ΩSⁿ⁺¹` and an EHP sequence, which is still not there.

## Since the pin of 2026-12-25

Read on 2026-12-26 in TauCeti `main-2026-12-25` (rev `f4d86a5`; mathlib and Lean unchanged) with `scripts/tauceti_pin.py`: 2,191 commits, 34 of the
229 modules we import changed, none deleted or renamed. 85 new names agree with one of ours in the last two components. One is a
duplicate: `continuous_comp_curry` (`Theory/Equivariant/EquivariantMapping.lean`), which TauCeti has for every locally compact family of maps
(`ContinuousMap.continuous_comp_curry`, `Topology/CompactOpen.lean`); ours was the case of a homotopy. **Dropped**. What an open item could use:

- the mod $p$ Steenrod algebra at an odd prime with its Adem relations ([366605a](https://github.com/TauCetiProject/TauCeti/commit/366605aa93b)), and finite quotients of the Milnor Hopf
  algebra ([0ab21d4](https://github.com/TauCetiProject/TauCeti/commit/0ab21d49244));
- Whitehead's theorem for abelian spaces ([7deb510](https://github.com/TauCetiProject/TauCeti/commit/7deb51067ca));
- $K_2$ of a finite field is trivial ([41b5440](https://github.com/TauCetiProject/TauCeti/commit/41b54405d11));
- the group schemes $\operatorname{GPin}(q)$ and $\operatorname{GSpin}(q)$ ([5bafd70](https://github.com/TauCetiProject/TauCeti/commit/5bafd70dcab)).

## Since the pin of 2026-12-26

Read on 2026-12-27 in TauCeti `main-2026-12-26` (rev `7e5df54`; mathlib and Lean unchanged) with `scripts/tauceti_pin.py`: 2,023 commits, 45 of the
241 modules we import changed, none deleted or renamed. 80 new names agree with one of ours. Those in files near the atlas were compared: other objects, or the same
construction for other spaces (`homotopyFiberMap` is for topological pairs, ours for simplicial presheaves; `boundaryHom` for quasifibrations, ours for Serre
fibrations), so nothing was dropped; the rest were judged by their file only. What an open item could use:

- Whitehead's theorem for Kan complexes ([d088840](https://github.com/TauCetiProject/TauCeti/commit/d0888401e)): perhaps for `simplicial_sphere_degree` (V6 in `lean-plan.md` §3.6);
- the admissible basis of the mod 2 Steenrod algebra and its Milnor dual ([eeb6a03](https://github.com/TauCetiProject/TauCeti/commit/eeb6a0363));
- the Hopf invariant of a map followed by a map of spheres ([4255fba](https://github.com/TauCetiProject/TauCeti/commit/4255fba10));
- the homology of the loops on a suspension ([ba6b803](https://github.com/TauCetiProject/TauCeti/commit/ba6b8037f)), quasifibrations ([6f7dc9d](https://github.com/TauCetiProject/TauCeti/commit/6f7dc9d6c));
- the affine quadric is homotopy equivalent to a sphere ([60aa5d3](https://github.com/TauCetiProject/TauCeti/commit/60aa5d34a)).

## Since the pin of 2026-12-30

Read on 2026-12-31 in TauCeti `main-2026-12-30` (rev `301569e`; mathlib and Lean unchanged) with `scripts/tauceti_pin.py`: 6,464 commits, 88 of the
267 modules we import changed, none deleted or renamed. 181 new names agree with one of ours; they are not compared yet. Two duplicates are dropped:

- Freudenthal's theorem, by the James construction ([TauCeti#75415](https://github.com/TauCetiProject/TauCeti/pull/75415)): `bijective_sphereSuspensionHom`, `surjective_sphereSuspensionHom` and `stableStem.isIso_ι`.
  `Theory/Classical/Freudenthal.lean` keeps the connectivity of `σ : Sⁿ → ΩSⁿ⁺¹` and the stabilization of the atlas;
- the homotopy groups of a Kan complex are commutative from the second on (TauCeti#23910), `SSet.KanComplex.π.commGroup`.

What an open item could use: the James reduced product as a CW complex, the connectivity of its stages and their relative homology
([7761895](https://github.com/TauCetiProject/TauCeti/commit/7761895112), [9884e91](https://github.com/TauCetiProject/TauCeti/commit/9884e912a5), [41c8218](https://github.com/TauCetiProject/TauCeti/commit/41c8218308)). They are steps towards `J(Sⁿ) ≃ ΩSⁿ⁺¹` and an EHP sequence, which is still not there.

## Since the pin of 2026-12-25

Read on 2026-12-26 in TauCeti `main-2026-12-25` (rev `f4d86a5`; mathlib and Lean unchanged) with `scripts/tauceti_pin.py`: 2,191 commits, 34 of the
229 modules we import changed, none deleted or renamed. 85 new names agree with one of ours in the last two components. One is a
duplicate: `continuous_comp_curry` (`Theory/Equivariant/EquivariantMapping.lean`), which TauCeti has for every locally compact family of maps
(`ContinuousMap.continuous_comp_curry`, `Topology/CompactOpen.lean`); ours was the case of a homotopy. **Dropped**. What an open item could use:

- the mod $p$ Steenrod algebra at an odd prime with its Adem relations ([366605a](https://github.com/TauCetiProject/TauCeti/commit/366605aa93b)), and finite quotients of the Milnor Hopf
  algebra ([0ab21d4](https://github.com/TauCetiProject/TauCeti/commit/0ab21d49244));
- Whitehead's theorem for abelian spaces ([7deb510](https://github.com/TauCetiProject/TauCeti/commit/7deb51067ca));
- $K_2$ of a finite field is trivial ([41b5440](https://github.com/TauCetiProject/TauCeti/commit/41b54405d11));
- the group schemes $\operatorname{GPin}(q)$ and $\operatorname{GSpin}(q)$ ([5bafd70](https://github.com/TauCetiProject/TauCeti/commit/5bafd70dcab)).

## Since the pin of 2026-12-26

Read on 2026-12-27 in TauCeti `main-2026-12-26` (rev `7e5df54`; mathlib and Lean unchanged) with `scripts/tauceti_pin.py`: 2,023 commits, 45 of the
241 modules we import changed, none deleted or renamed. 80 new names agree with one of ours. Those in files near the atlas were compared: other objects, or the same
construction for other spaces (`homotopyFiberMap` is for topological pairs, ours for simplicial presheaves; `boundaryHom` for quasifibrations, ours for Serre
fibrations), so nothing was dropped; the rest were judged by their file only. What an open item could use:

- Whitehead's theorem for Kan complexes ([d088840](https://github.com/TauCetiProject/TauCeti/commit/d0888401e)): perhaps for `simplicial_sphere_degree` (V6 in `lean-plan.md` §3.6);
- the admissible basis of the mod 2 Steenrod algebra and its Milnor dual ([eeb6a03](https://github.com/TauCetiProject/TauCeti/commit/eeb6a0363));
- the Hopf invariant of a map followed by a map of spheres ([4255fba](https://github.com/TauCetiProject/TauCeti/commit/4255fba10));
- the homology of the loops on a suspension ([ba6b803](https://github.com/TauCetiProject/TauCeti/commit/ba6b8037f)), quasifibrations ([6f7dc9d](https://github.com/TauCetiProject/TauCeti/commit/6f7dc9d6c));
- the affine quadric is homotopy equivalent to a sphere ([60aa5d3](https://github.com/TauCetiProject/TauCeti/commit/60aa5d34a)).

## Since the pin of 2026-12-30

Read on 2026-12-31 in TauCeti `main-2026-12-30` (rev `301569e`; mathlib and Lean unchanged) with `scripts/tauceti_pin.py`: 6,464 commits, 88 of the
267 modules we import changed, none deleted or renamed. 181 new names agree with one of ours; they are not compared yet. Two are known to be duplicates and are
still to be dropped:

- Freudenthal's theorem, by the James construction ([TauCeti#75415](https://github.com/TauCetiProject/TauCeti/pull/75415)): `bijective_sphereSuspensionHom`, `surjective_sphereSuspensionHom` and `stableStem.isIso_ι`, in the range of
  ours (`Theory/Classical/Freudenthal.lean`);
- the homotopy groups of a Kan complex are commutative from the second on (TauCeti#23910): ours is `ForTauCeti/AlgebraicTopology/KanComplex/Commutative.lean`.

What an open item could use:

- the James map is a homotopy equivalence (TauCeti#23360), a step to an EHP sequence;
- derived functors and Quillen adjunctions of model categories (TauCeti#72488);
- the homotopy category of a stable quasicategory is additive (TauCeti#66811), used in `ForTauCeti/CategoryTheory/SequentialSpectrumQuasicategory.lean`.

## New files with nothing general (2026-12-20)

`SecondStemValue`, `DegreeFive`, `CharacteristicMapSix` (its general part is the characteristic-map files above), `G2LowHomotopy`, the J files
`JStable` and `JStableHom` (the rows of `JSuspension` and `JSuspensionHomotopy` stand), `MotivicStabilizationSet`, `MotivicSuspensionSet`,
`MotivicSuspensionSetZero`, `SphereValue`, `EquivariantHopfLift`, `EquivariantStableFour` (its splitting is `Coprod.lean`), and the
`C₂` stable files apart from what the rows above say. They state the atlas's values or assemble the general results for its spaces.

