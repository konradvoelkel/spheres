# Lean files prepared for mathlib and TauCeti

**Status (2026-12-16): prepared only.** No fork, no branch elsewhere, no pull request and no issue; Konrad decides about each
step outside of this repository. The files are package K8 of `lean-next-steps.md` §2; the review behind them is
`lean-refactoring.md` §6.

Each file below imports only its target library (or another file of the same folder), is a `module`, has a copyright header,
the namespace of its subject and no `set_option`, and its docstrings do not mention the atlas. The atlas uses these files itself,
so a copy cannot go stale unnoticed. Path: `lean/AtlasOfSpheres/`.

**Licence.** Apache 2.0, like both libraries (the whole code of this repository since 2026-12-16, Konrad). mathlib also asks that
the use of AI is named in the pull request.

**Counterparts.** "None" means: no counterpart found by text search in the pinned versions (mathlib of 2026-11-30, TauCeti of
2026-12-06), searched on 2026-12-16. Search the current versions again before a pull request. The rows added on 2026-12-18 (fibre sequences, the cast and the
reversal of homotopy groups, the first-column files, `Coprod.lean`) were searched in the pin of that day (mathlib `b19a33d`, TauCeti
`main-2026-12-17`) by the sessions that wrote the files.

## `ForMathlib/`

| File | What | Counterpart |
|---|---|---|
| `CategoryTheory/Sites/OverForget.lean` | pullbacks in `P.Over ⊤ S` along a morphism in `P`; the forgetful functor `P.Over ⊤ S ⥤ Over S` is continuous | mathlib has the continuity only if `P` has the postcomposition property (`MorphismProperty.isContinuous_comap_forget`), which smooth morphisms do not have. The general statement could replace it |
| `CategoryTheory/Sites/NonabelianCohomology/H1Site.lean` | the first cohomology of a presheaf of groups at an object of a site: mathlib's Čech cocycles on the arrows of a covering sieve, up to being cohomologous on a smaller covering sieve; the map of a morphism of the site; trivial for the trivial presheaf | mathlib has the cocycles on one family (`PresheafOfGroups.H1`) and names the colimit over the coverings as a TODO of that file (pin `b19a33d`, searched 2026-12-18). Not a functor yet (identities and composition are not proved), and not compared with torsors |
| `CategoryTheory/SmallObject.lean` | a small family of maps with presentable domains permits the small object argument | none in general; TauCeti has the finitely presentable case for free cells of symmetric spectra (`hasSmallObjectArgument_freeCells`) |
| `CategoryTheory/SequentialSpectrum.lean` | sequential spectra of an endofunctor: levels, colimits, suspension spectra, shifts, free spectra with their adjunction | none; TauCeti's `SymmetricSpectrum` is a different notion (symmetric spectra of pointed simplicial sets), so its roadmap should be asked first |
| `CategoryTheory/Monoidal/ConstFunctor.lean` | `Functor.const J : D ⥤ J ⥤ D` is monoidal | none |
| `Algebra/Category/GrpColimits.lean` | the category of groups has all colimits | none; TauCeti has some filtered ones (`GrpStalk.lean`) |
| `AlgebraicGeometry/Separated.lean` | a scheme that is separated over a separated scheme is separated | none |
| `Topology/LocalHomeomorphSection.lean` | a section of a local homeomorphism over a closed set extends to a neighbourhood | none |
| `RingTheory/LocalizationSurjective.lean` | a surjective ring homomorphism stays surjective on the localizations at a prime and its preimage, with the extended kernel | mathlib has the parts (`IsLocalization.ker_map`), not the statement at a prime |
| `Algebra/Exact/Basic.lean` | an exact sequence of groups whose first term is trivial has an injective second map (`Function.MulExact.injective_of_subsingleton`, with its additive form) | none found in `Mathlib/Algebra/Exact/Basic.lean` of the pin |
| `Algebra/Exact/Coprod.lean` | a split exact sequence of groups with commutative middle is a product (`MonoidHom.bijective_coprod_of_mulExact`) | none found by name in the pinned mathlib (`b19a33d`); to search for the splitting lemma again before a pull request |
| `CategoryTheory/Localization/Completion.lean` | a reflection of an object into a property of objects (`ObjectProperty.IsReflection Q c`: the target satisfies `Q`, and `c` is local for `Q`), with the factorization, its uniqueness and the unique isomorphism between two reflections; the objects that receive at most one map from every object of `P` (`ObjectProperty.complete`), and a completion as a reflection into them | mathlib has the local maps (`ObjectProperty.isLocal`) and proves both fields for the unit of a reflective subcategory (`isLocal_adj_unit_app`) and for the orthogonal reflection, without a name for the pair; `rightOrthogonal` needs zero morphisms (`complete_eq_rightOrthogonal` ties the two). Target: an addition to `Localization/Bousfield.lean` |
| `GroupTheory/Subgroup/Simple.lean` | a homomorphism from a simple group that takes a value other than `1` is injective (`MonoidHom.injective_of_isSimpleGroup`), and bijective if it is onto; additive forms | none found in `Mathlib/GroupTheory/Subgroup/Simple.lean` of the pin; to search again before a pull request |

## `ForTauCeti/`

| File | What | Counterpart |
|---|---|---|
| `AlgebraicTopology/KanComplex/GroupOne.lean` | the class of the constant simplex is the unit of the group `π (n + 1) X x` | missing in TauCeti: its group structure is not exposed and no lemma compares the two elements `1` |
| `AlgebraicTopology/KanComplex/Commutative.lean` | `π_n` of a Kan complex is commutative for `n ≥ 2` | none |
| `AlgebraicTopology/KanComplex/Fibration.lean` | the connecting map is natural, and bijective for a total space with trivial homotopy groups; base change | none |
| `AlgebraicTopology/KanComplex/PathHomotopy.lean` | maps of Kan complexes that a path joins agree on homotopy groups | none |
| `AlgebraicGeometry/FiniteTypeSmall.lean` | quasi-compact schemes locally of finite type over a base are essentially small | a TODO of mathlib; the proof uses a lemma of TauCeti (`Scheme.exists_family_Spec_locallyOfFiniteType`), which would have to go to mathlib first |
| `RingTheory/RegularLocalRing/Parameters.lean` | regular systems of parameters of a local ring: quotients, transversal parameters | none as a notion |
| `RingTheory/RegularLocalRing/EtaleCoordinates.lean` | a regular system of parameters gives étale coordinates, after an essentially étale extension that contains the residue field | none; imports the file above |
| `RingTheory/MilnorK/RatFuncResidueAtX.lean` | in degree 0 the map `K^M_0(F) → K^M_0(F(T))` is onto; the residue at `T` of `α{T}` and of `{T}α` for a constant class `α` | Until 2026-12-18 this file proved Milnor's exact sequence for `F(T)`; TauCeti has it since `main-2026-12-17` (`RingTheory/MilnorK/BassTate.lean`, with the splitting), so only what that file does not state is kept |
| `RingTheory/Valuation/OrdExtension.lean` | the order along an extension of `ℤᵐ⁰`-valued valuations is multiplied by the ramification index, and conversely; equivalent valuations that take the order one are equal | none |
| `Topology/Homotopy/SerreFibration/FiberSequence.lean` | fibre sequences (`IsFiberSequence`): the long exact sequence in degrees `ℕ` or any pair of index types, naturality, the consequences of trivial groups | TauCeti has the sequence for the fibre and `N`/`Option N` (`SerreFibration/Exact.lean`) and repeats the three exactness statements per fibration; no structure, no statement in degrees `ℕ` |
| `Topology/Grassmannian/SphereBundle/FiberSequence.lean`, `Topology/ComplexProjectiveSpace/Hopf/FiberSequence.lean`, `Topology/QuaternionicProjectiveSpace/Hopf/FiberSequence.lean`, `Topology/Homotopy/MappingPath/FiberSequence.lean` | the fibre sequence of that fibration (`SO` and `SU` over the sphere, the two Hopf fibrations, the homotopy fibre) | import the file above |
| `Topology/Homotopy/HomotopyGroup/LoopSpace.lean` | `HomotopyGroup.congrEquiv` is functorial in the equivalence of index types (identity, composition, inverse) | none in TauCeti's file of that path |
| `Topology/Homotopy/HomotopyGroup/Cast.lean` | `π_m ≃ π_n` along `m = n`, as a group isomorphism for positive degrees | none; TauCeti has `congrEquiv` for any equivalence of index types |
| `Topology/Homotopy/HomotopyGroup/Reverse.lean` | the reversal of a coordinate of the cube on loops and on homotopy groups (`GenLoop.reverse_transAt` is the lemma behind the next file) | none |
| `AlgebraicTopology/Homotopy/SingularSetReverse.lean` | the simplicial homotopy groups of a space as a group isomorphism to its homotopy groups in every positive degree, natural (`toSSetPiMulEquivHomotopyGroupReverse`) | TauCeti has the comparison into the opposite group in every degree (`toSSetPiMulEquivHomotopyGroupMulOpposite`) and into the group only in degree ≥ 2, by commutativity; in degree ≥ 2 ours differs from that one by the degree of the reversal (not proved) |
| `Topology/Algebra/GroupAction/OrbitFiberSequence.lean` | the orbit map of a continuous action with a local section near one point is a fibre sequence with the stabilizer as fibre (`isFiberSequence_orbitMap`) | TauCeti has the trivialization and the Serre fibration of an orbit map (`GroupAction/OrbitTrivialization.lean`); new is the step from a section near one point to one near every point, and the fibre sequence. Goes after `FiberSequence.lean`, which it imports |
| `CategoryTheory/Limits/Constructions/EventuallyConstant.lean` | a functor from a succ-archimedean order whose successor maps are isomorphisms from `m` on has the term `m` as its colimit (`Functor.isIso_ι_of_isIso_map_succ`); the same for injective, surjective and bijective maps in a concrete category; the forms for `Functor.ofSequence` | mathlib has `IsEventuallyConstantFrom.isIso_ι_of_isColimit`, TauCeti `isEventuallyConstantFrom_of_isIso_map_succ`; new are the two put together, the generalization to a multiplicative class of maps (`map_mem_of_map_succ_mem`) and the injective and surjective statements. An addition to TauCeti's file of the same path |
| `Topology/Homotopy/HomotopyGroup/LoopSpaceFlip.lean` | flipping a set `S` of the coordinates of the loops acts by `(−1)^{|S|}` on the homotopy groups of an iterated loop space (`HomotopyGroup.map_flipOn`) | none found in TauCeti or mathlib; `Reverse.lean` above reverses a coordinate of the cube of the homotopy group, not of the loops |
| `Analysis/Normed/Algebra/StarNormSq.lean` | the class `StarNormSqClass`: `star a * a = ‖a‖²` in a normed `ℝ`-algebra, with instances for `RCLike` and `ℍ` | none; mathlib has `CStarRing` (`‖ā a‖ = ‖a‖²`, not that `ā a` is real). Rather for mathlib than TauCeti, if a class is wanted at all; the alternative is the identity as a hypothesis (Konrad's, before anything is offered) |
| `Topology/Algebra/Matrix/UnitaryGroup/FirstColumn.lean` | the fibration `U(n) → U(n+1) → S(Kⁿ⁺¹)` by the first column for such `K`, its local section, the connectivity of the block embedding, as a fibre sequence (`isFiberSequence_unitaryFirstColumn`) | generalizes TauCeti's quaternionic first-column file (the case `K = ℍ`) and the case `r = 1` of its `RCLike` frame map; adds the connectivity for `U(n)` over `ℂ` and `O(n)` over `ℝ`. To offer as a replacement of the quaternionic file |
| `Topology/Algebra/Matrix/SpecialUnitaryGroup/FirstColumn.lean` | `specialUnitaryOneBlockSucc`, the fibration of `SU(n+1)` and its connectivity | TauCeti has the block only as `fromBlocksOne α 1 m` on `Fin (1 + m)`, and no connectivity over `ℂ`. A wish that would remove our two bridge lemmas: `fromBlocksOne α 1 m` is `cornerBlockSucc 1 B` after reindexing, for all `m` |

## Not prepared yet

| To | What | Why not |
|---|---|---|
| TauCeti | `π_{n+1}(Map_*(S¹, K)) ≃ π_{n+2}(K)` (`PointedLoops.lean`) | rests on our circle in every universe (`PointedCircle.lean`); TauCeti's lives in universe 0 because mathlib's `SSet.S1` does. First make both polymorphic |
| TauCeti | smash products of one-point compactifications | not built (`lean-refactoring.md` §3.4) |
| mathlib | `π_n(X, e)` of an H-space is commutative for `n ≥ 1`, so `π₁` of an H-space is abelian (`TopologicalGroupPi.lean`, mathlib only, for mathlib's `HSpace`) | not moved to `ForMathlib/` yet: it needs mathlib's names and a decision whether the instance is global (for `n ≥ 2` it overlaps with `HomotopyGroup.commGroup`) |
| TauCeti | maps that compress cubes relative to their boundary (`CubeCompression.lean`): an `m`-connected map compresses `n`-cubes for `n ≤ m`, and a map that compresses `n`- and `(n+1)`-cubes is bijective on `π_n` at every base point. A form of connectivity without base points or exact sequences; the equivariant suspension theorem uses it cell by cell | not moved to `ForTauCeti/` yet (2026-12-18): it rests on `CubeLifting.lean` and `CubeExtension.lean`, which would have to go with it, and its names and the place next to `IsNConnected` should be agreed first; the converse (compressing cubes up to `m` gives `m`-connected) is not proved |
| mathlib | a nontrivial quotient of `ℤ` in which every element has order two is `ℤ/2` (`FirstStem.nonempty_addEquiv_zmod_two`); an epimorphism between modules isomorphic to `ℤ` is a monomorphism (`Freudenthal.mono_of_epi_int`) | seen on the page of the first stem (2026-12-18, `lean/STYLE.md` §6) and not moved: in wave 1 only docstrings were changed in `Theory/Classical`. Whether mathlib has them in another form was not searched |
| mathlib | the reflection of `ℝⁿ⁺¹` in its first coordinate, in coordinates and with its determinant (`flipFirst`, `flipFirst_apply`, `det_flipFirst` in `Theory/Equivariant/EquivariantSignRow.lean`) | the same; the classical first stem imports an equivariant file for them. mathlib has `Submodule.det_reflection`, so only the form in coordinates may be new |
| TauCeti | the reversal of loops acts on `π_{m+1}(Ω_x X)` by inversion (`FirstStem.map_reverseLoop`); two pointed maps `Sⁿ → X` with the same class in `π_n(X)` are homotopic relative to the base point (`FirstStem.homotopicRel_of_map_eq`) | the same; both hold for every space and are stated so |
| later | `MilnorWittK` with grading and residues | after the redesign of `lean-refactoring.md` §4.2 |
