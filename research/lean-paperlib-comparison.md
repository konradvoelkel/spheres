# PaperLib for the Atlas of Spheres: what it offers, what it costs

> **Decision (Konrad, 2026-12-06):** no dependency and no test build. The atlas references PaperLib (efforts
> `paperlib_*` in `data/atlas.yaml`, docstrings in `lean/AtlasOfSpheres/Core.lean`) and may mirror single definitions
> after reading them. §§3–5 below record the dependency option as it was weighed.

Research of 2026-12-06, read-only. Sources read: PaperLib at commit
[`91adefe`](https://github.com/google-deepmind/formal-papers/tree/91adefe6461210c45db016e24d90cbff62062886)
(main; tag `v4.36.0` is the older commit `73c76b4`), and TauCeti at
[`d91980b`](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0)
(tag `v4.36.0`, the revision PaperLib pins). Both were sparse, shallow clones in
`scratchpad/paperlib-src/`. Nothing was built and nothing from them was run. Our side is `lean/` at `6f551d0`.
Line numbers for PaperLib are at `91adefe`. Between the tag and main the relevant files differ only in blank
lines, so the declarations are the same but their line numbers move.

## 1. What PaperLib is

- **What.** The shared library of Google DeepMind's "Formal Papers". It is a Lean 4 library of reusable definitions,
  theorems and "megatheorems" that the per-paper formalizations in the `formal-papers-<year>` repos import. Gemini 4
  generated it autonomously; `formalization.yaml` says `review: agent-reviewed`. The README warns readers to
  "expect mistakes": definitions and statements may diverge from the mathematics even though proofs are
  kernel-checked.
- **Size and age.** About 67,500 `.lean` files. The repo was created on 2026-12-04 and has 3 commits, two of them
  Copybara imports from an internal repository, so the GitHub history has no reviewable diffs. Repo size is 1.25 GB.
- **License.** Apache-2.0, like TauCeti, cslib and cslib-frontier. Contributions need the Google CLA.
- **Versions.** `lean-toolchain` is `leanprover/lean4:v4.36.0`, and mathlib is at `v4.36.0`, commit `fc4f59e5`.
  **This is identical to ours.** Every shared transitive package (batteries, aesop, Qq, plausible, proofwidgets,
  importGraph, LeanSearchClient, Cli) is at the same commit as in our `lake-manifest.json`.
- **How you depend on it.** It is an ordinary Lake package: package name `FormalPapers`, `lean_lib PaperLib`.
  Downstream works write `[[require]] name = "PaperLib", git = …, rev = …`. It pulls in three more packages
  besides mathlib: **TauCeti** (tag `v4.36.0`, 1.17 GB repo), **cslib** and **cslib-frontier** (0.3 GB).
  Its own `lake exe cache get` is a separate executable. It shells out to `scripts/fetch_lake_cache.sh` and a Python
  helper that download prebuilt `.olean`s from three places: the mathlib cache, TauCeti's R2 bucket
  (`cache.taucetiproject.org`) and a GCS bucket (`formal-papers-cache`).
- **Axioms.** Proofs are `sorry`-free. Literature results that are not formalized are stated with
  `megatheorem`, which elaborates a private axiom (`…megatheoremAx`). Corollaries carry `@[megatheorem_corollary]`.
  The 6,970 files I checked out contain 38 `megatheorem` declarations. None of the modules recommended below has one
  in its import closure; I checked this by a text scan of the closures. Our `sync_lean_stubs --status-from-lean` would
  classify any megatheorem as "foreign axioms", so the audit stays honest.
- **Module system.** All files are Lean `module`s (`public import`, `@[expose]`). Our files are not modules.
  Importing modules from non-module files should work, but **I have not verified this**. The bodies of definitions
  without `@[expose]` may not unfold for `decide` or `rfl`. Where we need them, unfolding lemmas exist (e.g.
  `adamsDenom_def`).
- **Hygiene, as against its own AGENTS.md.** AGENTS.md says "100 % of public declarations in `namespace PaperLib`".
  In practice that is not so. Many declarations live in other libraries' namespaces or in new root namespaces:
  - `TauCeti.*`: `TauCeti.MilnorKGroup`, `TauCeti.sphere3ToSphere2PiMulEquiv`,
    `TauCeti.BasedTopologicalSpace.pointedSphere`.
  - mathlib's namespaces: `AlgebraicGeometry.SmoothOver`, `Ring.stufe`.
  - new roots: `AlgebraicTopology.adamsDenom`, `HermitianKTheory.ringGW0`, `MilnorKTheory.MilnorKGroup`.

  Across the 6,970 files I checked out, `namespace TauCeti` is opened 892 times and `namespace PaperLib` 2,774 times.
  This is a real collision risk on every upgrade of TauCeti or mathlib. There are also **two independent Milnor
  K-theories**: `TauCeti.MilnorKGroup` and `MilnorKTheory.MilnorKGroup`. TauCeti main has since added a third,
  `TauCeti.MilnorK`. The README also says material will be removed "as the upstream libraries expand", so names will
  churn.

**TauCeti matters more than PaperLib for us.** Most of what proves our classical statements outright is in TauCeti
at its `v4.36.0` tag, which PaperLib pulls in anyway. Our `data/atlas.yaml` records TauCeti results on TauCeti
*main*, for example `TauCeti.stableStem`, `hopfSphere2` and Milnor K. Main is on toolchain `v4.37.0-rc1`, and those
results are **not** in the `v4.36.0` tag that PaperLib pins. On our toolchain, PaperLib supplies its own versions of
some of them: the sphere spectrum and its stable groups, the Hopf isomorphism on Euclidean spheres, and Milnor K.

## 2. Mapping table: our placeholders and `sorry`s against PaperLib, TauCeti and mathlib

Abbreviations for the pinned URL prefixes:
- **PL** = `https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/`
- **TC** = `https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/`
- **ML** = `https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/`

Verdicts:
- **replace**: a real definition can stand where the axiom is.
- **prove**: the `sorry` can be discharged with existing declarations.
- **RHS**: the sheaf stays a placeholder, but its sections over `Spec k` can be a real group.
- **none**: nothing usable exists.

### 2a. Placeholders in `lean/AtlasOfSpheres/Core.lean`

| Ours (file:line) | Best target | Verdict |
|---|---|---|
| `MotSpace` Core.lean:36 | `AlgebraicGeometry.SmoothOver.SimplicialPresheaf` ([PL AlgebraicGeometry/MotivicHomotopy/BirationalHomotopy.lean#L62](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicGeometry/MotivicHomotopy/BirationalHomotopy.lean#L62)). These are unpointed presheaves of simplicial sets on Sm_S. | none (not pointed, no A¹-local model) |
| `MotSphere` :39 | `BigradedSphere` ([PL AlgebraicGeometry/Motives/BigradedSphere.lean#L83](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicGeometry/Motives/BigradedSphere.lean#L83)) is S^{p,q} in an *abstract* monoidal category, not in H(k). | none |
| `AbSheaf` :42, `.Iso` :45, `.sections` :48, `.sectionsGroup` :51 | `Sheaf (AlgebraicGeometry.SmoothOver.smoothNisnevichTopology (Spec (.of k))) AddCommGrpCat`, built from `SmoothOver` ([PL …/NisnevichExcision/SmoothSite.lean#L126](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicGeometry/MotivicHomotopy/NisnevichExcision/SmoothSite.lean#L126)) and the topology ([#L493](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicGeometry/MotivicHomotopy/NisnevichExcision/SmoothSite.lean#L493)). Sections would be evaluation at `SmoothOver.base`. TauCeti has the big Nisnevich topology on schemes ([TC AlgebraicGeometry/Sites/Nisnevich/Basic.lean#L152](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicGeometry/Sites/Nisnevich/Basic.lean#L152)). | possible, not worth it now: the site is large, has no sheafification and no abelian structure, so `sum`, `modN`, `const` and `IsExtension` cannot follow |
| `UnstablePi` :57 | none. PaperLib's `a1WeakEquiv` ([PL …/BirationalHomotopy.lean#L607](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicGeometry/MotivicHomotopy/BirationalHomotopy.lean#L607)) is the class *generated under 2-out-of-3* by simplicial homotopy equivalences, Nisnevich Čech augmentations and the projections X×𝔸¹→X. That is not the Morel–Voevodsky class: objectwise weak equivalences are not evidently included. Its localization, called `A1HomotopyCategory` in a docstring, should **not** be used as H(k). | none |
| `KMW` :60 | none in PaperLib, TauCeti or mathlib. The atlas already records `kmilnorwitt_carlier` outside these. | none |
| `KM` :63 | Sections only: `TauCeti.MilnorKGroup F n` for fields, defined in PaperLib ([PL AlgebraicGeometry/Motives/MilnorKTheory.lean#L128](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicGeometry/Motives/MilnorKTheory.lean#L128)), or `MilnorKTheory.MilnorKGroup R n` ([PL AlgebraicTopology/HigherKTheoryChromatic/MilnorKTheory.lean#L234](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/HigherKTheoryChromatic/MilnorKTheory.lean#L234)). Both are ℕ-graded; ours is ℤ-indexed. | RHS |
| `GW` :66 | Sections: `HermitianKTheory.ringGW0 k`, symmetric bilinear forms modulo metabolic, valid in characteristic 2 too ([PL Algebra/KTheory/ProjectiveBilinearSpace.lean#L439](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Algebra/KTheory/ProjectiveBilinearSpace.lean#L439)). The alternative is `TauCeti.WittGrothendieckRing` (quadratic forms, [TC LinearAlgebra/QuadraticForm/Witt/Ring.lean#L123](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/QuadraticForm/Witt/Ring.lean#L123)). PaperLib also computes GW(ℝ) ≃+ ℤ×ℤ ([PL Algebra/KTheory/HermitianGrothendieckWitt.lean#L1127](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Algebra/KTheory/HermitianGrothendieckWitt.lean#L1127)), GW(ℂ) ≃+* ℤ ([#L1050](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Algebra/KTheory/HermitianGrothendieckWitt.lean#L1050)) and GW(F_q) ≃+ ℤ×ℤ/2 for odd q ([#L1245](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Algebra/KTheory/HermitianGrothendieckWitt.lean#L1245)). | RHS |
| `WittSheaf` :69 | Sections: `HermitianKTheory.ringWittGroup` ([PL …/ProjectiveBilinearSpace.lean#L455](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Algebra/KTheory/ProjectiveBilinearSpace.lean#L455)) or `TauCeti.WittRing`, which needs `Invertible 2` ([TC …/Witt/Ring.lean#L218](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/LinearAlgebra/QuadraticForm/Witt/Ring.lean#L218)). PaperLib proves W(ℝ) ≃+* ℤ ([PL …/HermitianGrothendieckWitt.lean#L1141](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Algebra/KTheory/HermitianGrothendieckWitt.lean#L1141)) and W(K) ≃ ℤ/2 for separably closed K ([#L1041](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Algebra/KTheory/HermitianGrothendieckWitt.lean#L1041)). | RHS |
| `ZSheaf` :72, `ZeroSheaf` :78 | No constant sheaf, because there is no sheafification. The sections are ℤ and 0 anyway. | none (keep) |
| `GmSheaf` :75 | Sections: **mathlib** `Additive kˣ`; PaperLib is not needed. As a sheaf it would be represented by `SmoothOver.multiplicativeGroup` ([PL …/SmoothSite.lean#L353](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicGeometry/MotivicHomotopy/NisnevichExcision/SmoothSite.lean#L353)). | RHS via mathlib |
| `StablePi` :81, `EtaPeriodicPi` :85 | none | none |
| `AbSheaf.sum` :88, `.modN` :91, `.const` :94, `.IsExtension` :97 | none (they need an abelian category of sheaves) | none |
| `TprimeSheaf` :100, `KSpSheaf` :103, `FSheaf` :106, `PiF0KQ` :112 | none | none |
| `GWSheaf j n` :109 | Sheaf: none. For n = 0, the sections GW^[j]_0(k) could come from PaperLib's 4-periodic shifted dualities on exact categories (`ExactCategoryWithDuality.shifted`, `grothendieckWittGroup`, [PL …/HermitianGrothendieckWitt.lean](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/Algebra/KTheory/HermitianGrothendieckWitt.lean)), but I did not check whether they specialize to vector spaces. | none now |
| `FiniteCdLevelFour` :115 | The level half: `Ring.stufe k ≤ 4` ([PL FieldTheory/QuadraticForm/PythagorasLevel.lean#L230](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/FieldTheory/QuadraticForm/PythagorasLevel.lean#L230)). The cd half: no *definition* of cd_ℓ. PaperLib only characterizes it as a corollary of the `norm_residue_bijective` **megatheorem**. | half replaceable |
| `ContainsQuadClosedSubfield` :118 | Definable in **mathlib** alone (`∃ K : Subfield k, ∀ x : K, IsSquare x`). | replace via mathlib |
| `GWtilde` :121, `.group` :124 | Not found. It would be definable as the fibre product of GW(k) and kˣ over kˣ/kˣ². | none |
| `Sphere`, `Sphere.pt`, `SpherePi` :131–138 | Already mathlib (`HomotopyGroup.Pi`, [ML Topology/Homotopy/HomotopyGroup.lean#L440](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/HomotopyGroup.lean#L440)). **Base point mismatch:** we use e₀, while TauCeti and PaperLib use `TauCeti.sphereNorthPole n` = e_last ([TC AlgebraicTopology/Sphere/CubeQuotient.lean#L104](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/Sphere/CubeQuotient.lean#L104)). | change `Sphere.pt` to e_last |
| `StableStem` :141, `.group` :144 | `PaperLib.TopSequentialSpectrum.stableHomotopyGroup AlgebraicTopology.sphereSequentialSpectrum k` (`k : ℤ`, type `Type`). The definition is the direct limit of π_{d₀(k)+r+2}(S^{n₀(k)+r}); I checked that the index offsets give stem k. Sources: [PL AlgebraicTopology/Spectra/StableHomotopyGroup.lean#L327](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/Spectra/StableHomotopyGroup.lean#L327) and [PL AlgebraicTopology/DyerLashof/InfiniteLoopSpace.lean#L578](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/DyerLashof/InfiniteLoopSpace.lean#L578). The level spaces are exactly our `Sphere n`. TauCeti has `TauCeti.stableStem` only on main (v4.37). mathlib: none. | **replace** |
| `C2Pi` :149, `.group` :152 | none. Ingredients exist: `BasedGSpace` ([PL AlgebraicTopology/Spectra/Stable/GenuineEquivariantSpectrum.lean#L96](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/Spectra/Stable/GenuineEquivariantSpectrum.lean#L96)) and the sign representation `zmod2SignRep` ([PL …/Stable/OrthogonalGroupAction.lean#L737](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/Spectra/Stable/OrthogonalGroupAction.lean#L737)). There is no π^{C₂}_V. | none |
| `C2StablePi` :157, `.group` :160 | none. **Warning:** `sphereEquivOrthogonalSpectrum G` has trivial action on the levels ℝⁿ⁺, and its `categoricalFixedSpectrum H` is levelwise, so its π_* are the *non-equivariant* stems ([PL …/Stable/EquivariantSphereSpectrum.lean#L74](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/Spectra/Stable/EquivariantSphereSpectrum.lean#L74)). Restating even the weight-0 line over it would misformalize the statement. | none |
| `EtalePi` :165, `.group` :168 | No étale or profinite homotopy anywhere. ℤ_[ℓ] is mathlib ([ML NumberTheory/Padics/PadicIntegers.lean#L71](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/PadicIntegers.lean#L71)), as now. | none |
| `AtlasMap` :173, `"stab_classical"` | `stableHomotopyGroupOf k r` (stage → colimit, [PL …/StableHomotopyGroup.lean#L331](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/Spectra/StableHomotopyGroup.lean#L331)) after transport from `SpherePi n i`. Freudenthal itself is only a *class* `IsFreudenthalStabilized` ([#L418](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/Spectra/StableHomotopyGroup.lean#L418)), with consequence `bijective_stableHomotopyGroupOf_of_isFreudenthalStabilized` ([#L760](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/Spectra/StableHomotopyGroup.lean#L760)). No instance is proved for spheres. | replace the map; Freudenthal stays cited |
| `AtlasMap` for realizations, fixed points, `stab_motivic`, `stab_c2` | none | none |
| `AtlasMap` `"completion"` | mathlib `TensorProduct ℤ A ℤ_[ℓ]`, as now | unchanged |

### 2b. `sorry`s that existing declarations would discharge

| Ours (file:line) | Declaration | Source |
|---|---|---|
| `classical_vanishing`, ClassicalUnstable/Rules.lean:28, and the 7 `toda_unstable_table` cells with i < n | `TauCeti.subsingleton_homotopyGroup_sphere_of_lt` ([TC AlgebraicTopology/Sphere/HomotopyGroup.lean#L102](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/Sphere/HomotopyGroup.lean#L102)) | TauCeti v4.36 |
| 7 diagonal cells n = i ≥ 2 | `TauCeti.homotopyGroupSphereAddEquiv` with `EuclideanSpace.basisFun` ([TC …/Sphere/HomotopyGroup.lean#L165](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/Sphere/HomotopyGroup.lean#L165)) | TauCeti v4.36 |
| `pi_i_s1_vanishing`, ClassicalUnstable/Families.lean:18, and cells n1_i2…n1_i12 (11) | `TauCeti.EuclideanSpace.subsingleton_homotopyGroup_sphere` (instance, [TC AlgebraicTopology/UniversalCover/Circle/HigherHomotopy.lean#L121](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/UniversalCover/Circle/HigherHomotopy.lean#L121)) | TauCeti v4.36 |
| cell n1_i1 (π₁S¹ ≅ ℤ) | `Circle.fundamentalGroupMulEquiv` ([TC …/Circle/FundamentalGroup.lean#L341](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/UniversalCover/Circle/FundamentalGroup.lean#L341)) plus mathlib `HomotopyGroup.homotopyGroupEquivFundamentalGroup` ([ML Topology/Homotopy/HomotopyGroup.lean#L452](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/HomotopyGroup.lean#L452)) and a homeomorphism from our sphere to `Circle` | TauCeti + mathlib |
| `classical_hopf_iso`, ClassicalUnstable/Rules.lean:18 | `TauCeti.sphere3ToSphere2PiMulEquiv`, stated on our exact `Sphere 3` and `Sphere 2` ([PL AlgebraicTopology/Sphere/HopfHomotopy.lean#L240](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/Sphere/HopfHomotopy.lean#L240)), plus a change of base point on S² | **PaperLib** (TauCeti has it only on main) |
| cell n2_i3 (π₃S² ≅ ℤ) | `TauCeti.piThreeSphereTwoAddEquiv x`, any base point ([PL …/Sphere/HopfHomotopy.lean#L383](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/Sphere/HopfHomotopy.lean#L383)) | **PaperLib** |
| `serre_stem_1…4`, `freudenthal_iso`/`_edge` in Maps.lean:38–51, `toda_stable_stems.k0` | none ready-made. π^s₀ ≅ ℤ looks reachable from `homotopyGroupSphereAddEquiv` plus the bonding maps on generators, but this is not proved anywhere. | none |
| family `adams_image_of_j_summand` (value `?`, no Lean statement today), and the atlas's own `adams_m` | `AlgebraicTopology.den_bernoulli_div_four_mul_eq_adamsDenom`, which proves den(B₂ₖ/4k) = M_k ([PL AlgebraicTopology/ChromaticHomotopy/AdamsDenominator.lean#L1070](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/ChromaticHomotopy/AdamsDenominator.lean#L1070)). `adamsDenom` is a computable product ([#L541](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/PaperLib/AlgebraicTopology/ChromaticHomotopy/AdamsDenominator.lean#L541)), and M₁…M₆ = 24, 240, 504, 480, 264, 65520 are proved (#L1084–#L1114). With these the kernel can check the atlas's numbers m(2s), s = 4…22, against Bernoulli denominators. The module needs mathlib only (2 modules) and could also be **vendored**. | PaperLib |
| J-homomorphism itself, Adams operations on KO | none anywhere. PaperLib has λ-ring `adamsOp` and an algebraic K⁰(S²) model (`SphereTangentK0`). TauCeti has the arithmetic step of Hopf invariant one (`eq_one_or_eq_two_or_eq_four_of_adamsOperation`, [TC AlgebraicTopology/HopfInvariant/AdamsOperation.lean#L79](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/AlgebraicTopology/HopfInvariant/AdamsOperation.lean#L79)). | none |

### 2c. Motivic statements whose right-hand side becomes real (the left-hand side stays a placeholder)

| Statement (file:line) | Placeholder on the right | Replacement |
|---|---|---|
| `motivic_stable_pi_3_1`, MotivicStable/Entries.lean:19 | `(KM k 3).sections` | Milnor K (PaperLib); `rootsOfUnity` is already mathlib |
| `motivic_stable_pi_1_0` :63, `motivic_stable_pi_2_1` :74 | `(KM k 2).sections`, `(KM k 1).sections` | Milnor K (PaperLib); K^M₁(k) ≅ kˣ is proved there |
| `rondigs_second_stem`, MotivicStable/Families.lean:78 | `(KM k (4-w)).sections` | Milnor K (PaperLib) |
| `motivic_stable_pi_0_0_r`, Entries.lean:96 | `(GW ℝ).sections` | `ringGW0 ℝ`, and PaperLib also gives it ≃+ ℤ × ℤ |
| `or_eta_periodic_witt`, Families.lean:58 | `(WittSheaf k).sections`, `FiniteCdLevelFour` | `ringWittGroup k`; `Ring.stufe k ≤ 4` for the level half |
| `pi_3_2_of_s_3_2_sections`, Unstable/S_3_2.lean:19 | `(GW k).sections` | `ringGW0 k` |
| `pi_2_1_of_s_2_1_alg_closed`, Unstable/S_2_1.lean:52 | `(GmSheaf k).sections` | mathlib `Additive kˣ` |
| `morel_stable_zero_line`, `rondigs_char2_zero_line` (Families.lean:18, :68) | `(KMW k _).sections` | none |

### 2d. What mathlib, or its open PRs, already covers better

- **Bernoulli numbers.** mathlib at our pin has `bernoulli` ([ML NumberTheory/Bernoulli.lean#L197](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Bernoulli.lean#L197)), von Staudt–Clausen ([#L669](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Bernoulli.lean#L669)) and square-free denominators ([#L717](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Bernoulli.lean#L717)). Open PRs: #42304 (Kummer congruence) and #41499 (B₅, B₆ values); #43625 overlaps what is already there. PaperLib adds only den(B₂ₖ/4k) = M_k.
- **Simple connectivity of spheres.** mathlib PR #28246 (Sⁿ simply connected; open, stalled since 2026-09-02) is subsumed by the TauCeti vanishing result above.
- **Kan-complex homotopy groups.** PR #42435 is open; it is not needed for the above.
- **`GmSheaf` sections, `ContainsQuadClosedSubfield`, ℤ_[ℓ] completion.** mathlib alone.
- **Not in mathlib, and no open PR found** (searched 2026-12-06): Milnor K-theory, the Witt and GW rings (mathlib has Sylvester's signature only), stable homotopy groups, spectra, reduced suspension.

## 3. What it would cost

- **Toolchain.** Today it costs nothing: same Lean `v4.36.0`, same mathlib commit, same transitive pins. Afterwards we
  move in lockstep with PaperLib. Every bump of our mathlib waits for a PaperLib tag. TauCeti is already on
  `v4.37.0-rc1`, so one month's drift is to be expected.
- **Supply chain (PLAYBOOK §3.2).** Lake clones three new full repos on top of mathlib's 0.52 GB: formal-papers
  1.25 GB, TauCeti 1.17 GB and cslib-frontier 0.30 GB, as GitHub reports their sizes. Pinning is possible:
  - tag `v4.36.0` in `lakefile.toml`;
  - the commit in `lake-manifest.json` (`73c76b4` for the tag, or `91adefe` for main);
  - TauCeti stays pinned to `d91980b` by PaperLib's manifest.

  PaperLib's history is Copybara bulk imports, so a pin bump cannot be reviewed as a diff of intent. Between the
  tag and main, about 20 hours apart, 5 of the 11 relevant files I compared changed. `lakefile.toml` gained a new
  executable; the four Lean files changed only in blank lines. Prebuilt `.olean`s would come from two
  new sources, `formal-papers-cache` on GCS and `cache.taucetiproject.org`, through PaperLib's own shell and Python
  fetcher. In our workspace `lake exe cache get` may resolve to PaperLib's `cache` executable instead of mathlib's.
  We should call `lake exe mathlib/cache get` explicitly and **build PaperLib and TauCeti from source**, using no
  third-party `.olean`s, unless Konrad decides otherwise.
- **Build time.** Not measured; I built nothing. The import closures, counted by parsing the `import` lines:

  | What we would import | PaperLib modules | TauCeti modules | Lines (PaperLib / TauCeti) |
  |---|---|---|---|
  | Stable stems (`StableHomotopyGroup` + `InfiniteLoopSpace`) | 4 | 304 | 3.7k / 80k |
  | Hopf isomorphisms (`HopfHomotopy`) | 2 | 304 | |
  | TauCeti sphere and circle results alone | 0 | 278 | — / 75k |
  | Milnor K (`Motives/MilnorKTheory`) | 2 | 86 | |
  | GW/W computations (`HermitianGrothendieckWitt`) | 38 | 649 | 36.5k / 158k |
  | `adamsDenom` (`AdamsDenominator`) | 2 | 0 | |
  | **Everything in §2** | 48 | 898 | 45k / 222k |

  Our own Lean is 25 files and 7.8k lines. A cold build of about 900 TauCeti modules will very likely break CI's
  40-minute Lean job unless `.lake/packages/*/.lake/build` is cached (e.g. in a GitHub Actions cache keyed on the
  manifest).
- **Maintenance.**
  - Generated code. Every PaperLib *definition* we use must be read for fidelity, because the README warns that
    definitions may diverge from the mathematics. I read and accept `sphereSequentialSpectrum`,
    `stableHomotopyGroup` (offsets checked), `ringGW0`/`ringWittGroup` and `adamsDenom`. I reject `a1WeakEquiv`
    and the categorical fixed points for C₂.
  - Namespace squatting risks collisions on bumps.
  - Duplicate notions: there are two Milnor K's, and TauCeti main will bring its own versions of the stable stem,
    Hopf and Milnor K. A later move to TauCeti main means rewriting the imports.
  - SPEC §15.5 and `Core.lean`'s docstring say placeholders give way to "a real mathlib definition". They would need
    rewording.

## 4. Recommendation: adopt for these parts, after a measured spike; not as a general base

Adopt for:
1. **The classical stable stem** (`StableStem`, `"stab_classical"`). It removes 2 axioms and gives the 84
   classical-stable statements and 3 motivic ones a real meaning. Freudenthal stays a cited input.
2. **The classical unstable proofs.** About 27 `toda_unstable_table` cells, plus `classical_vanishing`,
   `pi_i_s1_vanishing` and `classical_hopf_iso`, become *proved*. TauCeti v4.36 carries most of this weight;
   PaperLib adds the Hopf isomorphism and π₃S² on our toolchain.
3. **Field-level right-hand sides**: Milnor K, GW, W and the level of a field. Pick one Milnor K and record why.
4. **The `adamsDenom` check** of the image-of-J numbers. It is a cheap kernel check of the Python `adams_m`; vendoring
   this module alone is an alternative.

Do not use, for the reasons in the table:
- PaperLib's motivic layer for `MotSpace`, `UnstablePi` or sheaves;
- its equivariant sphere spectrum for C₂;
- anything that depends on a megatheorem.

Why not a general base:
- The motivic, C₂ and étale atlases gain nothing.
- The repo is two days old, machine-generated and unreviewed.
- The cost is about 2.7 GB of clones and about 900 modules to build or to trust from new caches.
- Our mathlib would be tied to PaperLib's release rhythm.

Most of the value comes from TauCeti, which is human-steered. If the spike is too slow, the fallback is:
- depend on **TauCeti `v4.36.0` alone** (278 modules) for item 2;
- vendor `AdamsDenominator` (Apache-2.0) for item 4;
- define `StableStem` ourselves, mirroring PaperLib's 30-line construction, or wait for TauCeti main's
  `TauCeti.stableStem` at our next toolchain bump.

## 5. Concrete next steps

1. **Konrad decides** whether to run the spike. It is off `main`, in a worktree, and nothing is pushed.
2. **Spike.**
   - In a scratch copy of `lean/`, add `[[require]] name = "PaperLib"` with `rev = "v4.36.0"`, then run
     `lake update PaperLib`.
   - Confirm the manifest pins `73c76b4`/`d91980b` and leaves our existing pins unchanged.
   - Record the clone sizes.
   - Build, from source and with only `lake exe mathlib/cache get`, one test file that imports the six modules of §2.
     Time it on this machine.
   - Check that our non-`module` files can import PaperLib modules.
   - Repeat with TauCeti alone as the comparison.
3. **If it fits in CI** (with an Actions cache of the package builds):
   - **Core.lean.** Replace the `StableStem` axioms by the PaperLib definition and move `Sphere.pt` to e_last. Teach
     `scripts/atlas/lean.py` to render `stab_classical` with `stableHomotopyGroupOf`.
   - **Proofs.** Write the proofs of §2b into the human-owned regions, starting with `classical_vanishing`, the
     diagonal, the S¹ row, `classical_hopf_iso` and n2_i3.
   - **Symbol patterns.** Change the symbol `lean` patterns for the sections of K^M, GW, W and 𝔾ₘ.
   - **New definitions.** Add `ContainsQuadClosedSubfield` (mathlib) and the level half of `FiniteCdLevelFour`.
   - **Numerology lemma.** Add a check of `adamsDenom s` against the atlas for s = 4…22.
4. **Documentation**, all in the same commit as the work, with Konrad's word:
   - SPEC §15.5 and the `Core.lean` docstring;
   - an `efforts` record `paperlib` in `data/atlas.yaml`, noting that TauCeti's tag and main differ and that the
     existing TauCeti records point at main;
   - `STATUS.md`, `CHANGELOG.md` and the `/lean/` page.
5. **PLAYBOOK.** If Lean dependencies beyond mathlib are adopted, add a rule:
   - pin by tag plus commit;
   - build third-party Lean libraries from source, with no foreign `.olean` caches unless decided;
   - check for namespace collisions on every bump;
   - read every imported *definition* for fidelity before the stubs use it.
