# TauCeti for the Atlas of Spheres: how much of our Lean can rest on it

> **Decision (Konrad, 2026-12-07): adopted as recommended.** Pin a TauCeti nightly tag now and
> loosen SPEC §5.4; build TauCeti from source, with a CI cache keyed on the manifest; write the
> adapter; prove what TauCeti proves. Done the same day: `lean/AtlasOfSpheres/TauCeti.lean`, the
> 30 proofs of §3b, `StableStem` and `stab_classical` real (CHANGELOG 2026-12-07). The C₂, motivic
> and étale placeholders stay. The text below is the research as it was before the decision.
>
> Konrad asked (2026-12-07) whether TauCeti's
> `AlgebraicTopology` is "probably the right target". Short answer: **partly.**
> - It is the right target for the **classical** half of the atlas: the same sphere model, honest
>   definitions, and a human-written roadmap that plans exactly our low stems, Freudenthal, EHP,
>   Toda brackets and the image of J.
> - It is not a target for the **C₂-equivariant, motivic or étale** atlases. They hold 283 of our
>   740 statements, and TauCeti has neither code nor a roadmap for them.
> - It is not a road to **mathlib**: TauCeti says it will not upstream.
>
> §6 gives the recommendation and the first steps.

Research of 2026-12-07. Sources:
- **TauCeti.** Tag
  [`main-2026-12-06`](https://github.com/TauCetiProject/TauCeti/tree/79495949403d3364e5683261eab326029b24eeea)
  = `7949594`, with `main` at `b00e16c` (2026-12-07) for activity counts. Full clone, history included.
- **TauCetiRoadmap.** `main` at 2026-12-07.
- **Our side.** `lean/` at `8ace507`, unchanged at `dcd0819`.

Everything was built in a scratch copy outside the repo (§5). Nothing in `lean/` was touched.

Line numbers refer to the tag. Pinned prefixes:
- **TC** = `https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/`
- **RM** = `https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/` (roadmaps are
  Markdown; section numbers are given, since lines move)

This note continues `research/archive/lean-paperlib-comparison.md` (2026-12-06). That note found that TauCeti
carried most of the classical weight inside PaperLib. It read TauCeti only at its `v4.36.0` tag, which
lacked the stable stem and the Hopf results. This note reads TauCeti `main` directly.

## 1. What TauCeti is

- **What.** A Lean 4 library downstream of mathlib, incubated by the Lean FRO and the Mathlib
  Initiative.
  - **Code.** All Lean code under `TauCeti/` is written by AI agents and reviewed by AI agents against
    human-written rubrics (the TauCetiReview repo). A green review plus CI lands a PR through an AI
    merge queue.
  - **Direction.** Humans own the direction: about 930 roadmaps in
    [TauCetiRoadmap](https://github.com/TauCetiProject/TauCetiRoadmap), each a Markdown plan with
    `Suggested.lean` target signatures, a generated `STATUS.md` and a `PROGRESS.md`.
  - **Trust.** The README is candid: "AI formalized definitions are, a priori, untrustworthy". Trust is
    meant to come from review rubrics that hunt mis-formalizations and from building theory on top.
- **Size and pace.** The repo was created 2026-06-02. It has 61,692 commits, 8,137 of them in
  2026-12-01…07, from 204 author names; the busiest is a bot account. It holds 62,120 `.lean` files,
  of which `AlgebraicTopology/` has 1,887 files and 536k lines.
- **Rules that matter to us.**
  - No `sorry`. An axiom audit allows only `propext`, `Classical.choice` and `Quot.sound`, and rejects
    `native_decide`. So, unlike PaperLib, there are no "megatheorem" axioms.
  - Every file is a Lean `module`.
  - Declarations live in `namespace TauCeti`. Some API sits in mathlib's namespaces, for example
    `HomotopyGroup.homeomorphMulEquivOfEq`
    ([TC Topology/Homotopy/HomotopyGroup/Homeomorph.lean#L103](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/Topology/Homotopy/HomotopyGroup/Homeomorph.lean#L103)).
- **Versions.**
  - `main` is on `leanprover/lean4:v4.37.0-rc1`, with mathlib pinned to a mathlib **master** commit
    (`9a422c5`). A bot bumps the pin about hourly.
  - Tags come in two kinds: **toolchain tags** (`v4.36.0`, `v4.37.0-rc1`, …) and nightly
    **`main-YYYY-MM-DD`** tags. The README asks downstream projects to pin one of these, never an
    untagged commit, and says they are "security-audited".
  - At the toolchain tag `v4.36.0` (`d91980b`), the mathlib pin is mathlib's own `v4.36.0` (`fc4f59e`),
    **the same as ours**. The tag predates the stable stem (added 2026-12-04) and the Hopf results we
    want.
- **Upstreaming.** The README says: "We won't push material upstream from Tau Ceti to Mathlib." Mathlib
  contributors may adopt and curate it. So material in TauCeti reaches mathlib only if a human ports it.
- **License.** Apache-2.0, no NOTICE file.

**Relation to PaperLib.** PaperLib pins TauCeti `v4.36.0` and builds its own stable groups and Hopf
isomorphism on top. TauCeti `main` now has its own versions of both. TauCeti's history is reviewable PR
by PR; PaperLib's is Copybara bulk imports. **For the classical side, TauCeti supersedes PaperLib as the
thing to build on.**

## 2. What is there, and what is planned

### 2a. In the code (tag `main-2026-12-06`)

Most of the 1,887 `AlgebraicTopology` files are not about homotopy groups of spheres. They cover:
- singular homology (542 files);
- simplicial complexes and simplicial sets;
- cohomology and DG local systems;
- quasicategories;
- universal covers and the thrice-punctured sphere.

What bears on the atlas:

| Topic | Declarations | State |
|---|---|---|
| Sphere connectivity | `TauCeti.subsingleton_homotopyGroup_sphere_of_lt`: πₖ(Sⁿ, x) trivial for k < n, any base point, any real normed space of dimension n+1 ([TC AlgebraicTopology/Sphere/HomotopyGroup.lean#L111](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/AlgebraicTopology/Sphere/HomotopyGroup.lean#L111)) | proved |
| πₙ(Sⁿ) ≅ ℤ, n ≥ 2 | `TauCeti.homotopyGroupSphereAddEquiv`, via cubical Hurewicz and H̃ₙ(Sⁿ) ([#L191](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/AlgebraicTopology/Sphere/HomotopyGroup.lean#L191)); `…OfFinrankEq` for any normed space ([#L265](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/AlgebraicTopology/Sphere/HomotopyGroup.lean#L265)) | proved |
| S¹ | π_{≥2}(S¹) = 0 for the circle of `EuclideanSpace ℝ (Fin 2)`: instance `TauCeti.EuclideanSpace.subsingleton_homotopyGroup_sphere` ([TC AlgebraicTopology/UniversalCover/Circle/HigherHomotopy.lean#L122](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/AlgebraicTopology/UniversalCover/Circle/HigherHomotopy.lean#L122)); π₁ ≅ ℤ for `Circle`/`AddCircle` | proved |
| Complex Hopf map S³ ⊂ ℂ² → S² ⊂ ℝ³ | `TauCeti.bijective_homotopyGroupMap_hopfSphere2`: π_k(S³) ≅ π_k(S²) for k ≥ 3 ([TC Topology/ComplexProjectiveSpace/Hopf/Sphere2.lean#L73](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/Topology/ComplexProjectiveSpace/Hopf/Sphere2.lean#L73)), `hopfSphere2HomotopyGroupMulEquiv` (#L91), π₃(S²) ≅ ℤ at every base point (#L107) | proved |
| Quaternionic Hopf S⁴ⁿ⁺³ → HPⁿ | LES, π₍ₖ₊₁₎(HPⁿ) ≅ πₖ(S³) for 1 ≤ k ≤ 4n+1 ([TC Topology/QuaternionicProjectiveSpace/Hopf/Exact.lean#L273](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/Topology/QuaternionicProjectiveSpace/Hopf/Exact.lean#L273)). There is no statement about the S⁴ row: HP¹ ≅ S⁴ and π₇(S⁴) are not connected to it | proved |
| Fibrations | LES of Serre fibrations (`TauCeti/Topology/Homotopy/SerreFibration/Exact.lean`); Hurewicz, Serre-class Hurewicz, Whitehead; Eilenberg–MacLane spaces; Serre spectral sequences for some fibrations (over spheres, Hopf, path–loop) | proved, general Serre SS open |
| Suspension | `TauCeti.sphereSuspensionHom` E : πₘ₊₁(Sⁿ) → πₘ₊₂(Sⁿ⁺¹), through the reduced suspension and ΣSⁿ ≃ₜ Sⁿ⁺¹; sends ιₙ ↦ ιₙ₊₁ ([TC AlgebraicTopology/Sphere/Suspension.lean#L57](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/AlgebraicTopology/Sphere/Suspension.lean#L57)) | defined |
| **Stable stem** | `TauCeti.stableStem k := colimit (stableStemSequence k)` in `AddCommGrpCat`, the sequence πₖ₊₂(S²) → πₖ₊₃(S³) → ⋯ under E ([TC AlgebraicTopology/StableHomotopy/StableStem.lean#L69](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/AlgebraicTopology/StableHomotopy/StableStem.lean#L69), [#L93](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/AlgebraicTopology/StableHomotopy/StableStem.lean#L93)). It comes with the inclusions `ι` (#L99), `desc` (#L146) and `ι_eq_zero_iff`. **The only computed fact:** the unit of π₀ˢ has infinite order (#L201). `k : ℕ`, base point the north pole | defined, no values |
| James construction | `JamesReducedProduct`, the James–Hopf map J X → J(X∧X) ([TC AlgebraicTopology/JamesReducedProduct/JamesHopf.lean#L79](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/AlgebraicTopology/JamesReducedProduct/JamesHopf.lean#L79)); J X ≃ ΩΣX is not proved | partial |
| Hopf invariant one | Only the arithmetic last step: `eq_one_or_eq_two_or_eq_four_of_adamsOperation` ([TC AlgebraicTopology/HopfInvariant/AdamsOperation.lean#L78](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/AlgebraicTopology/HopfInvariant/AdamsOperation.lean#L78)); no Hopf invariant | partial |
| Spectra | Symmetric spectra of pointed simplicial sets, point-set level (`AlgebraicTopology/Spectra/`, 18 files). No homotopy groups of spectra, no stable category, no sphere-spectrum stems | partial |

**Not in the code:**
- the Freudenthal theorem, EHP, Whitehead products and Toda brackets;
- any value of a stable stem, not even π₀ˢ ≅ ℤ;
- Steenrod squares and the Adams spectral sequence;
- the J-homomorphism;
- genuine C₂-equivariant homotopy (only Borel constructions, `AlgebraicTopology/ClassifyingSpace/`);
- étale homotopy (only profinite completion of groups);
- anything 𝔸¹. The word occurs only in docstrings of the Nisnevich site in `AlgebraicGeometry/Sites/Nisnevich/`.

### 2b. In the roadmaps

The roadmap **HomotopySpheres** ([RM HomotopySpheres/README.md](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/HomotopySpheres/README.md)) is the one that matters. Its goal is Θₙ (Kervaire–Milnor), Θ₆ = 0, Θ₇ ≅ ℤ/28 and parallelizable spheres. On the way it plans our classical atlas almost word for word:
- **Conventions.**
  - "`Sphere n` in the Lean statements is the unit sphere in `EuclideanSpace ℝ (Fin (n+1))`", which is
    our `Sphere n`.
  - "Stable groups are colimits of standard groups … A family of abstract groups with the expected
    values is not an implementation."
- **3A.3** Suspension and stable stems: colimit in `AddCommGrpCat`, composition products, graded
  commutativity. The colimit has landed; the rest has not.
- **3A.4** Freudenthal for spheres: π_q(Sⁿ) → π_{q+1}(Sⁿ⁺¹) is an isomorphism for 1 ≤ q ≤ 2n−2 and onto
  for q = 2n−1, n ≥ 2. This is our `freudenthal_iso`/`freudenthal_edge`. A general Freudenthal for
  (k−1)-connected CW spaces is planned in **GeneralizedCohomology G2.5**, from homotopy excision. A Morse
  proof of the sphere range is in **RiemannianGeometry R3.4**.
- **3B** The James construction. **3C.1** The integral metastable EHP sequence for n ≥ 2, with
  P(ι₂ₙ₊₁) = [ιₙ, ιₙ]. **3C.3** Toda brackets. **3C.4** Barratt–Toda. **3C.5** The Hopf invariant and
  Hopf invariant one.
- **9.1–9.4** The stable stems 0…6 with generators, in unstable form for n ≥ k+2. 9.4 is a "compatible
  stem table" ℤ{ι}, ℤ/2{η}, ℤ/2{η²}, ℤ/24{ν}, 0, 0, ℤ/2{ν²}. Some targets are named and match our
  stubs up to base point:
  - `sphere_homotopyGroup_fourthStem` (π_{n+4}(Sⁿ) = 0, n ≥ 6) is our `serre_stem_4_stable`;
  - `sphere_homotopyGroup_fifthStem` (π_{n+5}(Sⁿ) = 0, n ≥ 7);
  - `nonempty_sphere_homotopyGroup_sixthStem` (π_{n+6}(Sⁿ) ≅ ℤ/2, n ≥ 8).

  9.2 also plans the odd-primary gap (the p-part of π_kˢ vanishes for k < 2p−3, among others). The
  third stem comes from **StringOrientation S2.3** (π₃ˢ ≅ ℤ/24, π_{n+3}(Sⁿ) ≅ ℤ/24 for n ≥ 5), which is
  our `serre_stem_3_stable`.
- **9A.1** The seventh stem: `nonempty_sphere_homotopyGroup_seventhStem`, π_{n+7}(Sⁿ) ≅ ℤ/240 for n ≥ 9.
  It goes through mod-p Adams towers, the Steenrod (co)bar complex, the e-invariant and real J.

Status from the generated `STATUS.md` (2026-12-03):
- Layer 3 is partial: the James product, the James–Hopf map and the frame/Hopf-construction steps.
- Layers 9 and 10 are untouched; Layer 9A has only a Bernoulli coefficient.
- "Stable stems, Bott periodicity, framed bordism … have not begun". The colimit then landed on
  2026-12-04.

**Other roadmaps**, as surveyed by a subagent and spot-checked:
- **AlgebraicTopology.** It owns the reduced suspension, smash, the loop adjunction (§4.4, §4.8) and the
  fibration LES (§5.5). It says "the sphere Freudenthal theorem belongs to the downstream stable-homotopy
  development".
- **TangentialBordism B4.2.** The Steenrod algebra and the mod-2 Adams spectral sequence of the sphere.
  Untouched.
- **StableHomotopyKTheory.** Symmetric spectra of simplicial sets. No stems except π₁ and π₂ via Moore
  spectra; untouched.
- **EllipticCohomology E4.S.** η, ν, ε, κ and stems 14, 20, 29 via Adams–Novikov. Untouched.
- **EtaleHomotopyTypes.** The étale homotopy type from hypercovers, p-profinite completion of pro-spaces,
  and the Betti–étale comparison (Layers 3, 5, 6). Generic; only profinite completion of pro-groups has
  landed. There is nothing about spheres, 𝔸ⁿ∖0 or Bousfield–Kan completion.
- **Not planned anywhere:**
  - genuine C₂-equivariant homotopy, representation spheres S^{p,q} and RO(C₂)-graded stems;
  - geometric fixed points (they appear only for cyclic groups and the circle, towards TC, in
    KTheoryFiniteLocalFields §4.0);
  - 𝔸¹-homotopy, motivic spheres and Milnor–Witt K-theory. QuadraticFormInvariantsPartII §3.3 has
    unramified Witt sheaves "following Morel"; MotivesAndAlgebraicCycles has Nisnevich sheaves with
    transfers.

## 3. Coverage: ours to theirs

Counts are from the generated blocks of `lean/AtlasOfSpheres/` (740 statements):
- 370 need no placeholder: the classical unstable atlas on mathlib's `SpherePi`.
- 87 need `StableStem`: 84 classical stable values and 3 `stab_classical` map rules.
- 189 are C₂ statements, 92 motivic and 2 étale.

`Core.lean` has 38 `axiom`s (with group instances and `AbSheaf` operations) and 10 `AtlasMap` names.

### 3a. Placeholders in `lean/AtlasOfSpheres/Core.lean`

| Ours | TauCeti | Verdict |
|---|---|---|
| `Sphere n`, `Sphere.pt`, `SpherePi n i` | Same model (mathlib `HomotopyGroup`, unit sphere of `EuclideanSpace ℝ (Fin (n+1))`). TauCeti's `Sphere2` is `sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` ([TC Topology/Sphere/Suspension.lean#L41](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/Topology/Sphere/Suspension.lean#L41)), i.e. our `Sphere 2`. **Base point:** ours is e₀, TauCeti's `sphereNorthPole` is e_last ([TC AlgebraicTopology/Sphere/CubeQuotient.lean#L125](https://github.com/TauCetiProject/TauCeti/blob/79495949403d3364e5683261eab326029b24eeea/TauCeti/AlgebraicTopology/Sphere/CubeQuotient.lean#L125)). Most TauCeti results hold at every base point; only the stable stem and E fix e_last. | keep; consider moving `Sphere.pt` to e_last |
| `StableStem k`, `.group` (k : ℤ) | `TauCeti.stableStem k` (k : ℕ). I read the definition for fidelity and accept it: it is the colimit of the honest suspension maps, E sends ι to ι, and the inclusions are compatible. Negative stems need a convention: our wrapper sets them to 0. | **replace** (2 axioms) |
| `AtlasMap "stab_classical"` | `stableStem.ι k j` after moving the base point from e₀ to e_last (`stabTC` in §5). This covers n ≥ 2; n = 1 adds one E : πᵢ(S¹) → πᵢ₊₁(S²). Index arithmetic: TauCeti's degree is `k + j + 2`, ours is `i.toNat`, and they agree only up to `subst`/casts. | **replace** |
| `AtlasMap` for `stab_c2`, `fixed_points_*`, `real_*`, `complex_*`, `c2_stable_realization`, `stab_motivic` | none, and none planned | none |
| `AtlasMap "completion"` | unchanged (mathlib `TensorProduct ℤ A ℤ_[ℓ]`) | — |
| `C2Pi`, `C2StablePi` (+ groups) | none; not on any roadmap | none |
| `EtalePi` (+ group) | none. EtaleHomotopyTypes plans pro-spaces and p-profinite completion, generic and untouched | none |
| Motivic: `MotSpace`, `MotSphere`, `AbSheaf` and its operations, `UnstablePi`, `StablePi`, `EtaPeriodicPi`, `KMW`, `KM`, `GW`, `WittSheaf`, `ZSheaf`, `GmSheaf`, `ZeroSheaf`, `TprimeSheaf`, `KSpSheaf`, `FSheaf`, `GWSheaf`, `PiF0KQ`, `GWtilde` | none in `AlgebraicTopology`. Outside it, field-level right-hand sides exist, as in the PaperLib note: Witt/GW rings of quadratic forms (`TauCeti/LinearAlgebra/QuadraticForm/Witt/`), Milnor K (`TauCeti.MilnorK`), the Nisnevich site. Out of scope while 𝔸¹ is "not now" | none (sections only) |
| `FiniteCdLevelFour`, `ContainsQuadClosedSubfield` | not algebraic topology; unchanged from the PaperLib note | — |

**Fraction.**
- Of the placeholders: 2 of 38 axioms (`StableStem` and its group), and 1 of 10 map names.
- Of the statements: 87 of the 370 that need a placeholder (24 %) get a real type. Statements needing no
  placeholder would go from 370 to 457 of 740.
- The other 283 (C₂ 189, motivic 92, étale 2) gain nothing.

### 3b. `sorry`s that TauCeti proves today

| Ours | From | Count |
|---|---|---|
| `classical_vanishing` and cells with i < n | `subsingleton_homotopyGroup_sphere_of_lt` | 1 rule + 7 cells |
| diagonal cells n = i ≥ 2 | `homotopyGroupSphereAddEquiv` | 7 cells |
| `pi_i_s1_vanishing` and the S¹ row i ≥ 2 | circle instance | 1 family + 11 cells |
| cell n1_i1 (π₁S¹ ≅ ℤ) | `AddCircle.fundamentalGroupMulEquivInt` (`UniversalCover/Circle/FundamentalGroup.lean`), plus a homeomorphism to our `Sphere 1` and mathlib's π₁ ↔ fundamental group | 1 cell |
| `classical_hopf_iso` and cell n2_i3 (π₃S² ≅ ℤ) | Hopf map, plus `sphereHomeomorphOfFinrankEq` (ℂ² ↔ ℝ⁴) and a base point move | 1 rule + 1 cell |
| `toda_stable_stems.k0` (π₀ˢ ≅ ℤ) | not yet; only "the unit has infinite order" | — |

That is **30 of the 370 classical unstable statements (8 %)**. The other 21 cells of the S² row reduce
to the S³ row through `classical_hopf_iso`, which TauCeti does not compute.

### 3c. What the HomotopySpheres roadmap would add if it lands as written

- Stable stems 0…7 (8 cells of `toda_stable_stems`).
- The 42 unstable cells in the stable range n ≥ k+2, k ≤ 7.
- `serre_stem_1`…`serre_stem_4_stable` and `freudenthal_iso`/`freudenthal_edge` (n ≥ 2).

That is about 56 more statements, and with them the EHP sequence and Toda brackets as tools.

Beyond the roadmap stays:
- every stem from 8 on, i.e. the rest of Toda's range and the Isaksen–Wang–Xu values to 90;
- the about 276 unstable cells outside the stable range, which need case-by-case EHP/Toda
  computations that no roadmap plans;
- the image of J beyond stem 7, and `hopf_edge_suspension_iso`.

## 4. How their definitions fit our statements

- **Same objects.** TauCeti states sphere results on mathlib's `HomotopyGroup` of the unit sphere, at an
  arbitrary base point. Our `SpherePi` is that object with a fixed base point. Results transfer through
  `HomotopyGroup.homeomorphMulEquivOfEq` and a reflection of the sphere that moves one point to another
  (§5, `sphereMove`). No bridging theory is needed.
- **Iso shapes.** TauCeti gives explicit `≃*`/`≃+`; our stubs ask for `Nonempty (… ≃+ …)`, which is
  weaker and fits. `stableStem` is a bundled `AddCommGrpCat`, and its carrier coerces to our
  `Type`-valued `StableStem`.
- **Indexing.** TauCeti indexes by ℕ in the shape `πₖ₊ⱼ₊₂(Sʲ⁺²)`. Our generator writes ℤ-indexed
  statements with `Int.toNat` and `[NeZero i.toNat]`. Every bridge needs a cast between
  `HomotopyGroup (Fin (k+j+2))` and `HomotopyGroup (Fin i)`. TauCeti meets the same problem internally
  (the private `sphereGenLoopClassOfEq` in `StableStem.lean`). It is the main source of friction for
  `stab_classical` statements; the generator should emit the map in TauCeti's shape.
- **Ranges.** The planned Freudenthal range (n ≥ 2; iso for q ≤ 2n−2, onto at 2n−1) matches
  `freudenthal_iso` (i < 2n−1) and `freudenthal_edge` (i = 2n−1). Ours allow n = 1, where they are
  vacuous or about π₁(S¹) → π₀ˢ.
- **Negative stems.** TauCeti has none. Our `StableStem (s − w)` occurs with negative arguments, in
  `fixed_points_negative` and in `freudenthal_iso` for i < n. With the wrapper of §5 they are the zero
  group by convention, which is a definition the atlas would have to own and document.

## 5. Practicalities and the experiment

**Experiment** (scratch copy of `lean/`, outside the repo):
- The lakefile requires only `TauCeti` at `rev = "main-2026-12-06"`, so mathlib comes through it.
- `lean-toolchain` is `v4.37.0-rc1`.
- A new file `AtlasTauCeti.lean` restates stubs against TauCeti.
- Nothing in `lean/` was changed.

- **Resolve.** `lake update` took 2 min 30 s. It cloned TauCeti (1.3 GB checkout) and mathlib, and
  mathlib's post-update hook fetched mathlib's cache (9,166 files). Disk: TauCeti 1.3 GB, mathlib
  7.1 GB, the rest 0.8 GB.
- **Our stubs on TauCeti's toolchain.** `lake build AtlasOfSpheres`: all 25 generated files build
  unchanged on Lean v4.37.0-rc1 and mathlib `9a422c5`, in 9 s. The only new output is a warning per
  mathlib import: "designed for use with the module system; consider adding `module`". Importing
  `module`s from non-module files works.
- **The experiment file** (135 lines). It imports four TauCeti modules and restates our stubs verbatim,
  with `open AtlasOfSpheres`, so `SpherePi` is ours. It builds. `#print axioms` gives:

  | Declaration | Axioms |
  |---|---|
  | `classical_vanishing` (our stub, proved) | `propext, Classical.choice, Quot.sound` |
  | `toda_unstable_table.n3_i3` (π₃S³ ≅ ℤ, proved) | the same three |
  | `pi_i_s1_vanishing` (proved) | the same three |
  | `classical_hopf_iso` (proved: Hopf map, ℂ² ↔ ℝ⁴ homeomorphism, base point moved by a reflection) | the same three |
  | `stabTC k j` (`stab_classical` as a real `→+` into TauCeti's `stableStem`) | the same three |
  | `nontrivial_stableStemTC_zero` | the same three |
  | `toda_stable_stems.k0`, `freudenthal_iso_TC` (restated, still `sorry`) | `sorryAx` + the three |

  So `sync_lean_stubs --status-from-lean` would classify the four as **proved**. The adapter code is
  about 40 lines: a `Unit` equivalence, a sphere homeomorphism from a linear isometry, a reflection
  moving one point to another, the ℤ-indexed `StableStemTC` and `stabTC`.
  - **Effort.** Three compile rounds. Two of the errors came from mathlib's own churn on the master pin:
    `reflection` is now `Submodule.reflection`, and it needed an explicit import.
  - **Where it is kept.** The scratch directory is not durable, so the file and its lakefile are copied
    to the session notes folder (`tauceti-experiment-AtlasTauCeti.lean`, `tauceti-experiment-lakefile.toml`).
- **TauCeti's olean cache was not used.** `scripts/lake-cache-get.sh` is a one-liner, `exec uvx --from
  git+https://github.com/TauCetiProject/TauCetiTools@main tauceti-tools script lake-cache-get.sh`. It runs
  code from an unpinned branch of a third repository. TauCeti was built from source; only mathlib's cache
  was used.

**Lake dependency: yes, but on TauCeti's terms.** With TauCeti as a dependency, its manifest decides
both mathlib and the Lean toolchain.
- On `main` or a nightly tag that means an rc toolchain and a mathlib master commit, against SPEC §5.4
  ("mathlib dependency pinned to a mathlib release tag").
- On a toolchain tag it means mathlib's matching release, as at `v4.36.0`. **TauCeti `v4.37.0`, once
  cut, will contain the stable stem and the Hopf results on a release-tagged mathlib.** That is the clean
  entry point.

**Build time and CI.**
- What we would import is a closure of about 550–600 TauCeti modules: StableStem 421, the Hopf/S² file
  548, everything in §3b 595, about 186k lines.
- **Measured cold build** of the experiment's closure: **583 TauCeti modules from source in 2 min 36 s**
  wall, on this machine's 16 cores, peak RSS 3.4 GB, 954 MB of build output. It ran on top of mathlib's
  cache, and the trace logs show local `lean` runs, not downloads. GitHub's standard runners have 4 cores,
  so expect roughly 10–15 minutes there: an estimate, not measured.
- Our CI Lean job has a 40-minute timeout, so a from-source build probably fits even uncached.
- An Actions cache of `.lake/packages/*/.lake/build`, keyed on `lake-manifest.json`, would still make it
  cheap. TauCeti's own olean cache is not needed. If it is ever wanted, its fetcher would have to be
  pinned or replaced by a plain download.
- This holds only for the closure we import. TauCeti's README warns that the whole library takes hours.

**License.**
- Apache-2.0 as a dependency is compatible with our MIT code; nothing is copied.
  `scripts/third_party.py` already reads `lean/lake-manifest.json` and the packages' LICENSE files, so
  `THIRD_PARTY_NOTICES.md` would pick TauCeti up on regeneration.
- Mirroring a definition into `Core.lean` (as SPEC and the PaperLib decision allow) means keeping the
  Apache-2.0 notice and attribution with the copied text (Apache §4).

**Risks.**
- **Fidelity.** Every TauCeti *definition* a statement rests on must be read, as with PaperLib; proofs need
  not be. Read for this note and accepted:
  - `stableStemSequence`, `stableStem`, `stableStem.ι`;
  - `sphereSuspensionHom`, `sphereNorthPole`;
  - `hopfSphere2`, the explicit formula in its docstring, which I did not check against the code;
  - the statements of `subsingleton_homotopyGroup_sphere_of_lt` and `homotopyGroupSphereAddEquiv`.
- **Churn.** About 1,200 commits a day.
  - Of the files we would import, `Sphere/HomotopyGroup.lean` changed 12 times in 30 days and
    `Sphere/CubeQuotient.lean` 9 times; `StableStem.lean`, `Sphere/Suspension.lean` and `Homeomorph.lean`
    changed once each.
  - `Sphere/` has no `@[deprecated]` aliases, so renames break downstream without warning.
  - Pin by tag, and bump deliberately.
- **Namespaces.** Some TauCeti API sits in mathlib's namespaces (`HomotopyGroup.*`). Mathlib and TauCeti
  move together, so this is TauCeti's problem, unless we also import a mathlib that is not TauCeti's pin.
- **mathlib goal.** Konrad's goal includes tracking mathlib. TauCeti does not upstream, so proofs resting
  on TauCeti are a step towards "Lean-checked" and not one towards "in mathlib". The `translatable`
  notes of the `tauceti_*` efforts in `data/atlas.yaml` say "porting is upstreaming". They should say
  that TauCeti itself will not do it.
- **Roadmap ≠ delivery.** HomotopySpheres Layers 9–9A are large. Freudenthal depends on
  AlgebraicTopology Stage 4 item 8 and RiemannianGeometry R3.4; the stems depend on StringOrientation,
  EllipticCohomology and TangentialBordism. None of it has a date.

## 6. Recommendation and first steps

**Build the classical atlases on TauCeti, through one thin adapter, from its next toolchain tag; track
it for the rest; keep mathlib as the long-term target.** Concretely:

1. **Konrad decides** between two options.
   - (a) Wait for TauCeti `v4.37.0` with mathlib `v4.37.0`. This keeps SPEC §5.4 as it is.
   - (b) Depend on a nightly `main-YYYY-MM-DD` tag now. This loosens §5.4 to "TauCeti's pin".

   In both cases the dependency is TauCeti alone, not PaperLib. PaperLib stays referenced.
2. **CI first.**
   - Cache `.lake/packages/*/.lake/build` keyed on the manifest.
   - Measure the cold build on a 4-core runner. Locally it was 2.5 min; CI is estimated at 10–15.
   - Build TauCeti from source. Do not use its unpinned `uvx` cache fetcher.
3. **An adapter, `lean/AtlasOfSpheres/TauCeti.lean`**, hand-written like `Core.lean`, along the lines of
   the experiment:
   - `StableStem` as TauCeti's `stableStem`, with 0 in negative degrees;
   - the base-point move and `stab_classical`.

   Optionally move `Sphere.pt` to e_last, so that the move disappears. Then delete the `StableStem` axioms
   from `Core.lean`. In `scripts/atlas/lean.py`, emit the `stab_classical` statements in TauCeti's
   `πₖ₊ⱼ₊₂(Sʲ⁺²)` shape. `/lean/` then counts 457 placeholder-free statements.
4. **Proofs.** Fill the 30 statements of §3b in the human-owned regions, starting with the four the
   experiment proves. `sync_lean_stubs --status-from-lean` will report them as proved; no foreign axioms
   are involved.
5. **Records.** Update the `tauceti_*` efforts in `data/atlas.yaml`:
   - the stable-stem and Hopf files at a pinned tag;
   - "TauCeti does not upstream to mathlib";
   - Freudenthal planned in HomotopySpheres 3A.4 and GeneralizedCohomology G2.5;
   - the roadmap's named targets `sphere_homotopyGroup_fourthStem`, `…fifthStem`, `…sixthStem` and
     `…seventhStem` against our `serre_stem_*` and table cells.

   Also SPEC §5 and the `Core.lean` docstring, which say placeholders give way to "a real mathlib
   definition". All of this goes in the same commit as the work, with Konrad's word.
6. **Watch, don't wait.**
   - Re-run §3b's count at every TauCeti tag. The next yield is π₀ˢ ≅ ℤ (9.4) and Freudenthal (3A.4).
   - For C₂, motivic and étale there is nothing to build on. If Konrad wants them Lean-checked, they need
     a roadmap of their own. TauCeti accepts human-written roadmaps, so "genuine C₂-equivariant spheres
     and RO(C₂)-graded stems" could be proposed there. That is a separate decision.
