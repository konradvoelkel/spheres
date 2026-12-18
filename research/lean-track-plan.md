# The Lean track: the plan from here, and the ten milestones behind it

> **Two plans in one file.** *The plan from here* (2026-12-18) is proposed and waits for Konrad: nothing of it is started. *The ten milestones*
> (2026-12-17) were worked on without waiting for approval; their report and their routes follow. A route marked **ours** is an argument checked by
> reading, not in Lean. Decisions that are Konrad's are at the end; nothing here waits for them silently.
> The older plan with the history of each package is [`lean-next-steps.md`](lean-next-steps.md).

## The plan from here (proposed 2026-12-18; nothing of it is started)

Sizes: S is one or two files, M several files (some hundred lines of Lean), L a theory of its own (a thousand lines or more, and a route that
may fail).

### Where the track stands

| Atlas | Statements | Proved |
|---|---|---|
| classical unstable | 1,859 | 43 |
| classical stable | 247 | 4 |
| `SO(n)` | 361 | 17 |
| `SU(n)` | 135 | 6 |
| `Sp(n)` | 42 | 2 |
| exceptional groups | 321 | 0 |
| `C₂` stable | 237 | 29 |
| `C₂` unstable | 6 | 6 |
| motivic stable | 126 | 0 |
| motivic unstable | 53 | 4 |
| `η`-periodic, étale | 10 | 0 |
| maps between the atlases | 40 | 19 |
| **all** | **3,437** | **130** |

49 items have no statement.

### What the ten milestones showed

- **The cheap layer is used up.** Since the first stem, every proof cost a file or more for one to four statements. The search for statements that
  follow from proved ones finds nothing.
- **About 2,900 of the 3,307 unproved statements are out of reach of any plan of this size.** They are table cells from the third stem on (Toda's
  composition method, the Adams spectral sequence), the classical groups above degree 6, the exceptional groups, and the motivic values, which rest on Morel's
  theorems. For them `citation_checked` stays the top for the foreseeable future. The numbers behind this: of Toda's integral tables, 9 unproved cells
  are in stem 2, ten in each of the stems 3 to 10, nineteen in each stem from 11 on; the `p`-primary tables start at stem 20.
- **The first goal, every item on formalized notions, is close:** 49 items are left, and for each the reason is known.
- **The pinned TauCeti (2026-12-07) is larger than this track has used:** Serre's theorems modulo a class, Eilenberg–Mac Lane spaces through the path
  fibration, a Serre spectral sequence with more files than the bottom row I surveyed, Thom and Gysin for vector bundles, symmetric spectra, a
  Bousfield localization of categories. It has no Steenrod operations beyond `Sq¹` on degree one, the James–Hopf map but no EHP sequence, and no Bott periodicity of the groups.

So three kinds of work are left: finishing the statements, a short list of proofs within reach of the tools built here, and single tools that each
open a group of statements. In that order below; the order between phases 2 and 3 is yours.

### Phase 0: done (2026-12-18)

1. **What TauCeti added since the pin.** The pin is the tag `main-2026-12-06`; the newest is `main-2026-12-17` (12,567 files added, 243 of them in
   algebraic topology; read from the file lists of the two tags and the headers of the files named here).
   - **The whole second page of the Serre spectral sequence over any base:** `E²_{n,q} ≅ H_n(B; H_q(F))` for every row and column, the fibre homology as
     a local system (`AlgebraicTopology/Singular/Fibration/ArbitraryBase/SecondPage.lean`, through Brown's model in
     `DGLocalSystem/Path/BrownModel/SpectralSequence/ArbitraryBase.lean`). The pinned version has the bottom row and the column 0 only. This is what T4
     waited for: with two rows the spectral sequence is a Gysin sequence. It is also the entrance to the homology of `K(ℤ/2, n)` (phase 3a).
   - Smaller: path-connected H-spaces are abelian spaces (`Topology/Homotopy/HomotopyGroup/HSpace.lean`), pointed homotopies of James' reduced
     product, the cohomology ring of `ℂPⁿ` in its own folder, cross products, reduced generalized homology theories, stable quasicategories.
   - Not there: Steenrod squares, an EHP sequence, Bott periodicity of the groups, anything motivic beyond a base change of the Nisnevich site; the new
     octonion files are about the split octonions.
   - What raising the pin costs: Lean `v4.37.0-rc1 → v4.37.0`, mathlib eleven days on; of our 166 direct imports from TauCeti one file moved
     (`Cellular/ComplexProjective/Cohomology.lean` became a folder) and 47 changed; the part of TauCeti we import is rebuilt once, locally and in CI.
     Whether to raise it is Konrad's decision (at the end).
2. **The source's definition behind `cd k ≤ 2`** is read (at the end, first decision).

### Phase 1: every item stated (49 → between 12 and 25)

| # | Items | What is needed | Size |
|---|---|---|---|
| 1a | 9: seven over fields with `cd k ≤ 2`, and two completed entries over such fields | your decision, then one term in the generator | S |
| 1b | 3 completed at `(2, η)` (a base rule from `ℂ`, and two map rules that also need 1c) | the completion at `η` by the same universal property as at `ℓ`: `η` acting on the homotopy sheaves of an object of `SH(k)` | M |
| 1c | 14 map rules that hold after completion (Dugger–Isaksen, Gheorghe–Isaksen, Heller–Ormsby, Stahn; one of `G₂ → Spin(7)`) | the `p`-completion on the classical and `C₂` side (for finitely generated groups: `⊗ ℤ_p`), and the realization of a completed sphere | M to L |
| 1d | 6 maps | the covering `SU(4) → SO(6)` (with its proof, phase 2b); `J` compatible with suspension for its two stable rules; `Spin(9) → F₄`; the stabilization and the complex realization out of a sheaf of sets | M each |
| 1e | 7 symbols | `FA1` by its universal property, `pi_kq` where 2 is not invertible (M, 3 items); `Hmot` and `KadamsQ` need motivic cohomology and Adams operations (L, 4 items) | M, L |
| 1f | 4 others | an unstable item completed at 3; a value with a symbol inside a localization; two rationalizations of sheaves of sets and of groups | M |
| 1g | 6 without a value | five are open (four values, one cell) and have no statement: to be said on the page instead of counted as missing; one bound the generator cannot read | S |

Left after it: the five open values, `Hmot`, `KadamsQ`, `Spin(9) → F₄`, `G₂ → Spin(7)`, and what of 1c does not close.

### Phase 2: proofs within reach (each M; eleven statements, then a row of the `C₂` table)

| # | Statement | Route | Statements |
|---|---|---|---|
| 2a | `π₅(SO(7)) = π₅(SO(9)) = 0` | `x ↦ r_x r_b : S⁵ → SO(6)` dies in `SO(7)` and has degree 2 on `S⁵`; route under "Open" in the report, the pieces of TauCeti are found | 2 |
| 2b | `spin_cover_su_iso` | `SU(4)` acts on the real form of `Λ²ℂ⁴`; kernel `±1`, onto by dimension and connectedness, or by generators as for `Sp(2) → SO(5)` | 1 rule |
| 2c | `π₁` to `π₄` of `G₂` | `G₂` acts on `S⁶ ⊂ Im 𝕆` with stabilizer `SU(3)`; the orbit map is a fibration, and `π₄(SU(3)) = 0` is proved. The first proofs of the exceptional atlas, and a check of the definition of `G₂` | 6 |
| 2d | `π^{C₂}_{1,4}`, `π^{C₂}_{2,4}` | the extension by `π_{p+1}(Sᵖ)` splits; then the row `b` in general, from the degree of `−1` on `S^{(b−1)σ}` | 2, then a row |

### Phase 3: one tool (each L; one at a time, a spike before the commitment)

| # | Tool | Opens | Risk |
|---|---|---|---|
| 3a | **The second stem**: `η₃η₄ ≠ 0` (`π₅(S³)` is already a quotient of `ℤ/2`, by T3) | `serre_stem_2`, 9 cells of Toda's table, `π^s_2`, `π₅` of `SO(3)`, `SO(4)`, `SO(5)`, `Sp(2)`: 15 statements, and it is the door to every later stem | Three routes, none short: `H₅(K(ℤ/2, 3))` by the path fibrations, which needs the spectral sequence beyond its exact sequence; the EHP sequence, from TauCeti's James–Hopf map; `Sq²` with the Adem relation `Sq²Sq² = Sq³Sq¹` on a complex with three cells. The spike decides |
| 3b | **A Gysin sequence for a fibration with a rational sphere as fibre** | T4, Serre's rational theorem: three families (`serre_rational_unstable_zero`, `_q`, `serre_rational_stable_zero`) | TauCeti has the whole second page since `main-2026-12-17` (phase 0); with the pin raised, what is left is the Gysin sequence of a spectral sequence with two rows, and the route of T4 |
| 3c | **Bott periodicity of `U`** | `su_stable_z`, `su_stable_zero`, ten cells of `SU(n)`; the real case (six statements, ten cells) is a second theory | Larger than 3a and 3b together; only if TauCeti moves there |
| 3d | **V4, V5**: `𝔾ₘ^{∧q}` and the simplicial circle | four motivic families, the first motivic values beyond `𝔾ₘ` | The `𝔸¹`-invariance of a sheafified quotient, and `H¹_Nis(U, ℤ) = 0`; a design page first |

Recommended: 3a.

### Phase 4: what is stated is what the literature means

- **A completion of the sphere exists in our `SH(k)`** (L). Until then the 65 statements about it would be empty if none existed.
- **Yokota's Lemma 4.1.1 and the Jacobi identity of `𝔢₈` in Lean** (M to L): the definitions of `E₇` and `E₈` contain formulas that are checked numerically only.
- 2c serves this phase for `G₂`.

### Phase 5: towards mathlib and TauCeti (prepared only; nothing leaves without you)

The general files of this track, to be listed in `lean-upstream.md` with what each would need: cubes compressed relative to the boundary
(`CubeCompression.lean`), lifting in fibres (`FibreLifting.lean`), the splitting for spheres with a multiplication, the first stem, the coverings
`Sp(2) → SO(5)` and `Sp(1) → SO(3)` on matrices, the Bott map of `SU(2)`, the completion by its universal property. The open points of
`lean-refactoring.md` (§7.2, §7.3, §7.5) belong here.

### Not planned

- T7, the half on `p`-local vanishing: no cell of the atlas is such a statement.
- T8 (Freudenthal for `n`-connected spaces, Blakers–Massey): no statement of the atlas needs it. Only if it is wanted for TauCeti.
- The image of `J`, the values with `K^MW`, the stems from 3 on: as under "Not reachable" below.

### Order

Phase 0, then phase 1 (1a, 1g, 1b, 1f, the M items of 1e, 1d with 2b, then 1c), then phase 2 (2a, 2c, 2d), then the spike of 3a. Phases 4 and 5 where a step of
theirs is cheap next to another one (2c for `G₂`), otherwise after phase 3. A full check and a report after each phase; push and deploy only on your word.

## Report on the ten milestones (2026-12-18)

Every proof below builds with `lake build` and depends only on `propext`, `Classical.choice`, `Quot.sound`.

**Proved** (61 → 130 statements):

- T1: `hopf_edge_suspension_iso` and `hopf_splitting_s4_s8` (`HopfBundle.lean`, `HopfSplitting.lean`).
- T2: `serre_stem_1`, `πₙ₊₁(Sⁿ) ≅ ℤ/2` for `n ≥ 3`, with the cells of the first stem in the sphere tables, `π₄(S²)`, `π^s_1`, and `π₄` of `SO(3)`, `SO(4)`, `Sp(2)`
  (`LoopCup.lean`, `ProjectivePlane.lean`, `FirstStem.lean`).
- T3: `freudenthal_even_sphere_2n_surjective` (`FibreLifting.lean`, `FreudenthalEven.lean`).
- 22 cells of the stable `C₂` tables in the stems `−1` and `−2`: they are `π^s_{s−w}` by the fixed-point map, which was proved bijective for `s < 0` before.
- T5: `c2_freudenthal_iso` and `c2_freudenthal_edge`, the equivariant suspension theorem for `C₂` and the representation spheres (`CubeCompression.lean`,
  `EquivariantCompression.lean`, `SphereLoopMap.lean`, `EquivariantLoops.lean`, `EquivariantConjMaps.lean`, `EquivariantFreudenthal.lean`). Not by the five lemma of
  the plan but by compressing cubes one free cell at a time; the route is under T5 below.
- Three cells of the stable `C₂` table in the stem `0` (`EquivariantStableZero.lean`): `π^{C₂}_{0,0} ≅ ℤ ⊕ π^s_0`, `π^{C₂}_{0,1} = 0`, `π^{C₂}_{0,2} ≅ ℤ`. The
  stabilization is additive, so a group in the stable range is the stable stem; the unstable values were proved before (the equivariant degree, the two rows
  with a trivial target), the middle one sits at the edge of the range, where the stabilization is onto.
  With the first, the family `heller_ormsby_rational_c2_zero` (`π^{C₂}_{0,0} ⊗ ℚ ≅ ℚ ⊕ ℚ`).
- The covering `Sp(2) → SO(5)` (`SpinFive.lean`): conjugation on the Hermitian quaternion matrices of trace zero; kernel `±1`, onto because pairs of
  reflections generate `SO(5)` (TauCeti) and a unit vector acts as minus a reflection. So `πᵢ(SO(5)) ≅ πᵢ(Sp(2))` for `i ≥ 2`, and three cells:
  `π₄(SO(5)) ≅ ℤ/2`, `π₃(SO(7)) ≅ π₃(SO(9)) ≅ ℤ` (`π₃(SO(n)) ≅ ℤ` for `n ≥ 5`).
- T6, the first part (`BottMap.lean`): `π₄(SU(3)) = 0` and `π₅(SU(3)) ≅ ℤ`, so `π₄(SU(n)) = 0` and `π₅(SU(n)) ≅ ℤ` for `n ≥ 3`, four cells of `SU(3)` and
  `SU(4)`. The Bott map
  `(v, t) ↦ R_v(2πt) R_b(2πt)⁻¹` is a homeomorphism `ΣS² ≃ SU(2)` and extends from the equator `S³ ⊂ S⁵` to `ΣS⁵ → SU(3)`; the route is under
  "T6, as built" below. Then `π₄(SO(n)) = 0` for `n ≥ 6` (`RealificationSix.lean`), two cells of `SO(7)` and `SO(9)`: the realification
  `SU(3) → SO(6)` and the covering `Sp(2) → SO(5)` agree on `Sp(1)`. The same square in degree 5 gives the cell `π₅(SO(6)) ≅ ℤ`.
- Two cells in weight 3 (`EquivariantFixedBoundary.lean`, `EquivariantLoopFixed.lean`, `EquivariantStableThree.lean`): `π^{C₂}_{0,3} ≅ ℤ/2` and
  `π^{C₂}_{1,3} ≅ ℤ/2`. The route is under "The cells of weight 3, as built" below.

**Stated, not proved** (3,026 → 3,437 statements; 49 items of the atlas have none, 217 before):

- T10, M4: 22 statements of motivic items with the characteristic inverted or rationalized (`LocalizedSheaves.lean`).
- T10, M5 and M6: 65 statements of 22 stable motivic items completed at 2 (`MotivicCompletion.lean`): five entries, the 46 cells of Dugger–Isaksen's three
  tables, eleven families of non-zero classes, the vanishing in negative stems over `ℂ` and the two base rules from `ℂ`. The completed sphere is not
  constructed: a statement holds for every object of `SH(k)` under the sphere with the universal property of the completion (below, Decisions).
- 321 statements of the exceptional atlas, every cell of it: `G₂`, `F₄`, `E₆`, `E₇` and `E₈` are defined (`ExceptionalGroups.lean`); the maps are not.
  Three of them (`π₁` of `E₆`, `E₇`, `E₈` at 2) need `π₁` of a topological group to be commutative, which is proved (`TopologicalGroupPi.lean`).
  The definitions of `E₇` and `E₈` contain transcribed formulas; `lean/numerics/yokota_check.py` checks them numerically (below, Decisions).

**Open** (what of it is planned is in the plan above):

- T4 (Serre's rational theorem) waits for a Gysin sequence over a base that is not a sphere (below); with it T7.
- T6: `π₄(SU(3)) = 0`, `π₅(SU(3)) ≅ ℤ`, `π₄(SO(6)) = 0` and `π₅(SO(6)) ≅ ℤ` are proved (above). Not proved: the cells that need the second stem (below). T8, T9: not started.
- More cells of the stable `C₂` tables: the two of weight 3 without an extension problem are proved. The next ones with a trivial target
  (`π^{C₂}_{1,4}`, `π^{C₂}_{2,4}`, both `(ℤ/2)²`) need the extension to be split: `π^{C₂}_{p+1,4}(S^{p,0})` is an extension of `π^{C₂}_{p,3}(S^{p,0}) = ℤ/2` by
  `π_{p+1}(Sᵖ) = ℤ/2`, and the exact sequence does not decide between `ℤ/4` and `(ℤ/2)²` (classically: the top cell of `RP³` splits off after one suspension).
  Not started.
- The rule `spin_cover_sp_iso` is stated and proved (2026-12-18, `SpinCover.lean`): `spinCoverSp n m i h` is the map of `πᵢ` of the covering `Sp(n) → SO(m)`,
  where `h` says that `(n, m)` is `(1, 3)` or `(2, 5)`; the generator writes the target index of a map that exists for single groups as the line through
  its points (`2n + 1`), and the statement's condition `n = 1 ∨ n = 2` gives `h`. `spin_cover_su_iso` (`SU(4) → SO(6)`) needs that covering, which is not built.
- `π₄(SO(n)) = 0` for `n ≥ 6` is proved (2026-12-18, `RealificationSix.lean`): the realification `SU(3) → SO(6)` restricts on `SU(2)` to the image of
  `diag(1, a)` under `Sp(2) → SO(5)` (right multiplication by `ā` on `ℍ = ℂ ⊕ ℂ j`), and `Sp(1) → Sp(2) → SO(5) → SO(6)` is onto on `π₄`. `π₅(SO(6)) ≅ ℤ`
  follows in the same way (the square makes `π₅(SO(5)) → π₅(SO(6))` zero). Left in degree 5: `π₅(SO(3))`, `π₅(SO(4))`, `π₅(SO(5))` need `π₅(S³)` (the
  second stem, not proved); `π₅(SO(7)) = π₅(SO(9)) = 0` needs that the boundary `π₆(S⁶) → π₅(SO(6))` is onto. A route for that without unwinding the
  boundary map: `T(x) = r_x r_{e₀} : S⁵ → SO(6)` (two reflections) extends over a hemisphere of `S⁶` in `SO(7)`, so its class dies in `SO(7)`, and
  `T(x) e₀ = 2⟨x, e₀⟩x − e₀` doubles the angle from `e₀`; what is missing is that this map is the square on `π₅(S⁵)` (degree 2). Worked out, not coded: with the base point `b` on the equator (`b ⊥ e₀`) and a
  generalized loop of `S⁵` at `b` that is symmetric under `t ↦ 1 − t` and the reflection in `e₀`, the composite is the concatenation of two loops that are
  each bijective off the boundary (generators, by TauCeti's `isIso_hurewicz_of_forall_ne`), and the second is the first up to the reflection and the
  reversal; that a reflection acts by `−1` is in TauCeti on homology (`reducedSingularHomologyFunctor_map_reflection_unitSphereMap`), not on `π₅`. The rule
  `spin_cover_su_iso` needs the covering `SU(4) → SO(6)` (not built).
- No cell of the tables is a `p`-local vanishing below the first `p`-torsion (stem `< 2p − 3`): the `p`-primary tables start at stem 20. So that half of
  T7 would prove no cell.
- T10: 43 motivic items have no statement; most wait for a definition (the completion at `η`, the realizations on completions, `H_mot`, the Adams
  eigenspaces) or for a decision.
  The zeroth line over `ℤ_(p)` is stated on `MilnorWittK.degree`, the presentation over the ring (Röndigs, Definition 2.1, read in the cached text of arXiv v2).
  The uniform torsion bound `aery_uniform_torsion_bound` is stated as `∃ N > 0, ∀ k perfect, N • 𝟙 = 0` on the sheaf with the characteristic inverted,
  for each stem and weight: the field is quantified after the number.

**Decisions waiting for Konrad** (at the end): the cohomological dimension in `cd k ≤ 2` (blocks seven items); to confirm, the statements with the characteristic inverted on
the groups of sections, the two data edits of notation, `ringChar k ≠ 2` over `F_q`, and the definitions of `G₂`, `F₄`, `E₆`, `E₇` and `E₈` (the last two
contain transcribed formulas whose identities are checked numerically, not in Lean); from before, the orientation of the realization maps.

## State at the start (`279739a`)

2,429 of the generated statements are unproved, nearly all of them values in tables. 61 are proved. `c2_equivariant_degree` (`q ≥ 2`) is
**already proved** on `main` by the shorter route through the reflection `ρ` (`EquivariantDegreeRow.lean`), so it is no milestone here.

**What changed the order.** The pinned TauCeti has much more than the older notes assume: Hurewicz modulo a Serre class and
rationally, `n`-connected covers and induction along the Whitehead tower, the homology of `ΩSⁿ` with multiplication by its generator,
James' reduced product and the James–Hopf map, the Serre spectral sequence, cup products of products of spheres, and a Hopf invariant. With our
`FibreHomology.isZero_fibre`, which holds over every ring, that is enough for classical statements that the notes had parked. One of them,
the first stem, settles about twenty cells in four atlases. So the classical part comes first.

## The milestones

Sizes: S is one or two files, M several, L a theory of its own.

| # | Goal | Statements | Files | Size | Needs |
|---|---|---|---|---|---|
| T1 ✓ | Spheres with a multiplication: the suspension `πᵢ(Sⁿ) → πᵢ₊₁(Sⁿ⁺¹)` is injective for `n = 1, 3, 7`, and splits off | `hopf_edge_suspension_iso`, `hopf_splitting_s4_s8` | new: `HopfBundle.lean`, `HopfSplitting.lean`; `Maps.lean`, `ClassicalUnstable/Rules.lean` | M | – |
| T2 ✓ | The first stem: `πₙ₊₁(Sⁿ) ≅ ℤ/2` | `serre_stem_1`; the cells of stem 1 of the sphere tables, `π₄(S²)`, `toda_stable_stems.k1`, and what follows from `S³` for `SO(3)`, `SO(4)`, `Sp(2)` | new: `LoopCup.lean`, `ProjectivePlane.lean`, `FirstStem.lean` | M to L | – |
| T3 ✓ | One step past the edge for even spheres | `freudenthal_even_sphere_2n_surjective` | new: `FibreLifting.lean`, `FreudenthalEven.lean` | M | the cup product of T2 |
| T4 (waits, see below) | Serre's theorem: the rational homotopy of spheres | `serre_rational_unstable_zero`, `serre_rational_unstable_q`, `serre_rational_stable_zero` | new: `RationalEilenbergMacLane.lean`, `SerreRational.lean` | L | T2 |
| T5 | The equivariant Freudenthal theorem (E5) | `c2_freudenthal_iso`, `c2_freudenthal_edge` | new: `EquivariantFreudenthal.lean` | L | – |
| T6 | Values that follow from the low stems and the fibrations between the groups | cells of degree `≤ 5` of `SU`, `SO`, `Sp` | `ClassicalGroupsValues.lean` and the generated tables | M | T2 |
| T7 | The second stem, and `p`-local vanishing below the first `p`-torsion | `serre_stem_2`; the cells `⊗ ℤ_p ≅ 0` of low stem | new | L | T2, T3, T4 |
| T8 | F2 converse, then Freudenthal for `n`-connected spaces and Blakers–Massey (F7, F8) | none | `CartesianUpTo.lean` and new files | L | – |
| T9 | V4, V5: the smash powers of `𝔾ₘ` and the simplicial circle | `gm_smash_discrete_vanishing`, `gm_smash_higher_contractions`, `simplicial_circle_contracted`, `simplicial_circle_higher_vanishing` | a design page, then `Motivic*.lean` | L | – |
| T10 (M4 ✓) | The 83 items without a statement (M4–M9 of `lean-next-steps.md` §3), the localized sheaves (M4) first: 67 are left | new statements, no proofs | the generator, `SmoothNisnevich.lean`, new files | L | – |

Order: T1, T2, T3, T4; then T5; T6 whenever a value it needs is proved. T7–T10 as far as the budget goes, T10 (M4) before T8, because T8 proves no
statement of the atlas.

### The routes

**T1 (ours).** If `Sⁿ` is an H-space, James' construction `J(Sⁿ)` maps back to `Sⁿ` (multiply the letters), or, without James, the Hopf
construction `S²ⁿ⁺¹ → Sⁿ⁺¹` is a fibration with fibre `Sⁿ` whose inclusion is null-homotopic. Its boundary map is then a left inverse of the suspension up to an
automorphism. So the suspension is injective in every degree, and `π_i(Sⁿ⁺¹) ≅ π_{i-1}(Sⁿ) × π_i(S²ⁿ⁺¹)`. At the edge `i = 2n − 1` it is also onto (Freudenthal), and one
more suspension is already stable.

**T2 (ours).** `π₄(S³)` is generated by the suspension `Eη` (Freudenthal at the edge). Complex conjugation on `S³ ⊂ ℂ²` has degree `+1` and covers a reflection of
`S²`, so `Eη = −Eη`. It is not zero: if `S² → ΩS³` were trivial on `η`, it would extend over `ℂP² = S² ∪_η D⁴`, where the generator `x` of
`H²( ; 𝔽₂)` has `x² ≠ 0`. But in `ΩS³` this square is zero, because the product map `S² × S² → ΩS³` is onto on `H₄` and pulls `x` back to `a + b`, with `(a + b)² = 2ab = 0`.

**T3 (ours; built over `ℤ`, where the square is twice a class that does not vanish on the generator).** The same square over `ℚ`, for `Sⁿ → ΩSⁿ⁺¹` with `n` even, is `2ab ≠ 0`, hence generates `H²ⁿ(ΩSⁿ⁺¹; ℚ)`. A map `S²ⁿ → ΩSⁿ⁺¹` pulls it back to a square of
a class in `Hⁿ(S²ⁿ) = 0`. So the Hurewicz map of `ΩSⁿ⁺¹` vanishes in degree `2n`, and by the relative Hurewicz theorem every class of `π₂ₙ(ΩSⁿ⁺¹)` comes from `Sⁿ`.

**T4 (ours).** For odd `n` by induction: if `Sⁿ → K(ℤ, n)` is an isomorphism on rational homology, then the fibration `K(ℤ, n) → * → K(ℤ, n+1)` gives `K(ℤ, n+1)` the Betti
numbers of `ΩSⁿ⁺²`; the map `ΩSⁿ⁺² → K(ℤ, n+1)` is not zero in the degrees `j(n+1)`, because `(Sⁿ⁺¹)^j → K(ℤ, n+1)` pulls the `j`-th power of the generator back to `j!` times the
top class; so it is an isomorphism, its fibre is rationally acyclic (`isZero_fibre` over `ℚ`), and the rational Hurewicz theorem gives `π_i(Sⁿ⁺²) ⊗ ℚ = 0`. For even `n` the
unit tangent bundle `Sⁿ⁻¹ → V → Sⁿ` has the rational homology of `S²ⁿ⁻¹`.

**T4 waits for a Gysin sequence (2026-12-18).** The route above needs the rational homology of `K(ℤ, 2m)`, and that needs the fibration
`K(ℤ, 2m−1) → * → K(ℤ, 2m)`, whose base is not a sphere. What the pinned TauCeti has: the Wang sequence of a Serre fibration over a sphere
(`Singular/Fibration/Sphere/`), the Gysin sequence of the sphere bundle of a vector bundle (`Topology/VectorBundle/Thom/Gysin.lean`), the comparison
theorem "fibre and base give the total space", also modulo a Serre class (`Singular/Fibration/Comparison.lean`), and of the Serre spectral sequence
over a CW complex the convergence and the row `q = 0` of the second page only (`Singular/Fibration/BaseRow.lean`). None of them gives the homology of the
base of a fibration whose fibre is a rational homology sphere and whose total space is contractible. Every route I tried comes back to this: the
Wang sequence of `K(ℤ, n−1) → Sⁿ⟨n⟩ → Sⁿ` compared with the path fibration of `Sⁿ` shows only that `H_*(ΩSⁿ; ℚ) → H_*(K(ℤ, n−1); ℚ)` is injective as far as the cup
powers of the generator reach; that it is onto is the same question again. Only `n = 3` is within reach without it, with `K(ℤ, 2) = ℂP^∞` and
the powers `x^k = k!·γ_k` in `H^*(ΩS³)`, the square of T3 for every `k`. What would unblock T4: the row `q = d` of the second page of the Serre
spectral sequence for a fibre with the rational homology of `S^d` over a simply connected base, or a Thom isomorphism for such a fibration
(either is a TauCeti-sized project, L). The three statements of T4 and the `p`-local vanishing of T7 wait for it; `serre_stem_2` needs in addition
`H₅(K(ℤ/2, 3); ℤ)`.

**T10, M4 (built 2026-12-18).** `LocalizedSheaves.lean`: `AbSheaf.tensor F A`, the sheaf associated to `U ↦ F(U) ⊗ A`, and `AbSheaf.torsion F n`. The generator
tensors the cell and the value of a motivic item with the characteristic inverted (`ℤ[1/e]`, `e` the exponential characteristic) or rationalized (`ℚ`): groups
on the level of sections, sheaves on the level of sheaves (SPEC §5.7). 22 statements for 16 items and six cells of a table; what stays without one and why is in
`lean-next-steps.md` §3.

**T5.** `lean-next-steps.md` §4, E5: the five lemma along the sequences that remove one free cell, from the underlying spheres and the fixed points.

**T5, as built (2026-12-18).** The plan below (exact sequences and the five lemma) was not followed; the proof compresses cubes instead, which treats `π₀`, the
base points and the group structures uniformly.

1. `CubeCompression n φ` (`CubeCompression.lean`): every `n`-cube in the target of `φ` whose boundary is lifted is homotopic, relative to the boundary, to the image
   of a cube with that boundary. An `m`-connected map compresses `n`-cubes for `n ≤ m` (TauCeti's disk compression in the mapping cylinder); a map that compresses
   `n`- and `(n+1)`-cubes is bijective on `π_n` at every base point.
2. One free cell (`EquivariantCompression.lean`): for a based map `e : X → Y` of `C₂`-spaces, if `e` compresses `(n + b + 1)`-cubes and the induced map on
   `Map_*(S^{bσ}, −)^{C₂}` compresses `n`-cubes, the induced map on `Map_*(S^{(b+1)σ}, −)^{C₂}` compresses `n`-cubes: compress on the equator, lift the homotopy
   along the restriction (a fibration, `EquivariantFibration.lean`), compress the remaining cube on the upper hemisphere, double it equivariantly.
3. The suspensions as such maps (`EquivariantLoops.lean`, `EquivariantConjMaps.lean`, `EquivariantFreudenthal.lean`): the trivial one is induced by
   `S^{p,q} → ΩS^{p+1,q}` (loops with the action on the values; maps into loops are loops of maps), the sign one by `S^{p,q} → Ω^σ S^{p+1,q+1}` (based maps out of
   `S^σ` with the conjugation action; maps into them are maps out of the smash product).
4. Connectivity: on the underlying spheres both are the map of Freudenthal's theorem, `(2p − 1)`-connected (`SphereLoopMap.lean`, from
   `underlying_suspension_core`); on the fixed points the case `b = 0` of the theorem itself is used, which was known: the trivial suspension is the suspension of
   `S^{p−q}` there, and the sign suspension does not change the fixed points while the fixed-point map of `S^{p+1,q+1}` is bijective below `p`.

TauCeti's boundary map of a fibration is natural (`fibrationBoundary_map`), contrary to what the note below says; it was not needed.

**The cells of weight 3, as built (2026-12-18).** For a target with trivial action, `π^{C₂}_{a,b}(S^{p,0})` is the cohomotopy of `S^{a-b} ∧ S^{bσ}/C₂`, a
suspension of `RP^{b-1}`. The formalization does not form the quotient. It uses three facts:

1. `Map_*(S^σ, Y)^{C₂}` is the homotopy fibre of `Y^{C₂} → Y` for any `C₂`-space `Y`: a based `C₂`-map on `S^σ` is a path from the base point to a fixed
   point. The fibration of `EquivariantFibration.lean` for `b = 0` is this path fibration, and its boundary map is the inclusion of the fixed points,
   read as a cube of loops with one coordinate reversed (`signBoundary_zero_mk`, by an explicit boundary lift `(s, t, u) ↦ α(s·u, t)`).
2. `Map_*(S^{3σ}, X)^{C₂} = Map_*(S^σ, Ω^σ Ω^σ X)^{C₂}` (the adjunction of `EquivariantConjMaps.lean`, twice), and the fixed points of `Ω^σ W` are
   `Map_*(S^σ, W)^{C₂}`, whose inclusion into `Ω^σ W` is the underlying map.
3. For `W = Ω^σ X` with trivial action on `X`: the fixed points of `W` are contractible, so `π_*(Map_*(S^σ, W)^{C₂}) = π_*(Ω W)`; the underlying map
   composed with this is `x ↦ x·(τx)⁻¹` (proved before, `underlying_signFiberMap`), and `τ` reverses the loops of `Ω^σ X`, so it is `x ↦ x²`.

So the boundary map is the doubling on `π_*(X)`, and the exact sequence reads
`π_{n+3}(X) →2→ π_{n+3}(X) → π_n(Map_*(S^{3σ}, X)^{C₂}) → π_{n+2}(X) →2→ π_{n+2}(X)`. The two cases without an extension problem are formalized
(`EquivariantLoopFixed.lean`). The same three facts give the row `b` once the action of `τ` on `π_*(Ω^{(b-1)σ} X)` is known (the degree `(-1)^{b-1}` of
`-1` on `S^{(b-1)σ}`, not formalized for `b ≥ 3`), with fixed points that are no longer contractible.

**T6, as built (2026-12-18): `π₄(SU(3)) = 0`.** For a unit vector `v` of `ℂⁿ` let `R_v(θ) = 1 + (e^{iθ} − 1) v v*`. The map
`β(v, t) = R_v(2πt) R_b(2πt)⁻¹` from `S^{2n−1} × I` to `SU(n)` is `1` on `S^{2n−1} × ∂I ∪ {b} × I`, so it is a map `ΣS^{2n−1} → SU(n)`, and it depends
only on the line of `v`. (1) For `n = 2`, written on the lines (`x ∈ S²`, the projector `P_x = (1 + x·σ)/2`), it is a bijection `ΣS² → SU(2)`: the second
column of `β(x, t)` is `((u−1)(x₁ + i x₀)/2, 1 + (u−1)(1−x₂)/2)` with `u = e^{2πit}`, its lower entry `d` gives `u(1 − d̄) = d − 1`, hence `u` and then `x`;
conversely a matrix of `SU(2)` is determined by its second column `(c, d)`, and for `d ≠ 1` the numbers `u = (d−1)/(1−d̄)`, `x₂ = 1 − |1−d|²/(1−Re d)`,
`x₁ + i x₀ = −c(1−d̄)/(1−Re d)` solve the equations. A continuous bijection from a compact space to a Hausdorff space is a homeomorphism; no degree is
computed. (2) `diag(1, β₂(w, t)) = β₃((0, w), t)`, by `diag(1, R_w) = R_{(0,w)}`. (3) Every element of `π₄(SU(2))` is `β₂ ∘ Σ(h) ∘ Σ(a)` with `h` the
Hopf map and `a ∈ π₃(S³)`: `β₂` is a homeomorphism, the suspension `π₃(S²) → π₄(ΣS²)` is onto (Freudenthal at the edge) and `h` is bijective on `π₃`. Its
image in `SU(3)` is `β₃ ∘ Σ(incl) ∘ Σ(a)`, and `incl ∘ a ∈ π₃(S⁵) = 0`; the suspension homomorphism is natural (TauCeti). (4) `π₄(SU(2)) → π₄(SU(3))` is
onto (the block embedding is 4-connected). The exact sequence of `SU(2) → SU(3) → S⁵` is not used; in its terms, `∂ : π₅(S⁵) → π₄(S³)` hits `η`.

**`π₅(SU(3)) ≅ ℤ` (2026-12-18).** Step (3) holds one degree up: `π₄(S²) → π₅(ΣS²)` is onto because `S²` is an even sphere (T3), `h` is bijective on `π₄`,
and `π₄(S⁵) = 0`; so `π₅(SU(2)) → π₅(SU(3))` is zero, without knowing `π₅(S³)`. The exact sequence of the fibration (TauCeti, read in `SU(2)` through the
homeomorphism of the fibre) then gives `π₅(SU(3)) ≅ ker(∂ : π₅(S⁵) → π₄(SU(2)))`. Every element of `π₄(SU(2))` has order two (`2 E(a) = 0`, proved for
T2), so the kernel contains the squares, and a subgroup of `ℤ` that contains `2ℤ` is `ℤ`. Which of `ℤ` and `2ℤ` it is, is not needed (it is `2ℤ`, by
`π₄(SU(3)) = 0`). The argument stops at degree 5: `π₅(S⁵) ≠ 0`.

**T5, the plan before (2026-12-18, read; superseded by the above).** `c2Stab` suspends `k` times trivially and `l` times by the sign and maps to the colimit
over the `ρ`-suspensions. So the statement needs both suspensions bijective in the range, and the range closed under them.

- *The part `a ≤ p − 1` is proved* (`c2Stab_bijective_of_lt`, `EquivariantStableRange.lean`): for `a < p` and `a − b ≤ 2(p − q) − 2` the fixed-point map is bijective
  (`c2FixedPoints_bijective`), the fixed points of a trivial suspension are the suspension of the fixed points and those of a sign suspension are the fixed points, and the
  classical Freudenthal theorem does the rest; so both suspensions are bijective there, and with step 4 the stabilization. It is a lemma, not a statement of the atlas: the
  statement asks for `a ≤ 2p − 2`.
- *The part `p ≤ a ≤ 2p − 2`* needs the cells of `S^{bσ}`, by induction on `b` along the fibration `M_{b+1}(X) → M_b(X)` with fibre `Ω^{b+1}X` (`EquivariantFibration.lean`):
  1. both suspensions as maps of these fibrations (they commute with the restriction to the equator; on the fibres they are the classical suspension up to the
     coordinate permutations of `EquivariantUnderlying.lean`), and with that the commuting ladder of the two exact sequences, boundary maps included (M to L:
     TauCeti's sequence is not stated as natural);
  2. the start `b = 0` of the sign suspension: `X^{C₂} → M_1(Σ^σ X)` is a section of the restriction `M_1(Σ^σ X) → (Σ^σ X)^{C₂} = X^{C₂}`, whose fibre is `ΩS^{p+1}`; so it is
     bijective on `π_n` for `n ≤ p − 1`, which is where the third condition `a − b ≤ p − 2` comes from (M);
  3. the five lemma on the ladder for `n ≥ 1` (`SerreFiveLemma.lean` has it for groups), and by hand at `n = 0`, where `[S^{bσ}, X]^{C₂}` is a pointed set and exactness at the
     fibre is an orbit statement (M);
  4. from the two suspensions to `c2Stab` and the colimit: **built** (`EquivariantStableRange.lean`). The range is closed under both suspensions, and one `ρ`-suspension
     leads from the edge into it; so `c2_freudenthal_iso` and `c2_freudenthal_edge` follow from "both suspensions are bijective in the range, and onto up to its edge"
     (`c2_freudenthal_iso_of_suspensions`, `c2_freudenthal_edge_of_suspensions`, with these as hypotheses).

  Steps 1 to 3 together are L, more than a thousand lines; not started.

## Not reachable, and why

- `j_stable_injective`, `j_stable_surjective` are Adams' theorem on the image of `J` (degrees 0 and 1 mod 8, and the stems 3, 7, 11 of order 24, 240, 504). No choice of sign
  makes them small; without the `e`-invariant only `i = 1` is within reach (after T2). The compatibility of `jHom` with the block embeddings is a separate
  comparison and needs the orientation of `lean-refactoring.md` §7.2.
- Bott periodicity (`su_stable_z`, `so_stable_*`, `sp_stable_*`): not in mathlib or TauCeti.
- The values with `K^MW`: Morel's connectivity and Hurewicz theorems.

## Decisions for Konrad

- **Raise the pin of TauCeti from `main-2026-12-06` to `main-2026-12-17`?** What it brings and what it costs is under "Phase 0" above. Recommended: yes, in a
  commit of its own, before any other work starts on the next plan, so that every work package builds on the same versions.

None is needed for T1–T8. From T10 (M4), each with what I did meanwhile:

- **Which cohomological dimension is `cd k ≤ 2`?** Seven items over "low-dimensional fields" (Ormsby–Østvær) require `cd_le_2`, which has no Lean rendering; they
  stay without a statement. Options: `TauCeti.cohomologicalDimension (Field.absoluteGaloisGroup k) ≤ 2` (the supremum over all primes, as in `FiniteCdLevelFour`), or
  the 2-cohomological dimension only. Read on 2026-12-18 in the cached text of arXiv:1310.2970v2, Definition 1.1: "A field `k` is called
  `ℓ`-low-dimensional if `cd_ℓ k ≤ 2` and `ℓ ≠ p`. A field `k` is low-dimensional if `cd k ≤ 2`", with Serre's *Galois cohomology* (I §3, II §2) as the
  reference for `cd`, and the remark that `cd_p k ≤ 1` in characteristic `p`, so that low-dimensional means `ℓ`-low-dimensional for all `ℓ ≠ p`.
  TauCeti's `cohomologicalDimension G` is the supremum over the primes `p` of `cd_p G`, defined by the vanishing of `Hⁱ(G, M)` for `i > n` and
  `p`-primary torsion `M`: Serre's definition. Recommended: the first option.
  Blocked: `oo_low_dim_first_stem_vanishing`, `oo_low_dim_second_stem_vanishing`, five entries `motivic_stable_pi_*_low_dim*`, and the two completed
  entries `motivic_stable_pi_1_0_low_dim_2_complete` and `_3_complete`.
- **A section-level item with the characteristic inverted is stated on the groups**, `π(k) ⊗ ℤ[1/e] ≅ V ⊗ ℤ[1/e]`, not on the sections of the localized sheaf
  `(π ⊗ ℤ[1/e])(k)`. Over a field the two agree (a Nisnevich covering of the spectrum of a field splits), which is not proved in Lean. I took the groups, as the
  sources state them and as M1 did for the classical atlases. The other option changes one function of the generator (`tensored`).
- **Two data edits of notation**, no change of content: the bounds of `aww_rational_hopf` and `aww_rational_hopf_real` are written `\KMW_{@{2*q-j}}\otimes\mathbb{Q}`
  (they were `\KMW_{2q-j}…`, which the reader of bounds cannot parse), and the symbols `W_half_pi_s` and `W_tors` got a `lean:` rendering. Say if either should be undone.
- **The base `F_q` now carries `ringChar k ≠ 2` in Lean** (its label says `q` odd; no statement over it existed before M4).

- **The completed motivic sphere is stated by its universal property, without a construction** (`MotivicCompletion.lean`, my choice; the older plan wanted
  `holim 𝟙/ℓⁿ`, which needs cofibres and homotopy limits of our spectra). `E` is `ℓ`-complete if every object `Z` of `SH(k)` with `ℓ` invertible on all
  `π_{s,w}(Z)` has at most one map to `E`; `c : 𝟙 → E` is a completion if `E` is complete and `c` is initial among the maps to complete objects. Two
  completions are isomorphic (proved), so `π_{s,w}(𝟙^∧_ℓ)` is well defined. A statement reads "for every completion `S_k` of the sphere,
  `π_{s,w}(S_k)(k) ≅ V`". What you should know: (1) **existence is not proved**; if no completion existed in our `SH(k)`, the 65 statements would be empty.
  In the literature it exists (Bousfield localization at `𝟙/ℓ`). (2) That this is the completion of the literature rests on two arguments of mine, not in
  Lean: `ℓ` invertible on the homotopy sheaves means `Z/ℓ = 0`, and the class of such `Z` is closed under all suspensions, so "at most one map" is
  `[Z, E]_{*,*} = 0`. (3) A value `ℤ` of a completed item is read as `ℤ_ℓ` (as the data write it, `Z_2`), and `ℤ/n` only for `n` a power of `ℓ`.
  Options: keep; keep and add existence as a hypothesis-free theorem later (L: cofibres, a homotopy limit, the Milnor sequence); or remove the 65
  statements until the sphere is constructed. Recommended: keep.
- **`G₂` and `F₄` are defined as groups of automorphisms** (`ExceptionalGroups.lean`): of the real octonions (as `TODO.md` asked), and of the compact Albert algebra
  `H₃(𝕆)`, the usual definition of `F₄` (my choice). That these are the compact, simply connected groups of that type is classical and not in Lean; no statement
  is proved from the definitions. 116 statements stand on them. Options: keep; or take another model of `F₄` (the isometries of the octonionic projective plane);
  or remove the commit. Recommended: keep.
- **`E₆` is defined in Yokota's form** (`ExceptionalGroups.lean`, my choice; nobody asked for it): the `ℂ`-linear automorphisms of the complex Albert algebra
  `H₃(𝕆) ⊗ ℂ` (`TauCeti.CompactAlbertAlgebra ℂ`) that preserve the determinant and the Hermitian form `⟨X, Y⟩ = T(τX ∘ Y)`. Read in Yokota, *Exceptional Lie
  groups* (arXiv:0902.0431v1, text layer of the PDF): §3.1, Definition, is this definition word for word; §2.13 has `⟨X, Y⟩ = (τX, Y)`, §2.1 the determinant and
  `(X, Y) = tr(X ∘ Y)`; Theorem 3.1.1 says compact, Theorem 3.9.2 simply connected of type `E₆`. None of that is in Lean. Checked in Lean: the Hermitian form is a
  sum of squares of absolute values; the cube roots of unity are in the group and `−1` is not (so it is not the adjoint form). 63 statements stand on it.
  Options: keep, or remove the commit. Recommended: keep.
- **`E₇` is defined in Yokota's form too** (same file, my choice): the `ℂ`-linear automorphisms `α` of Freudenthal's space `𝔓 = 𝔍 ⊕ 𝔍 ⊕ ℂ ⊕ ℂ` with
  `α (P × Q) α⁻¹ = αP × αQ` that preserve the Hermitian form (§4.2, Definition; Theorem 4.9.2: simply connected of type `E₇`). Here the definition contains
  formulas I transcribed: `X × Y` (§2.1), `A ∨ B` (Lemma 3.4.1), `Φ(φ, A, B, ν)` and `P × Q` (§4.1), with `ᵗ(X ∨ W) = W ∨ X`. What checks the transcription: in Lean,
  `P × Q = Q × P`, `1 ∨ 1 = 0`, and his Lemma 4.1.1 (2) on the elements with scalar matrices; outside Lean, a numerical test of Lemma 4.1.1 (2) and (3) and of the
  transpose on random elements of the whole space (`lean/numerics/yokota_check.py`, complex octonions in numpy, relative errors of `1e-15`; numpy is no dependency
  of the project, the script is run with `uv run --with numpy`, and `check.sh` does not run it).
  A wrong coefficient that survives all of that is unlikely, but nothing proves the lemma in general. 65 statements stand on it. Options: keep; keep and let
  `check.sh` run the numerical test (numpy as a development dependency); or remove the commit. Recommended: keep.
- **`E₈` is defined in Yokota's form** (same file, my choice): the `ℂ`-linear automorphisms of the Lie algebra `𝔢₈^ℂ = 𝔢₇^ℂ ⊕ 𝔓 ⊕ 𝔓 ⊕ ℂ³` (bracket of his
  Theorem 5.1.1) that preserve the Hermitian form of §5.5 (Theorem 5.5.5: simply connected). 77 statements stand on it. Three things to know:
  1. `𝔢₇^ℂ` is the smallest space of endomorphisms of `𝔓` that contains the `P × Q` and is closed under the commutator. Classically that is `𝔢₇^ℂ`
     (his Lemma 4.4.3 and Proposition 4.3.2); in Lean the closure is part of the definition, so that the bracket needs no proof.
  2. The Hermitian form on `𝔢₇^ℂ` is `⅓ tr(τλ Φ₁ τλ Φ₂)`; this uses his Theorem 4.5.2 (`(Φ₁, Φ₂)₇ = −⅓ tr(Φ₁Φ₂)`) and `(τλ)⁻¹ = −τλ`. A wrong constant
     here would give a smaller group. The numerical test pins it: `(·, ·)₈` with this constant is invariant under the bracket.
  3. Lean proves only that the bracket is alternating, `(τλ)² = −1`, and that no scalar but `1` is in the group. The Jacobi identity, the dimension 133,
     that `τλ̃` is an automorphism and that the form is positive and invariant under the compact real form are checked numerically only (same script).
  The other route, a compact real form of mathlib's Serre construction `LieAlgebra.e₈`, hides Serre's theorem (finite dimension is not known in Lean).
  Options: keep; or remove the commit until the Jacobi identity is proved in Lean. Recommended: keep, the statements are marked unproved anyway.
- **A misprint in Yokota** (for the errata, if you want it there): the Definition of `(R₁, R₂)₈` in §5.3 (p. 159 of arXiv v1) ends with `− 4t₁s₂ − s₁t₂`;
  it must be `− 4t₁s₂ − 4s₁t₂`, as his Theorem 5.3.2 (`60 t₁s₂ + 60 s₁t₂`) and the proof of Proposition 5.5.1 (`4 (τs₁)s₂ + 4 (τt₁)t₂`) have it; only then is the
  form invariant (numerical test). The Lean definition uses the corrected form. Yokota is not a reference of the atlas data, so nothing is entered.

Open from before:

1. **One orientation of the realization maps** (`lean-refactoring.md` §7.2). Options: leave the two orientations, or take the stable one everywhere. Recommended: the stable one,
   in a commit of its own. Blocked by it: only the comparison of `jHom` with the block embeddings and a sign-free comparison of the stable with the unstable realization.
