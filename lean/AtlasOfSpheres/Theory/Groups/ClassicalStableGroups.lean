import AtlasOfSpheres.Theory.Groups.ClassicalGroupsValues
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.Algebra.Category.Grp.Colimits

/-!
# The stable classical groups `SU`, `SO`, `Sp`: the row `n = ∞`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

`πᵢ(SU) = colim_n πᵢ(SU(n))`, and likewise for `SO` and `Sp`: the colimit, in the category of
groups, along the maps induced by the block embeddings `A ↦ diag(1, A)`. As for `StableStem`, that
this colimit is the homotopy group of the union `⋃ₙ G(n)` (compactness of the spheres mapped in) is
not proved, it is the definition. The groups are taken in `GrpCat`, not `AddCommGrpCat`: `π₁` of a
topological group is abelian, but not as an instance.

## Main definitions

* `stablePi G B hB i`: the colimit for a sequence of pointed spaces `G n` and maps
  `B n : G n → G (n+1)`, with the inclusions `stablePi.ι G B hB i n`.
* `unitaryStablePi K i`, `specialUnitaryStablePi K i`: the stable homotopy groups of the unitary
  and of the special unitary groups over `K`, with the inclusions `unitaryStab K n i`,
  `specialUnitaryStab K n i`, homomorphisms of the additive groups.
* `SpStablePi i`, `SUStablePi i`, `SOStablePi i` and `stabSp n i`, `stabSU n i`, `stabSO n i`: these
  for `K = ℍ`, `ℂ`, `ℝ`.

## Main results

* `stablePi_ι_bijective_of_isNConnected`, `stablePi_ι_surjective_of_isNConnected`:
  **stabilization**. If `B j` is `m`-connected whenever `m + 2 ≤ d (j + 1)`, then
  `πᵢ(G n) → πᵢ(G ∞)` is bijective for `i + 3 ≤ d (n + 1)` and onto for `i + 2 ≤ d (n + 1)`.
* `unitaryStab_bijective`, `unitaryStab_surjective`, `specialUnitaryStab_bijective`,
  `specialUnitaryStab_surjective`: this for the classical groups over `K`, with `d` the real
  dimension of `K`.
* `stabSU_bijective`, `stabSU_surjective` and the same for `SO` and `Sp`: the stable range of
  Mimura–Toda, Ch. IV (6.11), (6.12).

## Generality

The colimit and the stabilization theorem are stated for any sequence of pointed spaces; the
stabilization theorem takes the connectivity of the maps as a hypothesis, in the form in which a
tower of sphere bundles gives it, so that the arithmetic of the range is done once for the unitary
and the special unitary towers; without that form the statement is `stablePi_ι_bijective` with
`stepPi_bijective`. The classical groups enter through
`isNConnected_unitaryBlock` and `isNConnected_specialUnitaryBlock` (`ClassicalGroups.lean`), over a
real normed division algebra `K` with `StarNormSqClass K`, of finite dimension; `K : Type`
because the colimit is taken in `GrpCat.{0}`.

## References

* M. Mimura, H. Toda, *Topology of Lie groups, I and II*, AMS 1991, Ch. IV, (6.11) and (6.12)
  (p. 216): `πₖ(G(n)) → πₖ(G)` is bijective for `k < d(n + 1) - 2`, `d = 1, 2, 4`.
  Read for the atlas (`docs/VERIFICATION.md`), not again for this file.
-/

namespace AtlasOfSpheres

open CategoryTheory Limits

noncomputable section

/-! ## The colimit along a sequence of maps -/

section Generic

variable (G : ℕ → Type) [∀ n, TopologicalSpace (G n)] [∀ n, One (G n)]
  (B : ∀ n, C(G n, G (n + 1))) (hB : ∀ n, B n 1 = 1)

/-- `πᵢ(G n)` as an object of `GrpCat`. -/
def stagePi (i : ℕ) [NeZero i] (n : ℕ) : GrpCat.{0} := GrpCat.of (HomotopyGroup.Pi i (G n) 1)

/-- The map `πᵢ(G n) → πᵢ(G (n+1))` induced by `B n`. -/
def stepPi (i : ℕ) [NeZero i] (n : ℕ) : stagePi G i n ⟶ stagePi G i (n + 1) :=
  GrpCat.ofHom (HomotopyGroup.mapHom (N := Fin i) (B n) (hB n))

/-- The sequence `π_i(G 0) → π_i(G 1) → ⋯`. -/
def stagePiSequence (i : ℕ) [NeZero i] : ℕ ⥤ GrpCat.{0} :=
  Functor.ofSequence (stepPi G B hB i)

/-- The stable group `πᵢ(G ∞) = colim_n πᵢ(G n)`. -/
def stablePi (i : ℕ) [NeZero i] : GrpCat.{0} :=
  GrpCat.FilteredColimits.colimit.{0, 0} (stagePiSequence G B hB i)

/-- The colimit inclusion `πᵢ(G n) → πᵢ(G ∞)`. -/
def stablePi.ι (i : ℕ) [NeZero i] (n : ℕ) : stagePi G i n ⟶ stablePi G B hB i :=
  (GrpCat.FilteredColimits.colimitCocone.{0, 0} (stagePiSequence G B hB i)).ι.app n

variable {G B hB}

/-- If the maps `πᵢ(G j) → πᵢ(G (j+1))` are bijective for `j ≥ n`, so is `πᵢ(G n) → πᵢ(G ∞)`.

Proof: by induction on `j` the sequence of groups is eventually constant from `n`, every map
`πᵢ(G n) → πᵢ(G j)` being a composite of bijections. The inclusion of the term `n` in the colimit of
such a sequence is an isomorphism (mathlib's
`CategoryTheory.Functor.IsEventuallyConstantFrom.isIso_ι_of_isColimit`). -/
theorem stablePi_ι_bijective {i : ℕ} [NeZero i] {n : ℕ}
    (h : ∀ j, n ≤ j → Function.Bijective (stepPi G B hB i j)) :
    Function.Bijective (stablePi.ι G B hB i n) := by
  have key : (stagePiSequence G B hB i).IsEventuallyConstantFrom n := by
    intro j φ
    have hle : n ≤ j := leOfHom φ
    induction j, hle using Nat.le_induction with
    | base =>
      have : φ = 𝟙 _ := Subsingleton.elim _ _
      rw [this, CategoryTheory.Functor.map_id]
      infer_instance
    | succ j hj ih =>
      have e : φ = homOfLE hj ≫ homOfLE (Nat.le_add_right j 1) := Subsingleton.elim _ _
      rw [e, CategoryTheory.Functor.map_comp]
      have h1 := ih (homOfLE hj)
      have h2 : IsIso (stepPi G B hB i j) := by
        rw [ConcreteCategory.isIso_iff_bijective]; exact h j hj
      have h3 : (stagePiSequence G B hB i).map (homOfLE (Nat.le_add_right j 1)) =
          stepPi G B hB i j := Functor.ofSequence_map_homOfLE_succ _ j
      rw [h3]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
  have := key.isIso_ι_of_isColimit (GrpCat.FilteredColimits.colimitCoconeIsColimit.{0, 0} _)
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

/-- If the map `πᵢ(G n) → πᵢ(G (n+1))` is onto and the later ones are bijective, `πᵢ(G n) → πᵢ(G ∞)`
is onto.

Proof: the inclusion of the term `n` is the step `πᵢ(G n) → πᵢ(G (n+1))`, onto by hypothesis,
followed by the inclusion of the term `n + 1`, bijective by `stablePi_ι_bijective`. -/
theorem stablePi_ι_surjective {i : ℕ} [NeZero i] {n : ℕ}
    (h0 : Function.Surjective (stepPi G B hB i n))
    (h : ∀ j, n < j → Function.Bijective (stepPi G B hB i j)) :
    Function.Surjective (stablePi.ι G B hB i n) := by
  have h1 := (stablePi_ι_bijective (G := G) (B := B) (hB := hB) (i := i) (n := n + 1)
    fun j hj ↦ h j hj).2
  have e : stablePi.ι G B hB i n = stepPi G B hB i n ≫ stablePi.ι G B hB i (n + 1) := by
    have w := (GrpCat.FilteredColimits.colimitCocone.{0, 0} (stagePiSequence G B hB i)).w
      (homOfLE (Nat.le_add_right n 1))
    have h3 : (stagePiSequence G B hB i).map (homOfLE (Nat.le_add_right n 1)) =
        stepPi G B hB i n := Functor.ofSequence_map_homOfLE_succ _ n
    rw [h3] at w
    exact w.symm
  rw [e]
  exact h1.comp h0

/-- A map of spaces that is `m`-connected is bijective on `πᵢ` for `i < m`. -/
theorem stepPi_bijective {i : ℕ} [NeZero i] {j m : ℕ} (hf : (B j).IsNConnected m) (hi : i < m) :
    Function.Bijective (stepPi G B hB i j) := by
  have key : ∀ y (h : B j 1 = y),
      Function.Bijective (HomotopyGroup.mapHom (N := Fin i) (B j) h) := by
    intro y h; subst h; exact ⟨hf.injective i hi 1, hf.surjective i hi.le 1⟩
  exact key 1 (hB j)

/-- A map of spaces that is `m`-connected is onto on `πᵢ` for `i ≤ m`. -/
theorem stepPi_surjective {i : ℕ} [NeZero i] {j m : ℕ} (hf : (B j).IsNConnected m) (hi : i ≤ m) :
    Function.Surjective (stepPi G B hB i j) := by
  have key : ∀ y (h : B j 1 = y),
      Function.Surjective (HomotopyGroup.mapHom (N := Fin i) (B j) h) := by
    intro y h; subst h; exact hf.surjective i hi 1
  exact key 1 (hB j)

/-- **Stabilization, the isomorphism.** If `B j : G j → G (j + 1)` is `m`-connected whenever
`m + 2 ≤ d (j + 1)`, as the fibre inclusions of sphere bundles over `S^{d(j+1)-1}` are, then
`πᵢ(G n) → πᵢ(G ∞)` is bijective for `i + 3 ≤ d (n + 1)`.

Proof: for `j ≥ n` the map `B j` is `(i + 1)`-connected, since `d (j + 1) ≥ d (n + 1)`, so it is
bijective on `πᵢ` (`stepPi_bijective`); then `stablePi_ι_bijective`. Of the hypothesis only this is
used: the bound `d (j + 1)` grows with `j`. -/
theorem stablePi_ι_bijective_of_isNConnected {i n d : ℕ} [NeZero i]
    (hconn : ∀ j m, m + 2 ≤ (j + 1) * d → (B j).IsNConnected m) (h : i + 3 ≤ (n + 1) * d) :
    Function.Bijective (stablePi.ι G B hB i n) :=
  stablePi_ι_bijective fun j hj ↦ stepPi_bijective (hconn j (i + 1) (by
    have := Nat.mul_le_mul_right d (show n + 1 ≤ j + 1 by omega)
    omega)) (Nat.lt_succ_self i)

/-- **Stabilization, the epimorphism.** If `B j : G j → G (j + 1)` is `m`-connected whenever
`m + 2 ≤ d (j + 1)`, then `πᵢ(G n) → πᵢ(G ∞)` is onto for `i + 2 ≤ d (n + 1)`.

Proof: `B n` is `i`-connected, so onto on `πᵢ` (`stepPi_surjective`); for `j > n` the map `B j` is
`(i + 1)`-connected, since `d (j + 1) ≥ d (n + 1) + d` and `d ≥ 1`, so bijective on `πᵢ`
(`stepPi_bijective`); then `stablePi_ι_surjective`. -/
theorem stablePi_ι_surjective_of_isNConnected {i n d : ℕ} [NeZero i]
    (hconn : ∀ j m, m + 2 ≤ (j + 1) * d → (B j).IsNConnected m) (h : i + 2 ≤ (n + 1) * d) :
    Function.Surjective (stablePi.ι G B hB i n) :=
  stablePi_ι_surjective (stepPi_surjective (hconn n i h) le_rfl) fun j hj ↦
    stepPi_bijective (hconn j (i + 1) (by
      have h1 := Nat.mul_le_mul_right d (show n + 1 + 1 ≤ j + 1 by omega)
      have h2 : (n + 1 + 1) * d = (n + 1) * d + d := Nat.succ_mul _ _
      have h3 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
      omega)) (Nat.lt_succ_self i)

end Generic

/-! ## The classical groups over `K` -/

section Unitary

variable (K : Type) [NormedDivisionRing K] [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K]

/-- `πᵢ(U(∞))` over `K`: the colimit of `πᵢ(U(n))` along the block embeddings. For `K = ℍ` this is
`πᵢ(Sp)`. -/
abbrev unitaryStablePi (i : ℕ) [NeZero i] : Type :=
  ↑(stablePi (fun n ↦ unitary (Matrix (Fin n) (Fin n) K)) (unitaryBlock K) (unitaryBlock_one K) i)

/-- The inclusion `πᵢ(U(n)) → πᵢ(U(∞))` over `K`, a homomorphism of the additive groups. -/
def unitaryStab (n i : ℕ) [NeZero i] :
    Additive (HomotopyGroup.Pi i (unitary (Matrix (Fin n) (Fin n) K)) 1) →+
      Additive (unitaryStablePi K i) :=
  (stablePi.ι (fun n ↦ unitary (Matrix (Fin n) (Fin n) K)) (unitaryBlock K) (unitaryBlock_one K)
    i n).hom.toAdditive

variable [FiniteDimensional ℝ K]

/-- **`πᵢ(U(n)) → πᵢ(U(∞))` over `K` is bijective for `i + 3 ≤ d (n + 1)`**, `d` the real
dimension of `K`. -/
theorem unitaryStab_bijective (n i : ℕ) [NeZero i] (h : i + 3 ≤ (n + 1) * Module.finrank ℝ K) :
    Function.Bijective (unitaryStab K n i) :=
  stablePi_ι_bijective_of_isNConnected (hB := unitaryBlock_one K)
    (fun j _ hm ↦ isNConnected_unitaryBlock K j hm) h

/-- **`πᵢ(U(n)) → πᵢ(U(∞))` over `K` is onto for `i + 2 ≤ d (n + 1)`**, `d` the real dimension of
`K`. -/
theorem unitaryStab_surjective (n i : ℕ) [NeZero i] (h : i + 2 ≤ (n + 1) * Module.finrank ℝ K) :
    Function.Surjective (unitaryStab K n i) :=
  stablePi_ι_surjective_of_isNConnected (hB := unitaryBlock_one K)
    (fun j _ hm ↦ isNConnected_unitaryBlock K j hm) h

end Unitary

section SpecialUnitary

variable (K : Type) [NormedField K] [StarRing K] [NormedAlgebra ℝ K] [StarNormSqClass K]

/-- `πᵢ(SU(∞))` over a commutative `K`: the colimit of `πᵢ(SU(n))` along the block embeddings. For
`K = ℂ` this is `πᵢ(SU)`, for `K = ℝ` it is `πᵢ(SO)`. -/
abbrev specialUnitaryStablePi (i : ℕ) [NeZero i] : Type :=
  ↑(stablePi (fun n ↦ Matrix.specialUnitaryGroup (Fin n) K) (specialUnitaryBlock K)
    (specialUnitaryBlock_one K) i)

/-- The inclusion `πᵢ(SU(n)) → πᵢ(SU(∞))` over `K`, a homomorphism of the additive groups. -/
def specialUnitaryStab (n i : ℕ) [NeZero i] :
    Additive (HomotopyGroup.Pi i (Matrix.specialUnitaryGroup (Fin n) K) 1) →+
      Additive (specialUnitaryStablePi K i) :=
  (stablePi.ι (fun n ↦ Matrix.specialUnitaryGroup (Fin n) K) (specialUnitaryBlock K)
    (specialUnitaryBlock_one K) i n).hom.toAdditive

variable [FiniteDimensional ℝ K]

/-- **`πᵢ(SU(n)) → πᵢ(SU(∞))` over `K` is bijective for `i + 3 ≤ d (n + 1)`**, `d` the real
dimension of `K`. -/
theorem specialUnitaryStab_bijective (n i : ℕ) [NeZero i]
    (h : i + 3 ≤ (n + 1) * Module.finrank ℝ K) : Function.Bijective (specialUnitaryStab K n i) :=
  stablePi_ι_bijective_of_isNConnected (hB := specialUnitaryBlock_one K)
    (fun j _ hm ↦ isNConnected_specialUnitaryBlock K j hm) h

/-- **`πᵢ(SU(n)) → πᵢ(SU(∞))` over `K` is onto for `i + 2 ≤ d (n + 1)`**, `d` the real dimension
of `K`. -/
theorem specialUnitaryStab_surjective (n i : ℕ) [NeZero i]
    (h : i + 2 ≤ (n + 1) * Module.finrank ℝ K) : Function.Surjective (specialUnitaryStab K n i) :=
  stablePi_ι_surjective_of_isNConnected (hB := specialUnitaryBlock_one K)
    (fun j _ hm ↦ isNConnected_specialUnitaryBlock K j hm) h

end SpecialUnitary

/-! ## The three families -/

open scoped Quaternion

/-- `πᵢ(SU)`, the stable group: the colimit of `πᵢ(SU(n))` along the block embeddings (the row
`n = ∞`). -/
abbrev SUStablePi (i : ℕ) [NeZero i] : Type := specialUnitaryStablePi ℂ i

/-- The inclusion `πᵢ(SU(n)) → πᵢ(SU)`, a homomorphism of the additive groups. -/
def stabSU (n i : ℕ) [NeZero i] : Additive (SUPi n i) →+ Additive (SUStablePi i) :=
  specialUnitaryStab ℂ n i

/-- `πᵢ(SU(n)) → πᵢ(SU)` is bijective for `i < 2 * n` (Mimura–Toda, Ch. IV (6.11)). -/
theorem stabSU_bijective (n i : ℕ) [NeZero i] (h : i < 2 * n) :
    Function.Bijective (stabSU n i) :=
  specialUnitaryStab_bijective ℂ n i (by rw [Complex.finrank_real_complex]; omega)

/-- `πᵢ(SU(n)) → πᵢ(SU)` is onto for `i ≤ 2 * n` (Mimura–Toda, Ch. IV (6.12)). -/
theorem stabSU_surjective (n i : ℕ) [NeZero i] (h : i ≤ 2 * n) :
    Function.Surjective (stabSU n i) :=
  specialUnitaryStab_surjective ℂ n i (by rw [Complex.finrank_real_complex]; omega)

/-- `πᵢ(SO)`, the stable group: the colimit of `πᵢ(SO(n))` along the block embeddings (the row
`n = ∞`). -/
abbrev SOStablePi (i : ℕ) [NeZero i] : Type := specialUnitaryStablePi ℝ i

/-- The inclusion `πᵢ(SO(n)) → πᵢ(SO)`, a homomorphism of the additive groups. -/
def stabSO (n i : ℕ) [NeZero i] : Additive (SOPi n i) →+ Additive (SOStablePi i) :=
  specialUnitaryStab ℝ n i

/-- `πᵢ(SO(n)) → πᵢ(SO)` is bijective for `i + 1 < n` (Mimura–Toda, Ch. IV (6.11)). -/
theorem stabSO_bijective (n i : ℕ) [NeZero i] (h : i + 1 < n) :
    Function.Bijective (stabSO n i) :=
  specialUnitaryStab_bijective ℝ n i (by rw [Module.finrank_self]; omega)

/-- `πᵢ(SO(n)) → πᵢ(SO)` is onto for `i + 1 ≤ n` (Mimura–Toda, Ch. IV (6.12)). -/
theorem stabSO_surjective (n i : ℕ) [NeZero i] (h : i + 1 ≤ n) :
    Function.Surjective (stabSO n i) :=
  specialUnitaryStab_surjective ℝ n i (by rw [Module.finrank_self]; omega)

/-- `πᵢ(Sp)`, the stable group: the colimit of `πᵢ(Sp(n))` along the block embeddings (the row
`n = ∞`). -/
abbrev SpStablePi (i : ℕ) [NeZero i] : Type := unitaryStablePi ℍ[ℝ] i

/-- The inclusion `πᵢ(Sp(n)) → πᵢ(Sp)`, a homomorphism of the additive groups. -/
def stabSp (n i : ℕ) [NeZero i] : Additive (CompactSpPi n i) →+ Additive (SpStablePi i) :=
  unitaryStab ℍ[ℝ] n i

/-- `πᵢ(Sp(n)) → πᵢ(Sp)` is bijective for `i < 4 * n + 2` (Mimura–Toda, Ch. IV (6.11)). -/
theorem stabSp_bijective (n i : ℕ) [NeZero i] (h : i < 4 * n + 2) :
    Function.Bijective (stabSp n i) :=
  unitaryStab_bijective ℍ[ℝ] n i (by rw [Quaternion.finrank_eq_four]; omega)

/-- `πᵢ(Sp(n)) → πᵢ(Sp)` is onto for `i ≤ 4 * n + 2` (Mimura–Toda, Ch. IV (6.12)). -/
theorem stabSp_surjective (n i : ℕ) [NeZero i] (h : i ≤ 4 * n + 2) :
    Function.Surjective (stabSp n i) :=
  unitaryStab_surjective ℍ[ℝ] n i (by rw [Quaternion.finrank_eq_four]; omega)

end

end AtlasOfSpheres
