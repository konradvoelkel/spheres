import AtlasOfSpheres.Theory.Groups.ClassicalGroupsValues
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.Algebra.Category.Grp.Colimits
import TauCeti.Topology.Grassmannian.StiefelFibration.Stability

/-!
# The stable classical groups `SU`, `SO`, `Sp`: the row `n = ∞`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data.

`πᵢ(SU) = colim_n πᵢ(SU(n))`, and likewise for `SO` and `Sp`: the colimit, in the category of groups,
along the maps induced by the block embeddings `A ↦ diag(1, A)`. As for `StableStem`, that this
colimit is the homotopy group of the union `⋃ₙ G(n)` (compactness of the spheres mapped in) is not
proved, it is the definition. The groups are taken in `GrpCat`, not `AddCommGrpCat`: `π₁` of a
topological group is abelian, but not as an instance.

* `stablePi G B hB i`: the colimit for a sequence of pointed spaces `G n` and maps `B n : G n → G (n+1)`;
* `SUStablePi i`, `SOStablePi i`, `SpStablePi i` and the colimit inclusions `stabSU n i`, `stabSO n i`,
  `stabSp n i`, homomorphisms of the additive groups;
* `stabSU_bijective`, `stabSU_surjective` and the same for `SO` and `Sp`: the stable range of
  Mimura–Toda, Ch. IV (6.11), (6.12), from the connectivity of the block embeddings (TauCeti and
  `ClassicalGroupsValues.lean`).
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

/-- If the maps `πᵢ(G j) → πᵢ(G (j+1))` are bijective for `j ≥ n`, so is `πᵢ(G n) → πᵢ(G ∞)`. -/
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
is onto. -/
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
  have key : ∀ y (h : B j 1 = y), Function.Bijective (HomotopyGroup.mapHom (N := Fin i) (B j) h) := by
    intro y h; subst h; exact ⟨hf.injective i hi 1, hf.surjective i hi.le 1⟩
  exact key 1 (hB j)

theorem stepPi_surjective {i : ℕ} [NeZero i] {j m : ℕ} (hf : (B j).IsNConnected m) (hi : i ≤ m) :
    Function.Surjective (stepPi G B hB i j) := by
  have key : ∀ y (h : B j 1 = y), Function.Surjective (HomotopyGroup.mapHom (N := Fin i) (B j) h) := by
    intro y h; subst h; exact hf.surjective i hi 1
  exact key 1 (hB j)

end Generic

/-! ## The block embeddings -/

section Blocks

open Matrix TauCeti Metric
open scoped Quaternion

/-- `SU m` along `m = m'`. -/
def SU.castHomeo {m m' : ℕ} (h : m = m') : SU m ≃ₜ SU m' := by subst h; exact Homeomorph.refl _

@[simp] theorem SU.castHomeo_one {m m' : ℕ} (h : m = m') : SU.castHomeo h 1 = 1 := by
  subst h; rfl

/-- `SO m` along `m = m'`. -/
def SO.castHomeo {m m' : ℕ} (h : m = m') : SO m ≃ₜ SO m' := by subst h; exact Homeomorph.refl _

@[simp] theorem SO.castHomeo_one {m m' : ℕ} (h : m = m') : SO.castHomeo h 1 = 1 := by
  subst h; rfl

/-- The block embedding `SU(n) → SU(n + 1)`, `A ↦ diag(1, A)`. -/
def suBlock (n : ℕ) : C(SU n, SU (n + 1)) :=
  (SU.castHomeo (Nat.add_comm 1 n)).toContinuousMap.comp
    ⟨specialUnitaryGroup.fromBlocksOne ℂ 1 n, specialUnitaryGroup.continuous_fromBlocksOne n⟩

theorem suBlock_one (n : ℕ) : suBlock n 1 = 1 := by
  simp [suBlock]

/-- The block embedding `SO(n) → SO(n + 1)`, `A ↦ diag(1, A)`. -/
def soBlock (n : ℕ) : C(SO n, SO (n + 1)) :=
  (SO.castHomeo (Nat.add_comm 1 n)).toContinuousMap.comp
    ⟨SpecialOrthogonalGroup.fromBlocksOne ℝ 1 n, finiteOrthonormalFrame.continuous_fromBlocksOne n⟩

theorem soBlock_one (n : ℕ) : soBlock n 1 = 1 := by
  simp [soBlock]

/-- The block embedding `Sp(n) → Sp(n + 1)`, `A ↦ diag(1, A)`. -/
def spBlock (n : ℕ) : C(CompactSp n, CompactSp (n + 1)) :=
  ⟨unitaryOneBlockSucc ℍ[ℝ] n, continuous_unitaryOneBlockSucc⟩

theorem spBlock_one (n : ℕ) : spBlock n 1 = 1 := map_one (unitaryOneBlockSucc ℍ[ℝ] n)

end Blocks

/-! ## Connectivity of the block embeddings -/

section Connectivity

open Matrix TauCeti Metric
open scoped Quaternion

/-- `diag(1, ·) : SU(n) → SU(1 + n)` is `m`-connected if the sphere `SU(1 + n) / SU(n)` has
dimension at least `m + 1` (the proof of `isNConnected_fromBlocksOne`, keeping the map). -/
theorem isNConnected_suFromBlocksOne (n : ℕ) [NeZero n] {m : ℕ}
    (hm : m + 2 ≤ Module.finrank ℝ (EuclideanSpace ℂ (Fin (1 + n)))) :
    (⟨specialUnitaryGroup.fromBlocksOne ℂ 1 n, specialUnitaryGroup.continuous_fromBlocksOne n⟩ :
      C(specialUnitaryGroup (Fin n) ℂ, specialUnitaryGroup (Fin (1 + n)) ℂ)).IsNConnected m := by
  let p : _root_.TopCat.of (specialUnitaryGroup (Fin (1 + n)) ℂ) ⟶
      _root_.TopCat.of (sphere (0 : EuclideanSpace ℂ (Fin (1 + n))) 1) :=
    _root_.TopCat.ofHom ⟨specialUnitarySphereMap n, continuous_specialUnitarySphereMap ℂ n⟩
  have hfib : (p.fiberι (specialUnitarySphereMap n 1)).hom.IsNConnected m :=
    TopCat.isNConnected_fiberι_of_mem_serreFibrations
      specialUnitarySphereMap_mem_serreFibrations fun k hk ↦
        subsingleton_homotopyGroup_sphere_of_lt
          (n := Module.finrank ℝ (EuclideanSpace ℂ (Fin (1 + n))) - 1) (by omega)
          (by rw [Nat.card_fin]; omega) _
  let φ := specialUnitarySphereFiberHomeomorph ℂ n
  have := hfib.comp (φ.toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected m)
  convert this using 1
  refine ContinuousMap.ext fun B ↦ ?_
  exact (coe_specialUnitarySphereFiberHomeomorph_apply B).symm

theorem isNConnected_suBlock (n : ℕ) [NeZero n] (m : ℕ) (hm : m ≤ 2 * n) :
    (suBlock n).IsNConnected m := by
  refine ContinuousMap.IsNConnected.comp
    ((SU.castHomeo (Nat.add_comm 1 n)).toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected m)
    (isNConnected_suFromBlocksOne n (m := m) ?_)
  rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  omega

theorem isNConnected_soBlock (n : ℕ) (m : ℕ) (hm : m ≤ n - 1) :
    (soBlock n).IsNConnected m :=
  ContinuousMap.IsNConnected.comp
    ((SO.castHomeo (Nat.add_comm 1 n)).toHomotopyEquiv.isWeakHomotopyEquivalence.isNConnected m)
    ((Matrix.SpecialOrthogonalGroup.isNConnected_fromBlocksOne 1 n).mono hm)

theorem isNConnected_spBlock (n : ℕ) (m : ℕ) (hm : m ≤ 4 * n + 2) :
    (spBlock n).IsNConnected m :=
  (isNConnected_unitaryOneBlockSucc_quaternion n).mono hm

end Connectivity


/-- `πᵢ(SU)`, the stable group: the colimit of `πᵢ(SU(n))` along the block embeddings (the row `n = ∞`). -/
abbrev SUStablePi (i : ℕ) [NeZero i] : Type := ↑(stablePi (fun n ↦ SU n) suBlock suBlock_one i)

/-- The inclusion `πᵢ(SU(n)) → πᵢ(SU)`, a homomorphism of the additive groups. -/
def stabSU (n i : ℕ) [NeZero i] : Additive (SUPi n i) →+ Additive (SUStablePi i) :=
  (stablePi.ι (fun n ↦ SU n) suBlock suBlock_one i n).hom.toAdditive

/-- `πᵢ(SU(n)) → πᵢ(SU)` is bijective for `i < 2 * n` (Mimura–Toda, Ch. IV (6.11)). -/
theorem stabSU_bijective (n i : ℕ) [NeZero i] (h : i < 2 * n) :
    Function.Bijective (stabSU n i) := by
  have hi := NeZero.ne i
  have key : Function.Bijective (stablePi.ι (fun n ↦ SU n) suBlock suBlock_one i n) :=
    stablePi_ι_bijective fun j hj ↦ by
      have : NeZero j := ⟨by omega⟩
      exact stepPi_bijective (isNConnected_suBlock j (i + 1) (by omega)) (by omega)
  exact key

/-- `πᵢ(SU(n)) → πᵢ(SU)` is onto for `i ≤ 2 * n` (Mimura–Toda, Ch. IV (6.12)). -/
theorem stabSU_surjective (n i : ℕ) [NeZero i] (h : i ≤ 2 * n) :
    Function.Surjective (stabSU n i) := by
  have hi := NeZero.ne i
  have key : Function.Surjective (stablePi.ι (fun n ↦ SU n) suBlock suBlock_one i n) := by
    refine stablePi_ι_surjective ?_ fun j hj ↦ ?_
    · have : NeZero n := ⟨by omega⟩
      exact stepPi_surjective (isNConnected_suBlock n i (by omega)) le_rfl
    · have : NeZero j := ⟨by omega⟩
      exact stepPi_bijective (isNConnected_suBlock j (i + 1) (by omega)) (by omega)
  exact key


/-- `πᵢ(SO)`, the stable group: the colimit of `πᵢ(SO(n))` along the block embeddings (the row `n = ∞`). -/
abbrev SOStablePi (i : ℕ) [NeZero i] : Type := ↑(stablePi (fun n ↦ SO n) soBlock soBlock_one i)

/-- The inclusion `πᵢ(SO(n)) → πᵢ(SO)`, a homomorphism of the additive groups. -/
def stabSO (n i : ℕ) [NeZero i] : Additive (SOPi n i) →+ Additive (SOStablePi i) :=
  (stablePi.ι (fun n ↦ SO n) soBlock soBlock_one i n).hom.toAdditive

/-- `πᵢ(SO(n)) → πᵢ(SO)` is bijective for `i + 1 < n` (Mimura–Toda, Ch. IV (6.11)). -/
theorem stabSO_bijective (n i : ℕ) [NeZero i] (h : i + 1 < n) :
    Function.Bijective (stabSO n i) := by
  have hi := NeZero.ne i
  have key : Function.Bijective (stablePi.ι (fun n ↦ SO n) soBlock soBlock_one i n) :=
    stablePi_ι_bijective fun j hj ↦ by
      have : NeZero j := ⟨by omega⟩
      exact stepPi_bijective (isNConnected_soBlock j (i + 1) (by omega)) (by omega)
  exact key

/-- `πᵢ(SO(n)) → πᵢ(SO)` is onto for `i + 1 ≤ n` (Mimura–Toda, Ch. IV (6.12)). -/
theorem stabSO_surjective (n i : ℕ) [NeZero i] (h : i + 1 ≤ n) :
    Function.Surjective (stabSO n i) := by
  have hi := NeZero.ne i
  have key : Function.Surjective (stablePi.ι (fun n ↦ SO n) soBlock soBlock_one i n) := by
    refine stablePi_ι_surjective ?_ fun j hj ↦ ?_
    · have : NeZero n := ⟨by omega⟩
      exact stepPi_surjective (isNConnected_soBlock n i (by omega)) le_rfl
    · have : NeZero j := ⟨by omega⟩
      exact stepPi_bijective (isNConnected_soBlock j (i + 1) (by omega)) (by omega)
  exact key


/-- `πᵢ(CompactSp)`, the stable group: the colimit of `πᵢ(CompactSp(n))` along the block embeddings (the row `n = ∞`). -/
abbrev SpStablePi (i : ℕ) [NeZero i] : Type := ↑(stablePi (fun n ↦ CompactSp n) spBlock spBlock_one i)

/-- The inclusion `πᵢ(CompactSp(n)) → πᵢ(CompactSp)`, a homomorphism of the additive groups. -/
def stabSp (n i : ℕ) [NeZero i] : Additive (CompactSpPi n i) →+ Additive (SpStablePi i) :=
  (stablePi.ι (fun n ↦ CompactSp n) spBlock spBlock_one i n).hom.toAdditive

/-- `πᵢ(CompactSp(n)) → πᵢ(CompactSp)` is bijective for `i < 4 * n + 2` (Mimura–Toda, Ch. IV (6.11)). -/
theorem stabSp_bijective (n i : ℕ) [NeZero i] (h : i < 4 * n + 2) :
    Function.Bijective (stabSp n i) := by
  have hi := NeZero.ne i
  have key : Function.Bijective (stablePi.ι (fun n ↦ CompactSp n) spBlock spBlock_one i n) :=
    stablePi_ι_bijective fun j hj ↦ by
      exact stepPi_bijective (isNConnected_spBlock j (i + 1) (by omega)) (by omega)
  exact key

/-- `πᵢ(CompactSp(n)) → πᵢ(CompactSp)` is onto for `i ≤ 4 * n + 2` (Mimura–Toda, Ch. IV (6.12)). -/
theorem stabSp_surjective (n i : ℕ) [NeZero i] (h : i ≤ 4 * n + 2) :
    Function.Surjective (stabSp n i) := by
  have hi := NeZero.ne i
  have key : Function.Surjective (stablePi.ι (fun n ↦ CompactSp n) spBlock spBlock_one i n) := by
    refine stablePi_ι_surjective ?_ fun j hj ↦ ?_
    · exact stepPi_surjective (isNConnected_spBlock n i (by omega)) le_rfl
    · exact stepPi_bijective (isNConnected_spBlock j (i + 1) (by omega)) (by omega)
  exact key

end

end AtlasOfSpheres
