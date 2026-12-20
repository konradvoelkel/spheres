import AtlasOfSpheres.Theory.Steenrod.DualSteenrodGrading
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.RingTheory.Coalgebra.Convolution
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated

/-!
# The Steenrod algebra at the prime 2

`SteenrodAlgebra` is the graded dual of the dual Steenrod algebra: the functionals on `A_*` that
vanish in all large degrees, with the convolution product `(f g)(x) = ∑ f(x') g(x'')`. `deg n` is
its part of degree `n`, the functionals that live on the degree `n` of `A_*`; this makes it a
graded algebra (`SteenrodAlgebra.gradedAlgebra`), zero in negative degrees and `𝔽₂` in degree `0`.
`milnor r` is the Milnor basis element dual to the monomial `ξ^r`.

Its action on the cohomology of spaces is not part of this file.
-/

namespace AtlasOfSpheres

open scoped TensorProduct
open Finset DualSteenrod

/-- All functionals on `A_*`, with the convolution product. -/
abbrev DualSteenrodDual : Type := WithConv (DualSteenrod →ₗ[ZMod 2] ZMod 2)

namespace DualSteenrodDual

/-- A functional is known by its values on the monomials. -/
theorem ext_mono {f g : DualSteenrodDual} (h : ∀ m, f.ofConv (mono m) = g.ofConv (mono m)) :
    f = g :=
  WithConv.ext (monoBasis.ext fun m ↦ by rw [monoBasis_apply]; exact h m)

/-- The functionals that vanish on the degrees `≠ n`. -/
def supp (n : ℤ) : Submodule (ZMod 2) DualSteenrodDual where
  carrier := {f | ∀ m : ℕ, (m : ℤ) ≠ n → ∀ x ∈ gr m, f.ofConv x = 0}
  zero_mem' := fun _ _ _ _ ↦ rfl
  add_mem' hf hg m hm x hx := by
    rw [WithConv.ofConv_add, LinearMap.add_apply, hf m hm x hx, hg m hm x hx, add_zero]
  smul_mem' c f hf m hm x hx := by
    rw [WithConv.ofConv_smul, LinearMap.smul_apply, hf m hm x hx, smul_zero]

/-- The product of functionals, if one factor vanishes on every term of the coproduct. -/
theorem mul_eq_zero_of {f g : DualSteenrodDual} {d : ℕ} {x : DualSteenrod} (hx : x ∈ gr d)
    (h : ∀ a b, a + b = d → (∀ y ∈ gr a, f.ofConv y = 0) ∨ ∀ y ∈ gr b, g.ofConv y = 0) :
    (f * g).ofConv x = 0 := by
  have key : ∀ z ∈ grTensor d, LinearMap.mul' (ZMod 2) (ZMod 2)
      (TensorProduct.map f.ofConv g.ofConv z) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, map_smul, hx, smul_zero]
    | mem z hz =>
      obtain ⟨a, b, y, y', hab, hy, hy', rfl⟩ := hz
      rcases h a b hab with h | h
      · simp [h y hy]
      · simp [h y' hy']
  exact key _ (comulAlg_mem hx)

/-- The unit of the convolution algebra is the counit of `A_*`. -/
theorem one_apply (x : DualSteenrod) : (1 : DualSteenrodDual).ofConv x = counitAlg x := rfl

end DualSteenrodDual

open DualSteenrodDual

/-- The functionals that vanish in all large degrees, as a subalgebra. -/
def steenrodSubalgebra : Subalgebra (ZMod 2) DualSteenrodDual where
  carrier := {f | ∃ n : ℕ, ∀ m, n < m → ∀ x ∈ gr m, f.ofConv x = 0}
  mul_mem' := by
    rintro f g ⟨n, hn⟩ ⟨n', hn'⟩
    refine ⟨n + n', fun m hm x hx ↦ mul_eq_zero_of hx fun a b hab ↦ ?_⟩
    by_cases h : n < a
    · exact .inl (hn a h)
    · exact .inr (hn' b (by omega))
  add_mem' := by
    rintro f g ⟨n, hn⟩ ⟨n', hn'⟩
    refine ⟨max n n', fun m hm x hx ↦ ?_⟩
    rw [WithConv.ofConv_add, LinearMap.add_apply, hn m (by omega) x hx,
      hn' m (by omega) x hx, add_zero]
  algebraMap_mem' c := ⟨0, fun m hm x hx ↦ by
    rw [Algebra.algebraMap_eq_smul_one, WithConv.ofConv_smul, LinearMap.smul_apply, one_apply,
      counitAlg_eq_zero hm.ne' hx, smul_zero]⟩

/-- **The Steenrod algebra at `2`.** -/
def SteenrodAlgebra : Type := steenrodSubalgebra

namespace SteenrodAlgebra

/-- The Steenrod algebra is a ring, as a subalgebra of the convolution algebra. -/
noncomputable instance : Ring SteenrodAlgebra := inferInstanceAs (Ring steenrodSubalgebra)

/-- The Steenrod algebra is an algebra over `𝔽₂`. -/
noncomputable instance : Algebra (ZMod 2) SteenrodAlgebra :=
  inferInstanceAs (Algebra (ZMod 2) steenrodSubalgebra)

/-- The functional of an element. -/
noncomputable def val : SteenrodAlgebra →ₐ[ZMod 2] DualSteenrodDual := steenrodSubalgebra.val

/-- An element of the Steenrod algebra is determined by its functional. -/
theorem val_injective : Function.Injective val := Subtype.val_injective

/-- The value of an element on the monomial `ξ^m`. -/
noncomputable def coeff (m : ℕ →₀ ℕ) : SteenrodAlgebra →ₗ[ZMod 2] ZMod 2 where
  toFun a := (val a).ofConv (mono m)
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

/-- The value of `a` on `ξ^m`, by definition. -/
theorem coeff_def (m : ℕ →₀ ℕ) (a : SteenrodAlgebra) : coeff m a = (val a).ofConv (mono m) := rfl

/-- Two elements of the Steenrod algebra with the same values on all monomials `ξ^m` are equal. -/
theorem ext_coeff {a b : SteenrodAlgebra} (h : ∀ m, coeff m a = coeff m b) : a = b :=
  val_injective (ext_mono h)

/-- The part of degree `n`. -/
noncomputable def deg (n : ℤ) : Submodule (ZMod 2) SteenrodAlgebra :=
  (supp n).comap val.toLinearMap

/-- An element lies in degree `n` if and only if it vanishes on every monomial `ξ^m` of weight
`≠ n`. -/
theorem mem_deg {n : ℤ} {a : SteenrodAlgebra} :
    a ∈ deg n ↔ ∀ m, (Finsupp.weight wt m : ℤ) ≠ n → coeff m a = 0 := by
  refine ⟨fun h m hm ↦ h _ hm _ (mono_mem m), fun h m hm x hx ↦ ?_⟩
  exact eqOn_gr (f := (val a).ofConv) (g := 0) (fun r hr ↦ h r (by rw [hr]; exact hm)) hx

/-- The unit takes the value `1` on `ξ^0 = 1` and `0` on every other monomial. -/
theorem coeff_one (m : ℕ →₀ ℕ) : coeff m 1 = if m = 0 then 1 else 0 := by
  rw [coeff_def, map_one, one_apply, counitAlg_mono]

/-- The Steenrod algebra is a graded monoid: `1` has degree `0`, and the product of elements of
degrees `i` and `j` has degree `i + j`, since the coproduct of `A_*` preserves the weight. -/
instance : SetLike.GradedMonoid deg where
  one_mem := mem_deg.2 fun m hm ↦ by
    have : m ≠ 0 := by rintro rfl; simp at hm
    simp [coeff_one, this]
  mul_mem i j a b ha hb := by
    intro m hm x hx
    change (val (a * b)).ofConv x = 0
    rw [map_mul]
    refine mul_eq_zero_of hx fun p q hpq ↦ ?_
    by_cases h : (p : ℤ) = i
    · exact .inr (hb q (by omega))
    · exact .inl (ha p h)

/-- The element with given values on finitely many monomials. -/
noncomputable def ofCoeffs (v : (ℕ →₀ ℕ) → ZMod 2) (n : ℕ)
    (hv : ∀ m, n < Finsupp.weight wt m → v m = 0) : SteenrodAlgebra :=
  ⟨WithConv.toConv (monoBasis.constr (ZMod 2) v), n,
    fun d hd x hx ↦ eqOn_gr (g := 0) (fun m hm ↦ by
      rw [← monoBasis_apply]
      exact (monoBasis.constr_basis (ZMod 2) v m).trans (hv m (by omega))) hx⟩

/-- `ofCoeffs v n hv` takes the value `v m` on `ξ^m`. -/
theorem coeff_ofCoeffs (v : (ℕ →₀ ℕ) → ZMod 2) (n : ℕ)
    (hv : ∀ m, n < Finsupp.weight wt m → v m = 0) (m : ℕ →₀ ℕ) :
    coeff m (ofCoeffs v n hv) = v m := by
  rw [coeff_def, ← monoBasis_apply]
  exact monoBasis.constr_basis (ZMod 2) v m

/-- Every element of the Steenrod algebra vanishes on all monomials of large enough weight. -/
theorem exists_bound (a : SteenrodAlgebra) :
    ∃ n, ∀ m, n < Finsupp.weight wt m → coeff m a = 0 := by
  obtain ⟨n, hn⟩ := a.2
  exact ⟨n, fun m hm ↦ hn _ hm _ (mono_mem m)⟩

/-- The Steenrod algebra is the internal direct sum of its homogeneous parts: an element is the
finite sum of its restrictions to the degrees `0, …, n` in which it lives. -/
theorem isInternal_deg : DirectSum.IsInternal deg := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    refine fun i ↦ Submodule.disjoint_def.2 fun a ha ha' ↦ ext_coeff fun m ↦ ?_
    by_cases hm : (Finsupp.weight wt m : ℤ) = i
    · have : ⨆ j, ⨆ (_ : j ≠ i), deg j ≤ LinearMap.ker (coeff m) :=
        iSup₂_le fun j hj b hb ↦ mem_deg.1 hb m (by rw [hm]; exact hj.symm)
      exact (this ha').trans (map_zero _).symm
    · exact (mem_deg.1 ha m hm).trans (map_zero _).symm
  · refine Submodule.eq_top_iff'.2 fun a ↦ ?_
    obtain ⟨n, hn⟩ := exists_bound a
    let c (i : ℕ) : SteenrodAlgebra :=
      ofCoeffs (fun m ↦ if Finsupp.weight wt m = i then coeff m a else 0) i fun m hm ↦ by
        simp [hm.ne']
    have hc (i : ℕ) : c i ∈ deg i := mem_deg.2 fun m hm ↦ by
      rw [coeff_ofCoeffs, ite_eq_right (by exact_mod_cast hm)]
    have : a = ∑ i ∈ range (n + 1), c i := ext_coeff fun m ↦ by
      rw [map_sum]
      simp only [c, coeff_ofCoeffs, sum_ite_eq, mem_range]
      split_ifs with h
      · rfl
      · exact hn m (by omega)
    rw [this]
    exact sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem (i : ℤ) (hc i)

/-- The Steenrod algebra as a graded algebra over `𝔽₂`. -/
noncomputable instance gradedAlgebra : GradedAlgebra deg :=
  { isInternal_deg.chooseDecomposition with }

/-- The Steenrod algebra vanishes in negative degrees. -/
theorem deg_eq_bot {p : ℤ} (hp : p < 0) : deg p = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ ha ↦ ext_coeff fun m ↦
    (mem_deg.1 ha m (by omega)).trans (map_zero _).symm

/-- An element of degree `0` is a scalar. -/
theorem eq_smul_one {a : SteenrodAlgebra} (ha : a ∈ deg 0) : a = coeff 0 a • 1 :=
  ext_coeff fun m ↦ by
    rw [map_smul, coeff_one]
    by_cases h : m = 0
    · simp [h]
    · rw [mem_deg.1 ha m (by exact_mod_cast fun h' ↦ h (weight_eq_zero.1 h'))]
      simp [h]

/-- The Milnor basis element dual to `ξ^r`. -/
noncomputable def milnor (r : ℕ →₀ ℕ) : SteenrodAlgebra := by
  classical
  exact ofCoeffs (fun m ↦ if m = r then 1 else 0) (Finsupp.weight wt r) fun m hm ↦ by
    simp [show m ≠ r by rintro rfl; omega]

/-- The Milnor basis element `Sq(r)` takes the value `1` on `ξ^r` and `0` on every other monomial.
-/
theorem coeff_milnor [DecidableEq (ℕ →₀ ℕ)] (r m : ℕ →₀ ℕ) :
    coeff m (milnor r) = if m = r then 1 else 0 := by
  rw [milnor, coeff_ofCoeffs]
  congr

/-- `Sq(r)` has the weight of `ξ^r` as its degree. -/
theorem milnor_mem (r : ℕ →₀ ℕ) : milnor r ∈ deg (Finsupp.weight wt r) := by
  classical
  exact mem_deg.2 fun m hm ↦ by rw [coeff_milnor, ite_eq_right (by rintro rfl; exact hm rfl)]

/-- The augmentation, the value on `1`. -/
noncomputable def aug : SteenrodAlgebra →ₐ[ZMod 2] ZMod 2 :=
  AlgHom.ofLinearMap (coeff 0) (by simp [coeff_one]) fun a b ↦ by
    simp only [coeff_def, map_mul, mono_zero]
    change LinearMap.mul' (ZMod 2) (ZMod 2) (TensorProduct.map _ _ (comulAlg 1)) = _
    rw [map_one, Algebra.TensorProduct.one_def]
    simp

/-- The augmentation vanishes in nonzero degrees. -/
theorem aug_eq_zero {p : ℤ} (hp : p ≠ 0) {a : SteenrodAlgebra} (ha : a ∈ deg p) : aug a = 0 :=
  mem_deg.1 ha 0 (by simpa using hp.symm)

/-! ### The module `𝔽₂` -/

/-- The module `𝔽₂`, on which elements of nonzero degree act as `0`. -/
def F2 : Type := ZMod 2

/-- The additive group of `𝔽₂`. -/
instance : AddCommGroup F2 := inferInstanceAs (AddCommGroup (ZMod 2))

/-- `𝔽₂` as a vector space over itself. -/
instance : Module (ZMod 2) F2 := inferInstanceAs (Module (ZMod 2) (ZMod 2))

/-- `𝔽₂` is free over itself. -/
instance : Module.Free (ZMod 2) F2 := inferInstanceAs (Module.Free (ZMod 2) (ZMod 2))

/-- `𝔽₂` has dimension `1` over itself. -/
theorem finrank_F2 : Module.finrank (ZMod 2) F2 = 1 := Module.finrank_self (ZMod 2)

/-- The Steenrod algebra acts on `𝔽₂` through the augmentation. -/
noncomputable instance : Module SteenrodAlgebra F2 := Module.compHom F2 aug.toRingHom

/-- The action of the Steenrod algebra on `𝔽₂` is multiplication by the augmentation. -/
theorem smul_F2 (a : SteenrodAlgebra) (x : F2) : a • x = aug a • x := rfl

/-- The actions of `𝔽₂` and of the Steenrod algebra on `𝔽₂` are compatible. -/
instance : IsScalarTower (ZMod 2) SteenrodAlgebra F2 :=
  ⟨fun c a x ↦ by rw [smul_F2, smul_F2, map_smul, smul_assoc]⟩

/-- The pieces of `𝔽₂`, which lives in degree `0`. -/
def piecesF2 (p : ℤ) : Submodule (ZMod 2) F2 := if p = 0 then ⊤ else ⊥

/-- `𝔽₂` is the internal direct sum of its pieces, `𝔽₂` in degree `0` and `0` elsewhere. -/
theorem isInternal_piecesF2 : DirectSum.IsInternal piecesF2 := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro i
    by_cases hi : i = 0
    · have : ⨆ j, ⨆ (_ : j ≠ i), piecesF2 j = ⊥ := by
        simp only [iSup_eq_bot]
        intro j hj
        simp [piecesF2, show j ≠ 0 by rintro rfl; exact hj hi.symm]
      rw [this]
      exact disjoint_bot_right
    · simp [piecesF2, hi]
  · exact top_unique (le_iSup_of_le 0 (by simp [piecesF2]))

/-- `𝔽₂` as a graded module over the Steenrod algebra, in degree `0`. -/
noncomputable def point : TauCeti.GradedModuleCat.{0} deg where
  carrier := F2
  grading := ⟨piecesF2, isInternal_piecesF2⟩
  gradedSMul := ⟨fun {i j} a x ha hx ↦ by
    change a • x ∈ piecesF2 (i + j)
    by_cases hi : i = 0
    · subst hi
      rw [zero_add, smul_F2]
      exact Submodule.smul_mem _ _ hx
    · rw [smul_F2, aug_eq_zero hi ha, zero_smul]
      exact zero_mem _⟩

/-- The piece of degree `0` of the point is all of `𝔽₂`. -/
theorem point_piece_zero : point.grading.piece 0 = ⊤ := by
  change piecesF2 0 = ⊤
  simp [piecesF2]

/-- The pieces of nonzero degree of the point vanish. -/
theorem point_piece {q : ℤ} (hq : q ≠ 0) : point.grading.piece q = ⊥ := by
  change piecesF2 q = ⊥
  simp [piecesF2, hq]

end SteenrodAlgebra

end AtlasOfSpheres
