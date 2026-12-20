import AtlasOfSpheres.Theory.Steenrod.SteenrodAlgebra
import AtlasOfSpheres.Theory.Steenrod.DualSteenrodWeight
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Lemmas
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated

/-!
# The C-motivic Steenrod algebra at the prime 2, over `𝔽₂[τ]`

`MotivicSteenrod` is the algebra of the functionals `f` on `A_*` with values in `𝔽₂[τ]`, with the
convolution product, that vanish in all large degrees and have `τ ^ mwt m ∣ f(ξ^m)` for every
monomial. Dually, it is the algebra with `𝔽₂[τ]`-basis `mil m` (the functional with value
`τ ^ mwt m` at `ξ^m` and `0` at the other monomials), and the product of two basis elements is the
classical one with the power `τ ^ (mwt a + mwt c - mwt m)` at the term of `m`. That this power is
not negative, that is that the functionals with the divisibility are closed under the product, is
`DualSteenrod.comul_mono_mem_w`.

It is graded by the degree (`MotivicSteenrod.gradedAlgebra`), zero in negative degrees, and has the
augmentation `aug` to `𝔽₂[τ]`, so that `𝔽₂[τ]` is a graded module in degree `0` (`pointC`). The
weight is not a grading of the algebra here; it only governs the powers of `τ` in the differentials
of a resolution (`MotivicResolution.lean`).
-/

namespace AtlasOfSpheres

open scoped TensorProduct Polynomial
open Finset DualSteenrod Polynomial

/-- `𝔽₂[τ]`. -/
abbrev F2τ : Type := (ZMod 2)[X]

/-- The variable `τ`. -/
noncomputable abbrev τ : F2τ := X

/-- All functionals on `A_*` with values in `𝔽₂[τ]`, with the convolution product. -/
abbrev DualSteenrodDualτ : Type := WithConv (DualSteenrod →ₗ[ZMod 2] F2τ)

namespace DualSteenrodDualτ

/-- A functional with values in `𝔽₂[τ]` is determined by its values on the monomials `ξ^m`. -/
theorem ext_mono {f g : DualSteenrodDualτ} (h : ∀ m, f.ofConv (mono m) = g.ofConv (mono m)) :
    f = g :=
  WithConv.ext (monoBasis.ext fun m ↦ by rw [monoBasis_apply]; exact h m)

/-- The functionals that vanish on the degrees `≠ n`. -/
def supp (n : ℤ) : Submodule F2τ DualSteenrodDualτ where
  carrier := {f | ∀ m : ℕ, (m : ℤ) ≠ n → ∀ x ∈ gr m, f.ofConv x = 0}
  zero_mem' := fun _ _ _ _ ↦ rfl
  add_mem' hf hg m hm x hx := by
    rw [WithConv.ofConv_add, LinearMap.add_apply, hf m hm x hx, hg m hm x hx, add_zero]
  smul_mem' c f hf m hm x hx := by
    rw [WithConv.ofConv_smul, LinearMap.smul_apply, hf m hm x hx, smul_zero]

/-- The product of functionals, if one factor vanishes on every term of the coproduct. -/
theorem mul_eq_zero_of {f g : DualSteenrodDualτ} {d : ℕ} {x : DualSteenrod} (hx : x ∈ gr d)
    (h : ∀ a b, a + b = d → (∀ y ∈ gr a, f.ofConv y = 0) ∨ ∀ y ∈ gr b, g.ofConv y = 0) :
    (f * g).ofConv x = 0 := by
  have key : ∀ z ∈ grTensor d, LinearMap.mul' (ZMod 2) F2τ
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

/-- The convolution product: `(f g)(x)` is `∑ f(x') g(x'')` over the coproduct `Δ x = ∑ x' ⊗ x''`.
-/
theorem mul_apply (f g : DualSteenrodDualτ) (x : DualSteenrod) :
    (f * g).ofConv x = LinearMap.mul' (ZMod 2) F2τ
      (TensorProduct.map f.ofConv g.ofConv (comulAlg x)) := rfl

/-- The unit of the convolution algebra is the counit of `A_*`, with values in `𝔽₂ ⊆ 𝔽₂[τ]`. -/
theorem one_apply (x : DualSteenrod) : (1 : DualSteenrodDualτ).ofConv x =
    algebraMap (ZMod 2) F2τ (counitAlg x) := rfl

/-- Scalars of `𝔽₂[τ]` act on functionals by multiplying their values. -/
theorem smul_apply (p : F2τ) (f : DualSteenrodDualτ) (x : DualSteenrod) :
    (p • f).ofConv x = p * f.ofConv x := rfl

end DualSteenrodDualτ

open DualSteenrodDualτ

/-- The functionals `f` of finite degree with `τ ^ mwt m ∣ f(ξ^m)`: a subalgebra over `𝔽₂[τ]`. -/
noncomputable def motivicSubalgebra : Subalgebra F2τ DualSteenrodDualτ where
  carrier := {f | (∃ n : ℕ, ∀ m, n < m → ∀ x ∈ gr m, f.ofConv x = 0) ∧
    ∀ m, τ ^ mwt m ∣ f.ofConv (mono m)}
  mul_mem' := by
    rintro f g ⟨⟨n, hn⟩, hf⟩ ⟨⟨n', hn'⟩, hg⟩
    refine ⟨⟨n + n', fun m hm x hx ↦ mul_eq_zero_of hx fun a b hab ↦ ?_⟩, fun m ↦ ?_⟩
    · by_cases h : n < a
      · exact .inl (hn a h)
      · exact .inr (hn' b (by omega))
    · -- the map `z ↦ f(a) g(c)` sends `wTensor w` to the multiples of `τ ^ w`
      let J (w : ℕ) : Submodule (ZMod 2) F2τ :=
        (Ideal.span {τ ^ w} : Ideal F2τ).restrictScalars (ZMod 2)
      have key : ∀ z ∈ wTensor (mwt m), LinearMap.mul' (ZMod 2) F2τ
          (TensorProduct.map f.ofConv g.ofConv z) ∈ J (mwt m) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | zero => simp
        | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
        | smul c x _ hx => rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ hx
        | mem z hz =>
          obtain ⟨a, c, hac, rfl⟩ := hz
          simp only [TensorProduct.map_tmul, LinearMap.mul'_apply]
          change _ ∈ (Ideal.span {τ ^ mwt m} : Ideal F2τ)
          rw [Ideal.mem_span_singleton]
          exact (pow_dvd_pow τ hac).trans (pow_add τ (mwt a) (mwt c) ▸ mul_dvd_mul (hf a) (hg c))
      have := key _ (comul_mono_mem_w m)
      change _ ∈ (Ideal.span {τ ^ mwt m} : Ideal F2τ) at this
      exact Ideal.mem_span_singleton.1 this
  add_mem' := by
    rintro f g ⟨⟨n, hn⟩, hf⟩ ⟨⟨n', hn'⟩, hg⟩
    refine ⟨⟨max n n', fun m hm x hx ↦ ?_⟩, fun m ↦ ?_⟩
    · rw [WithConv.ofConv_add, LinearMap.add_apply, hn m (by omega) x hx,
        hn' m (by omega) x hx, add_zero]
    · rw [WithConv.ofConv_add, LinearMap.add_apply]
      exact dvd_add (hf m) (hg m)
  algebraMap_mem' p := by
    refine ⟨⟨0, fun m hm x hx ↦ ?_⟩, fun m ↦ ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply]
      rw [counitAlg_eq_zero hm.ne' hx]
      simp
    · rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply, counitAlg_mono]
      by_cases h : m = 0
      · simp [h]
      · simp [h]

/-- **The C-motivic Steenrod algebra at `2`**, over `𝔽₂[τ]`. -/
def MotivicSteenrod : Type := motivicSubalgebra


namespace MotivicSteenrod

/-- The motivic Steenrod algebra is a ring, as a subalgebra of the convolution algebra. -/
noncomputable instance : Ring MotivicSteenrod := inferInstanceAs (Ring motivicSubalgebra)

/-- The motivic Steenrod algebra is an algebra over `𝔽₂[τ]`. -/
noncomputable instance : Algebra F2τ MotivicSteenrod :=
  inferInstanceAs (Algebra F2τ motivicSubalgebra)

/-- The functional of an element. -/
noncomputable def val : MotivicSteenrod →ₐ[F2τ] DualSteenrodDualτ := motivicSubalgebra.val

/-- An element of the motivic Steenrod algebra is determined by its functional. -/
theorem val_injective : Function.Injective val := Subtype.val_injective

/-- The value of an element on the monomial `ξ^m`. -/
noncomputable def coeff (m : ℕ →₀ ℕ) : MotivicSteenrod →ₗ[F2τ] F2τ where
  toFun a := (val a).ofConv (mono m)
  map_add' a b := by rw [map_add]; rfl
  map_smul' c a := by rw [map_smul]; rfl

/-- The value of `a` on `ξ^m`, by definition. -/
theorem coeff_def (m : ℕ →₀ ℕ) (a : MotivicSteenrod) : coeff m a = (val a).ofConv (mono m) := rfl

/-- Two elements with the same values on all monomials `ξ^m` are equal. -/
theorem ext_coeff {a b : MotivicSteenrod} (h : ∀ m, coeff m a = coeff m b) : a = b :=
  val_injective (ext_mono h)

/-- The value of an element on `ξ^m` is divisible by `τ ^ mwt m`. -/
theorem dvd_coeff (m : ℕ →₀ ℕ) (a : MotivicSteenrod) : τ ^ mwt m ∣ coeff m a := a.2.2 m

/-- The powers of `τ` are nonzero in `𝔽₂[τ]`. -/
theorem τ_pow_ne_zero (n : ℕ) : τ ^ n ≠ 0 := pow_ne_zero _ X_ne_zero

/-- The value on `ξ^m` divided by `τ ^ mwt m`: the coordinate in the basis `mil`. -/
noncomputable def sc (m : ℕ →₀ ℕ) (a : MotivicSteenrod) : F2τ := (dvd_coeff m a).choose

/-- The value on `ξ^m` is `τ ^ mwt m` times the coordinate `sc m a`. -/
theorem coeff_eq (m : ℕ →₀ ℕ) (a : MotivicSteenrod) : coeff m a = τ ^ mwt m * sc m a :=
  (dvd_coeff m a).choose_spec

/-- The coordinate `sc m a` is the unique `x` with `a(ξ^m) = τ ^ mwt m * x`, since `𝔽₂[τ]` is a
domain. -/
theorem sc_eq_iff {m : ℕ →₀ ℕ} {a : MotivicSteenrod} {x : F2τ} :
    sc m a = x ↔ coeff m a = τ ^ mwt m * x := by
  rw [coeff_eq]
  exact ⟨fun h ↦ by rw [h], fun h ↦ mul_left_cancel₀ (τ_pow_ne_zero _) h⟩

/-- Two elements with the same coordinates in the basis `mil` are equal. -/
theorem ext_sc {a b : MotivicSteenrod} (h : ∀ m, sc m a = sc m b) : a = b :=
  ext_coeff fun m ↦ by rw [coeff_eq, coeff_eq, h]

/-- The coordinates are additive. -/
theorem sc_add (m : ℕ →₀ ℕ) (a b : MotivicSteenrod) : sc m (a + b) = sc m a + sc m b := by
  rw [sc_eq_iff, map_add, coeff_eq, coeff_eq, mul_add]

/-- The coordinates are `𝔽₂[τ]`-linear. -/
theorem sc_smul (m : ℕ →₀ ℕ) (p : F2τ) (a : MotivicSteenrod) : sc m (p • a) = p * sc m a := by
  rw [sc_eq_iff, map_smul, coeff_eq, smul_eq_mul]; ring

/-- The coordinates of `0` vanish. -/
@[simp] theorem sc_zero (m : ℕ →₀ ℕ) : sc m (0 : MotivicSteenrod) = 0 := by
  rw [sc_eq_iff, map_zero, mul_zero]

/-- The part of degree `n`. -/
noncomputable def deg (n : ℤ) : Submodule F2τ MotivicSteenrod :=
  (supp n).comap val.toLinearMap

/-- An element lies in degree `n` if and only if it vanishes on every monomial `ξ^m` of weight
`≠ n`. -/
theorem mem_deg {n : ℤ} {a : MotivicSteenrod} :
    a ∈ deg n ↔ ∀ m, (Finsupp.weight wt m : ℤ) ≠ n → coeff m a = 0 := by
  refine ⟨fun h m hm ↦ h _ hm _ (mono_mem m), fun h m hm x hx ↦ ?_⟩
  exact eqOn_gr (V := F2τ) (f := (val a).ofConv) (g := 0)
    (fun r hr ↦ h r (by rw [hr]; exact hm)) hx

/-- The unit takes the value `1` on `ξ^0 = 1` and `0` on every other monomial. -/
theorem coeff_one (m : ℕ →₀ ℕ) : coeff m 1 = if m = 0 then 1 else 0 := by
  rw [coeff_def, map_one, one_apply, counitAlg_mono]
  split_ifs <;> simp

/-- A monomial of degree `0` has motivic weight `0`. -/
theorem mwt_eq_zero {m : ℕ →₀ ℕ} (h : Finsupp.weight wt m = 0) : mwt m = 0 := by
  rw [weight_eq_zero.1 h]; simp

/-- The motivic Steenrod algebra is a graded monoid for the degree: the coproduct of `A_*` preserves
the degree. -/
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

/-- The element with given coordinates on finitely many monomials. -/
noncomputable def ofSc (v : (ℕ →₀ ℕ) → F2τ) (n : ℕ)
    (hv : ∀ m, n < Finsupp.weight wt m → v m = 0) : MotivicSteenrod :=
  ⟨WithConv.toConv (monoBasis.constr (ZMod 2) fun m ↦ τ ^ mwt m * v m),
    ⟨n, fun d hd x hx ↦ eqOn_gr (V := F2τ) (g := 0) (fun m hm ↦ by
      rw [← monoBasis_apply]
      refine (monoBasis.constr_basis (ZMod 2) _ m).trans ?_
      simp [hv m (by omega)]) hx⟩,
    fun m ↦ ⟨v m, by
      rw [← monoBasis_apply]
      exact monoBasis.constr_basis (ZMod 2) (fun m ↦ τ ^ mwt m * v m) m⟩⟩

/-- `ofSc v n hv` takes the value `τ ^ mwt m * v m` on `ξ^m`. -/
theorem coeff_ofSc (v : (ℕ →₀ ℕ) → F2τ) (n : ℕ)
    (hv : ∀ m, n < Finsupp.weight wt m → v m = 0) (m : ℕ →₀ ℕ) :
    coeff m (ofSc v n hv) = τ ^ mwt m * v m := by
  rw [coeff_def, ← monoBasis_apply]
  exact monoBasis.constr_basis (ZMod 2) (fun m ↦ τ ^ mwt m * v m) m

/-- The coordinates of `ofSc v n hv` are `v`. -/
theorem sc_ofSc (v : (ℕ →₀ ℕ) → F2τ) (n : ℕ)
    (hv : ∀ m, n < Finsupp.weight wt m → v m = 0) (m : ℕ →₀ ℕ) :
    sc m (ofSc v n hv) = v m := sc_eq_iff.2 (coeff_ofSc v n hv m)

/-- Every element vanishes on all monomials of large enough degree. -/
theorem exists_bound (a : MotivicSteenrod) :
    ∃ n, ∀ m, n < Finsupp.weight wt m → coeff m a = 0 := by
  obtain ⟨n, hn⟩ := a.2.1
  exact ⟨n, fun m hm ↦ hn _ hm _ (mono_mem m)⟩

/-- The motivic Steenrod algebra is the internal direct sum of its homogeneous parts. -/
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
    let c (i : ℕ) : MotivicSteenrod :=
      ofSc (fun m ↦ if Finsupp.weight wt m = i then sc m a else 0) i fun m hm ↦ by
        simp [hm.ne']
    have hc (i : ℕ) : c i ∈ deg i := mem_deg.2 fun m hm ↦ by
      rw [coeff_ofSc, ite_eq_right_iff.2 (fun h ↦ absurd (by exact_mod_cast h) hm)]
      simp
    have : a = ∑ i ∈ range (n + 1), c i := ext_coeff fun m ↦ by
      rw [map_sum]
      simp only [c, coeff_ofSc]
      by_cases h : Finsupp.weight wt m < n + 1
      · rw [Finset.sum_eq_single (Finsupp.weight wt m)]
        · simp [coeff_eq]
        · intro b _ hb; simp [Ne.symm hb]
        · intro hh; exact absurd (mem_range.2 h) hh
      · rw [hn m (by omega)]
        refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
        have : Finsupp.weight wt m ≠ i := by have := mem_range.1 hi; omega
        simp [this]
    rw [this]
    exact sum_mem fun i _ ↦ Submodule.mem_iSup_of_mem (i : ℤ) (hc i)

/-- The motivic Steenrod algebra as a graded algebra over `𝔽₂[τ]`, graded by the degree. -/
noncomputable instance gradedAlgebra : GradedAlgebra deg :=
  { isInternal_deg.chooseDecomposition with }

/-- The motivic Steenrod algebra vanishes in negative degrees. -/
theorem deg_eq_bot {p : ℤ} (hp : p < 0) : deg p = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ ha ↦ ext_coeff fun m ↦
    (mem_deg.1 ha m (by omega)).trans (map_zero _).symm

/-- The augmentation, the value on `1`. -/
noncomputable def aug : MotivicSteenrod →ₐ[F2τ] F2τ :=
  AlgHom.ofLinearMap (coeff 0) (by simp [coeff_one]) fun a b ↦ by
    simp only [coeff_def, map_mul, mono_zero]
    change LinearMap.mul' (ZMod 2) F2τ (TensorProduct.map _ _ (comulAlg 1)) = _
    rw [map_one, Algebra.TensorProduct.one_def]
    simp

/-- The augmentation vanishes in nonzero degrees. -/
theorem aug_eq_zero {p : ℤ} (hp : p ≠ 0) {a : MotivicSteenrod} (ha : a ∈ deg p) : aug a = 0 :=
  mem_deg.1 ha 0 (by simpa using hp.symm)


/-! ### The module `𝔽₂[τ]` -/

/-- The module `𝔽₂[τ]`, on which elements of nonzero degree act as `0`. -/
def Fτ : Type := F2τ

/-- The additive group of `𝔽₂[τ]`. -/
noncomputable instance : AddCommGroup Fτ := inferInstanceAs (AddCommGroup F2τ)

/-- `𝔽₂[τ]` as a module over itself. -/
noncomputable instance : Module F2τ Fτ := inferInstanceAs (Module F2τ F2τ)

/-- The motivic Steenrod algebra acts on `𝔽₂[τ]` through the augmentation. -/
noncomputable instance : Module MotivicSteenrod Fτ := Module.compHom Fτ aug.toRingHom

/-- The action on `𝔽₂[τ]` is multiplication by the augmentation. -/
theorem smul_Fτ (a : MotivicSteenrod) (x : Fτ) : a • x = aug a • x := rfl

/-- The actions of `𝔽₂[τ]` and of the motivic Steenrod algebra on `𝔽₂[τ]` are compatible. -/
instance : IsScalarTower F2τ MotivicSteenrod Fτ :=
  ⟨fun c a x ↦ by rw [smul_Fτ, smul_Fτ, map_smul, smul_assoc]⟩

/-- The pieces of `𝔽₂[τ]`, which lives in degree `0`. -/
noncomputable def piecesFτ (p : ℤ) : Submodule F2τ Fτ := if p = 0 then ⊤ else ⊥

/-- `𝔽₂[τ]` is the internal direct sum of its pieces, all of it in degree `0` and `0` elsewhere. -/
theorem isInternal_piecesFτ : DirectSum.IsInternal piecesFτ := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro i
    by_cases hi : i = 0
    · have : ⨆ j, ⨆ (_ : j ≠ i), piecesFτ j = ⊥ := by
        simp only [iSup_eq_bot]
        intro j hj
        simp [piecesFτ, show j ≠ 0 by rintro rfl; exact hj hi.symm]
      rw [this]
      exact disjoint_bot_right
    · simp [piecesFτ, hi]
  · exact top_unique (le_iSup_of_le 0 (by simp [piecesFτ]))

/-- `𝔽₂[τ]` as a graded module over the motivic Steenrod algebra, in degree `0`. -/
noncomputable def pointC : TauCeti.GradedModuleCat.{0} deg where
  carrier := Fτ
  grading := ⟨piecesFτ, isInternal_piecesFτ⟩
  gradedSMul := ⟨fun {i j} a x ha hx ↦ by
    change a • x ∈ piecesFτ (i + j)
    by_cases hi : i = 0
    · subst hi
      rw [zero_add, smul_Fτ]
      exact Submodule.smul_mem _ _ hx
    · rw [smul_Fτ, aug_eq_zero hi ha, zero_smul]
      exact zero_mem _⟩

/-- The piece of degree `0` of `pointC` is all of `𝔽₂[τ]`. -/
theorem pointC_piece_zero : pointC.grading.piece 0 = ⊤ := by
  change piecesFτ 0 = ⊤
  simp [piecesFτ]

/-- The pieces of nonzero degree of `pointC` vanish. -/
theorem pointC_piece {q : ℤ} (hq : q ≠ 0) : pointC.grading.piece q = ⊥ := by
  change piecesFτ q = ⊥
  simp [piecesFτ, hq]

/-! ### Basis elements -/

open Classical in
/-- The element with the scaled coordinate `1` at `ξ^r` and `0` elsewhere. -/
noncomputable def mil (r : ℕ →₀ ℕ) : MotivicSteenrod :=
  ofSc (fun m ↦ if m = r then 1 else 0) (Finsupp.weight wt r) fun m hm ↦ by
    simp [show m ≠ r by rintro rfl; omega]

open Classical in
/-- The basis element `mil r` takes the value `τ ^ mwt r` on `ξ^r` and `0` on every other monomial.
-/
theorem coeff_mil (r m : ℕ →₀ ℕ) : coeff m (mil r) = τ ^ mwt m * if m = r then 1 else 0 :=
  coeff_ofSc _ _ _ m

open Classical in
/-- `mil r` has the degree of `ξ^r`. -/
theorem mil_mem (r : ℕ →₀ ℕ) : mil r ∈ deg (Finsupp.weight wt r) :=
  mem_deg.2 fun m hm ↦ by
    rw [coeff_mil, ite_eq_right_iff.2 (fun h ↦ absurd (by rw [h]) hm), mul_zero]

end MotivicSteenrod

end AtlasOfSpheres
