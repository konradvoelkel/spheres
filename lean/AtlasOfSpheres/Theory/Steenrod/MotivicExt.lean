import AtlasOfSpheres.Theory.Steenrod.MotivicResolution
import AtlasOfSpheres.Theory.Steenrod.MotivicResolutionData
import AtlasOfSpheres.Theory.Steenrod.SteenrodExt

/-!
# Ext over the ℂ-motivic Steenrod algebra in low degrees

`ExtC s t` is `Ext^{s,t}(𝔽₂[τ], 𝔽₂[τ])` over the ℂ-motivic Steenrod algebra, an `𝔽₂[τ]`-module.

The resolution of `MotivicResolution.lean` is not minimal: the differentials of the complex
`Hom(Cₛ, Y)` have entries that are powers of `τ`, and they do not vanish into `Y = 𝔽₂[τ]{t}`. So
`TruncatedResolution.extEquiv`, which needs all differentials to vanish, does not apply, and we use
the description of `Ext` as the cohomology of this complex (`extOf`, `extOf_eq_zero_iff`,
`extOf_surjective`), which holds degree by degree.

Results, for `t ≤ 8` (all by `decide +kernel` on the checked certificate, no `sorry`):
`finrank_extC_table` with `free_extC` (free of the stated rank except at two places),
`subsingleton_extC_three_eight` (`Ext³,⁸ = 0`) and `nonempty_extC_four_eight` (`Ext⁴,⁸ ≅ 𝔽₂[τ]/τ`,
the class `h₁⁴` killed by `τ`). The Adams–Novikov and Adams spectral sequences are not formalized,
so this is only the `E₂` page.
-/

namespace AtlasOfSpheres

open CategoryTheory TauCeti TauCeti.GradedModuleCat Abelian DualSteenrod ExtCheck

/-- The category of graded modules over the motivic Steenrod algebra has `Ext` groups, since it has
enough projectives. -/
noncomputable instance : HasExt.{0} (GradedModuleCat.{0} MotivicSteenrod.deg) :=
  hasExt_of_enoughProjectives _

namespace TruncatedResolution

variable {k : Type} [CommRing k] {A : Type} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  {M : GradedModuleCat.{0} 𝒜} {N : ℤ} (R : TruncatedResolution 𝒜 M N)
  {Y : GradedModuleCat.{0} 𝒜} {t : ℤ} (ht : t ≤ N) (hY : ∀ q, q ≠ t → Y.grading.piece q = ⊥)
  (h𝒜 : ∀ p < 0, 𝒜 p = ⊥)

/-- The bijection `homEquiv` restricts a map out of the extended term to the given generators. -/
theorem homEquiv_apply (s : ℕ) (f : R.P s ⟶ Y) : R.homEquiv ht hY s f = R.inc s ≫ f := rfl

include ht hY in
/-- A map out of the extended term is killed by the differential if the map restricted to the given
generators is. -/
theorem D_comp_iff (s : ℕ) (f : R.P s ⟶ Y) :
    R.D s ≫ f = 0 ↔ R.d s ≫ R.inc s ≫ f = 0 := by
  rw [← (R.homEquiv ht hY (s + 1)).map_eq_zero_iff, R.homEquiv_apply ht hY, ← Category.assoc,
    R.inc_D,
    Category.assoc]

variable [HasExt.{0} (GradedModuleCat.{0} 𝒜)]

omit [HasExt (GradedModuleCat.{0} 𝒜)] in
/-- The differential of the projective resolution made from `R` is `R.D`. -/
theorem complex_d_eq (s : ℕ) (g : (R.extend h𝒜).toProjectiveResolution.complex.X s ⟶ Y) :
    (R.extend h𝒜).toProjectiveResolution.complex.d (s + 1) s ≫ g = R.D s ≫ g := by
  rw [(R.extend h𝒜).toProjectiveResolution_complex_d, Category.assoc, Category.assoc]
  simp only [GradedProjectiveResolution.toProjectiveResolutionXIso, Iso.refl_hom, Iso.refl_inv]
  exact Category.id_comp _ |>.trans (congrArg (R.D s ≫ ·) (Category.id_comp g))

omit [HasExt (GradedModuleCat.{0} 𝒜)] in
include ht hY in
/-- A map is killed by the differential of the projective resolution if and only if its restriction
to the given generators is killed by `R.d`. -/
theorem complex_d_comp_iff (s : ℕ)
    (f : (R.extend h𝒜).toProjectiveResolution.complex.X s ⟶ Y) :
    (R.extend h𝒜).toProjectiveResolution.complex.d (s + 1) s ≫ f = 0 ↔
      R.d s ≫ R.inc s ≫ f = 0 := by
  rw [← R.D_comp_iff ht hY s f]
  rw [(R.extend h𝒜).toProjectiveResolution_complex_d, Category.assoc, Category.assoc]
  simp only [GradedProjectiveResolution.toProjectiveResolutionXIso, Iso.refl_hom, Iso.refl_inv,
    ]
  exact Iff.rfl

include ht hY in
omit [HasExt (GradedModuleCat.{0} 𝒜)] in
/-- If every map out of `Cₛ` is killed by `R.d`, every map out of the term `s` of the projective
resolution is killed by its differential. -/
theorem complex_d_comp_of (s : ℕ) (hmin : ∀ f : free 𝒜 (R.deg s) ⟶ Y, R.d s ≫ f = 0)
    (f : (R.extend h𝒜).toProjectiveResolution.complex.X s ⟶ Y) :
    (R.extend h𝒜).toProjectiveResolution.complex.d (s + 1) s ≫ f = 0 :=
  (R.complex_d_comp_iff ht hY h𝒜 s f).2 (hmin _)

/-- **`Ext⁰(M, Y)`**, when the first differential vanishes into `Y`. -/
noncomputable def ext0Equiv (hmin : ∀ f : free 𝒜 (R.deg 0) ⟶ Y, R.d 0 ≫ f = 0) :
    Ext.{0} M Y 0 ≃ₗ[k] (free 𝒜 (R.deg 0) ⟶ Y) :=
  ((Ext.linearEquiv₀ (R := k)).trans ((R.extend h𝒜).augmentationLinearEquiv
    (fun f ↦ (R.D_comp_iff ht hY 0 f).2 (hmin _)))).trans (R.homEquiv ht hY 0)

/-- **`Extˢ⁺¹(M, Y)`**, when the differentials next to it vanish into `Y`. -/
noncomputable def extSuccEquiv (s : ℕ)
    (h₁ : ∀ f : free 𝒜 (R.deg (s + 1)) ⟶ Y, R.d (s + 1) ≫ f = 0)
    (h₂ : ∀ g : free 𝒜 (R.deg s) ⟶ Y, R.d s ≫ g = 0) :
    Ext.{0} M Y (s + 1) ≃ₗ[k] (free 𝒜 (R.deg (s + 1)) ⟶ Y) :=
  ((R.extend h𝒜).toProjectiveResolution.extLinearEquiv s
    (R.complex_d_comp_of ht hY h𝒜 (s + 1) h₁) (R.complex_d_comp_of ht hY h𝒜 s h₂)).symm.trans
      (R.homEquiv ht hY (s + 1))

/-! ### Cocycles of `Hom(Cₛ, Y)` and their classes -/

/-- The class in `Extˢ⁺¹(M, Y)` of a cocycle `f : Cₛ₊₁ ⟶ Y`, that is `d ≫ f = 0`. -/
noncomputable def extOf (s : ℕ) (f : free 𝒜 (R.deg (s + 1)) ⟶ Y)
    (hf : R.d (s + 1) ≫ f = 0) : Ext.{0} M Y (s + 1) :=
  (R.extend h𝒜).toProjectiveResolution.extMk ((R.homEquiv ht hY (s + 1)).symm f) (s + 2) rfl
    ((R.complex_d_comp_iff ht hY h𝒜 (s + 1) _).2 (by
      rw [← R.homEquiv_apply ht hY, LinearEquiv.apply_symm_apply]
      exact hf))

/-- The class of a cocycle `f` vanishes if and only if `f` is a coboundary `d ≫ g`. -/
theorem extOf_eq_zero_iff (s : ℕ) (f : free 𝒜 (R.deg (s + 1)) ⟶ Y)
    (hf : R.d (s + 1) ≫ f = 0) :
    R.extOf ht hY h𝒜 s f hf = 0 ↔ ∃ g : free 𝒜 (R.deg s) ⟶ Y, R.d s ≫ g = f := by
  unfold extOf
  refine ((R.extend h𝒜).toProjectiveResolution.extMk_eq_zero_iff
    ((R.homEquiv ht hY (s + 1)).symm f) (s + 2) rfl _ s rfl).trans ?_
  have key (g : R.P s ⟶ Y) :
      R.D s ≫ g = (R.homEquiv ht hY (s + 1)).symm f ↔ R.d s ≫ R.inc s ≫ g = f := by
    rw [← (R.homEquiv ht hY (s + 1)).injective.eq_iff, R.homEquiv_apply ht hY,
      LinearEquiv.apply_symm_apply, ← Category.assoc, R.inc_D, Category.assoc]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨R.inc s ≫ g, (key g).1 ((R.complex_d_eq h𝒜 s g).symm.trans hg)⟩
  · rintro ⟨g, hg⟩
    refine ⟨(R.homEquiv ht hY s).symm g, (R.complex_d_eq h𝒜 s _).trans ((key _).2 ?_)⟩
    rw [← R.homEquiv_apply ht hY, LinearEquiv.apply_symm_apply]
    exact hg

/-- Every class in `Extˢ⁺¹(M, Y)` is the class of a cocycle `f : Cₛ₊₁ ⟶ Y`. -/
theorem extOf_surjective (s : ℕ) (α : Ext.{0} M Y (s + 1)) :
    ∃ (f : free 𝒜 (R.deg (s + 1)) ⟶ Y) (hf : R.d (s + 1) ≫ f = 0), R.extOf ht hY h𝒜 s f hf = α := by
  obtain ⟨g, hg, rfl⟩ := (R.extend h𝒜).toProjectiveResolution.extMk_surjective α (s + 2) rfl
  refine ⟨R.inc (s + 1) ≫ g, (R.complex_d_comp_iff ht hY h𝒜 (s + 1) g).1 hg, ?_⟩
  have e : (R.homEquiv ht hY (s + 1)).symm (R.inc (s + 1) ≫ g) = g :=
    (R.homEquiv ht hY (s + 1)).symm_apply_apply g
  have congr : ∀ (g₁ g₂ : (R.extend h𝒜).toProjectiveResolution.complex.X (s + 1) ⟶ Y)
      (h : g₁ = g₂) (h1 h2), (R.extend h𝒜).toProjectiveResolution.extMk g₁ (s + 2) rfl h1 =
        (R.extend h𝒜).toProjectiveResolution.extMk g₂ (s + 2) rfl h2 := by
    rintro _ _ rfl _ _; rfl
  exact congr _ _ e _ _

include ht hY h𝒜 in
/-- `Extˢ⁺¹(M, Y)` vanishes if every cocycle `Cₛ₊₁ ⟶ Y` is zero. -/
theorem extOf_subsingleton (s : ℕ)
    (h : ∀ f : free 𝒜 (R.deg (s + 1)) ⟶ Y, R.d (s + 1) ≫ f = 0 → f = 0) :
    Subsingleton (Ext.{0} M Y (s + 1)) := by
  refine subsingleton_of_forall_eq 0 fun α ↦ ?_
  obtain ⟨f, hf, rfl⟩ := R.extOf_surjective ht hY h𝒜 s α
  obtain rfl := h f hf
  exact (R.extOf_eq_zero_iff ht hY h𝒜 s 0 hf).2 ⟨0, by simp⟩

/-- The class of a sum of cocycles is the sum of the classes. -/
theorem extOf_add (s : ℕ) (f g : free 𝒜 (R.deg (s + 1)) ⟶ Y) (hf : R.d (s + 1) ≫ f = 0)
    (hg : R.d (s + 1) ≫ g = 0) (hfg : R.d (s + 1) ≫ (f + g) = 0) :
    R.extOf ht hY h𝒜 s (f + g) hfg = R.extOf ht hY h𝒜 s f hf + R.extOf ht hY h𝒜 s g hg := by
  have congr : ∀ (g₁ g₂ : (R.extend h𝒜).toProjectiveResolution.complex.X (s + 1) ⟶ Y)
      (h : g₁ = g₂) (h1 h2), (R.extend h𝒜).toProjectiveResolution.extMk g₁ (s + 2) rfl h1 =
        (R.extend h𝒜).toProjectiveResolution.extMk g₂ (s + 2) rfl h2 := by
    rintro _ _ rfl _ _; rfl
  unfold extOf
  exact (congr _ _ (map_add _ f g) _ _).trans
    ((R.extend h𝒜).toProjectiveResolution.add_extMk _ _ (s + 2) rfl _ _).symm

/-- The class of a scalar multiple of a cocycle is the multiple of the class. -/
theorem extOf_smul (s : ℕ) (a : k) (f : free 𝒜 (R.deg (s + 1)) ⟶ Y) (hf : R.d (s + 1) ≫ f = 0)
    (haf : R.d (s + 1) ≫ (a • f) = 0) :
    R.extOf ht hY h𝒜 s (a • f) haf = a • R.extOf ht hY h𝒜 s f hf := by
  have congr : ∀ (g₁ g₂ : (R.extend h𝒜).toProjectiveResolution.complex.X (s + 1) ⟶ Y)
      (h : g₁ = g₂) (h1 h2), (R.extend h𝒜).toProjectiveResolution.extMk g₁ (s + 2) rfl h1 =
        (R.extend h𝒜).toProjectiveResolution.extMk g₂ (s + 2) rfl h2 := by
    rintro _ _ rfl _ _; rfl
  unfold extOf
  exact (congr _ _ (map_smul _ a f) _ _).trans
    ((R.extend h𝒜).toProjectiveResolution.smul_extMk a _ (s + 2) rfl _).symm

/-- `Extˢ⁺¹(M, Y)` as the cohomology of `Hom(C, Y)`, when every map `Cₛ₊₁ ⟶ Y` is a cocycle. -/
noncomputable def extSuccQuot (s : ℕ)
    (h₁ : ∀ f : free 𝒜 (R.deg (s + 1)) ⟶ Y, R.d (s + 1) ≫ f = 0) :
    ((free 𝒜 (R.deg (s + 1)) ⟶ Y) ⧸ LinearMap.range (Linear.leftComp k Y (R.d s))) ≃ₗ[k]
      Ext.{0} M Y (s + 1) :=
  let φ : (free 𝒜 (R.deg (s + 1)) ⟶ Y) →ₗ[k] Ext.{0} M Y (s + 1) :=
    { toFun := fun f ↦ R.extOf ht hY h𝒜 s f (h₁ f)
      map_add' := fun f g ↦ R.extOf_add ht hY h𝒜 s f g (h₁ f) (h₁ g) (h₁ _)
      map_smul' := fun a f ↦ R.extOf_smul ht hY h𝒜 s a f (h₁ f) (h₁ _) }
  have hker : LinearMap.ker φ = LinearMap.range (Linear.leftComp k Y (R.d s)) := by
    ext f
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    exact (R.extOf_eq_zero_iff ht hY h𝒜 s f (h₁ f)).trans Iff.rfl
  (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective fun α ↦ by
    obtain ⟨f, hf, rfl⟩ := R.extOf_surjective ht hY h𝒜 s α
    exact ⟨f, rfl⟩)

end TruncatedResolution

/-- `Ext^{s,t}(𝔽₂[τ], 𝔽₂[τ])` over the ℂ-motivic Steenrod algebra, an `𝔽₂[τ]`-module. -/
abbrev ExtC (s : ℕ) (t : ℤ) : Type := Abelian.Ext.{0} MotivicSteenrod.pointC
  (MotivicSteenrod.pointC.shiftObj t) s

namespace MotivicSteenrod

/-- The shift `𝔽₂[τ]{t}` vanishes in the degrees `≠ t`. -/
theorem pointC_shift_piece (t : ℤ) {q : ℤ} (hq : q ≠ t) :
    (pointC.shiftObj t).grading.piece q = ⊥ := by
  refine shiftObj_piece_eq_bot_of_concentrated (fun _ ↦ pointC_piece) t q ?_
  rwa [zero_add]

/-- The shift `𝔽₂[τ]{t}` is all of `𝔽₂[τ]` in degree `t`. -/
theorem pointC_shift_piece_self (t : ℤ) : (pointC.shiftObj t).grading.piece t = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x ↦ (mem_shiftObj_piece_iff pointC t t x).2 ?_
  rw [sub_self, pointC_piece_zero]
  exact Submodule.mem_top

/-- The scalars act on `𝔽₂[τ]{t}` through the augmentation. -/
theorem smul_pointC_shift (t : ℤ) (a : MotivicSteenrod) (y : (pointC.shiftObj t)) :
    a • y = aug a • (show Fτ from y) := rfl

end MotivicSteenrod

namespace ExtCertificateC

open MotivicSteenrod

variable {c : ExtCertificateC}

/-- The maps `Cₛ ⟶ 𝔽₂[τ]{t}` are the families of elements of `𝔽₂[τ]`, one for each generator
of degree `t`. -/
noncomputable def homEquivFree (c : ExtCertificateC) (s t : ℕ) :
    (free MotivicSteenrod.deg (c.base.fam s) ⟶ pointC.shiftObj (t : ℤ)) ≃ₗ[F2τ]
      ({i : Fin (c.base.num s) // c.base.dgr s i = t} → F2τ) where
  toFun f i := ((freeHomEquiv (pointC.shiftObj (t : ℤ)) f i.1 : pointC.shiftObj (t : ℤ)) : Fτ)
  invFun g := (freeHomEquiv (pointC.shiftObj (t : ℤ))).symm fun i ↦
    if h : c.base.dgr s i = t then
      ⟨(g ⟨i, h⟩ : Fτ), by
        have : c.base.fam s i = (t : ℤ) := by unfold ExtCertificate.fam; exact_mod_cast h
        rw [this, pointC_shift_piece_self]; trivial⟩
    else ⟨0, zero_mem _⟩
  map_add' f g := rfl
  map_smul' a f := rfl
  left_inv f := by
    refine (freeHomEquiv (pointC.shiftObj (t : ℤ))).injective ?_
    rw [LinearEquiv.apply_symm_apply]
    funext i
    apply Subtype.ext
    by_cases h : c.base.dgr s i = t
    · simp [h]
    · have hmem := (freeHomEquiv (pointC.shiftObj (t : ℤ)) f i).2
      have : c.base.fam s i ≠ (t : ℤ) := by unfold ExtCertificate.fam; exact_mod_cast h
      generalize hz : ((freeHomEquiv (pointC.shiftObj (t : ℤ)) f i : pointC.shiftObj (t : ℤ))) = z
        at hmem ⊢
      rw [pointC_shift_piece _ this] at hmem
      simp only [h, dite_false]
      exact ((Submodule.mem_bot _).1 hmem).symm
  right_inv g := by
    funext i
    change ((freeHomEquiv (pointC.shiftObj (t : ℤ))
      ((freeHomEquiv (pointC.shiftObj (t : ℤ))).symm _) i.1 : pointC.shiftObj (t : ℤ)) : Fτ) = _
    rw [LinearEquiv.apply_symm_apply]
    simp [i.2]
    rfl


/-! ### The differentials of `Hom(C, 𝔽₂[τ]{t})` -/

/-- The augmentation is the value on `ξ^0 = 1`. -/
theorem aug_eq_coeff (a : MotivicSteenrod) : aug a = coeff 0 a := rfl

open Classical in
/-- The augmentation of `mil r` is `1` for `r = 0` and `0` otherwise. -/
theorem aug_mil (r : ℕ →₀ ℕ) : aug (mil r) = if 0 = r then 1 else 0 := by
  rw [aug_eq_coeff, coeff_mil, mwt_zero, pow_zero, one_mul]

/-- The coefficient of `eⱼ` in `d eᵢ` that survives in the cochain complex: the terms with
`S = 1`, whose power of `τ` is the difference of the weights. -/
noncomputable def ucoef (c : ExtCertificateC) (s i j : ℕ) : F2τ :=
  ((c.base.terms s i).map fun q ↦ if q.1 = j ∧ q.2 = 1 then τ ^ c.eterm s i q else 0).sum

/-- The augmentation of the coordinate `j` of `d eᵢ` is the surviving coefficient `ucoef s i j`. -/
theorem aug_dgen (hc : c.Valid) {s i : ℕ} (hi : i < c.base.num (s + 1)) (j : Fin (c.base.num s)) :
    aug ((c.dgen s i) j) = c.ucoef s i j := by
  classical
  have key : ∀ T : Places, (∀ q ∈ T, Good q.2) →
      aug ((T.map fun q ↦ if q.1 = (j : ℕ) then τ ^ c.eterm s i q • mil (expo q.2) else 0).sum) =
        (T.map fun q ↦ if q.1 = (j : ℕ) ∧ q.2 = 1 then τ ^ c.eterm s i q else 0).sum := by
    intro T
    induction T with
    | nil => intro _; simp
    | cons q T ih =>
      intro hT
      rw [List.map_cons, List.sum_cons, map_add,
        ih fun q' hq' ↦ hT q' (List.mem_cons_of_mem _ hq'), List.map_cons, List.sum_cons]
      congr 1
      by_cases h : q.1 = j
      · have hg := hT q List.mem_cons_self
        by_cases h1 : q.2 = 1
        · have : expo q.2 = 0 := by rw [h1, expo_one]
          simp [h, h1, map_smul, aug_mil, expo_one]
        · have : expo q.2 ≠ 0 := fun h0 ↦ h1 (calc
            q.2 = ExtCheck.code (expo q.2) := hg.symm
            _ = ExtCheck.code 0 := by rw [h0]
            _ = 1 := by simp [ExtCheck.code])
          simp [h, h1, map_smul, aug_mil, Ne.symm this]
      · simp [h]
  exact key _ fun q hq ↦ (hc.exists_term hi hq).1

/-- A map out of a free module is determined by the images of the generators: `f z = ∑ⱼ zⱼ • f(eⱼ)`.
-/
theorem hom_apply_sum {n : ℕ} {dg : Fin n → ℤ} {M : GradedModuleCat.{0} MotivicSteenrod.deg}
    (f : free MotivicSteenrod.deg dg ⟶ M) (z : free MotivicSteenrod.deg dg) :
    f.hom z = ∑ j, z j • f.hom (freeGenerator j) := by
  conv_lhs => rw [← (freeHomEquiv M).symm_apply_apply f, freeHomEquiv_symm_apply, freeLift_apply]
  rfl

/-- The cochain differential on a map `f : Cₛ ⟶ 𝔽₂[τ]{t}`: `(d ≫ f)(eᵢ) = ∑ⱼ ucoef s i j • f(eⱼ)`.
-/
theorem Valid.diff_comp_apply (hc : c.Valid) {s : ℕ} (t : ℤ) (i : Fin (c.base.num (s + 1)))
    (f : free MotivicSteenrod.deg (c.base.fam s) ⟶ pointC.shiftObj t) :
    (((hc.diff s ≫ f).hom (freeGenerator i) : pointC.shiftObj t) : Fτ) =
      ∑ j : Fin (c.base.num s),
        c.ucoef s i j • ((f.hom (freeGenerator j) : pointC.shiftObj t) : Fτ) := by
  change (f.hom ((hc.diff s).hom (freeGenerator i)) : pointC.shiftObj t) = _
  rw [show (hc.diff s).hom (freeGenerator i) = c.dgen s i from freeLift_generator _ i,
    hom_apply_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_pointC_shift, aug_dgen hc i.2 j]
  rfl

/-- No term `S = 1` from a generator of `Cₛ₊₁` to a generator of degree `t` of `Cₛ`. -/
def noUnitAt (c : ExtCertificateC) (s t : ℕ) : Bool :=
  (List.range (c.base.degs (s + 1)).length).all fun i ↦ (c.base.terms s i).all fun q ↦
    !(Nat.beq q.2 1 && Nat.beq ((c.base.degs s).getD q.1 0) t)

/-- Without a unit entry into degree `t`, the surviving coefficients into the generators of degree
`t` vanish. -/
theorem ucoef_eq_zero {s t : ℕ} (hnu : c.noUnitAt s t = true) {i j : ℕ}
    (hi : i < c.base.num (s + 1)) (hj : c.base.dgr s j = t) : c.ucoef s i j = 0 := by
  simp only [noUnitAt, List.all_eq_true, List.mem_range] at hnu
  refine List.sum_eq_zero fun a ha ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
  split_ifs with h
  · have := hnu i hi q hq
    obtain ⟨h1, h2⟩ := h
    subst h1
    simp [h2, ExtCertificate.dgr] at this hj
    simp_all
  · rfl

/-- Without a unit entry into degree `t`, every map `Cₛ ⟶ 𝔽₂[τ]{t}` is killed by the differential.
-/
theorem Valid.diff_comp_noUnit (hc : c.Valid) (s t : ℕ) (hnu : c.noUnitAt s t = true)
    (f : free MotivicSteenrod.deg (c.base.fam s) ⟶ pointC.shiftObj (t : ℤ)) :
    hc.diff s ≫ f = 0 := by
  refine free_hom_ext fun i ↦ ?_
  have h0 : (((hc.diff s ≫ f).hom (freeGenerator i) : pointC.shiftObj (t : ℤ)) : Fτ) = 0 := by
    rw [hc.diff_comp_apply _ i f]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : c.base.dgr s j = t
    · rw [ucoef_eq_zero hnu i.2 hj, zero_smul]
    · have hne : c.base.fam s j ≠ (t : ℤ) := by unfold ExtCertificate.fam; exact_mod_cast hj
      have hmem := map_mem f (freeGenerator_mem_free_piece (𝒜 := MotivicSteenrod.deg)
        (d := c.base.fam s) j)
      rw [pointC_shift_piece _ hne] at hmem
      rw [(Submodule.mem_bot _).1 hmem, smul_zero]
  rw [GradedModuleCat.hom_zero]
  exact h0

open MotivicSteenrod in
/-- **`Extˢ⁺¹,ᵗ` is free** when no differential into the generators of degree `t` has a unit entry:
it is the free `𝔽₂[τ]`-module on the generators of degree `t` of `Cₛ₊₁`. -/
noncomputable def extFreeEquiv (hc : c.Valid) {s t : ℕ} (ht : t ≤ c.base.top)
    (h₁ : c.noUnitAt (s + 1) t = true) (h₂ : c.noUnitAt s t = true) :
    ExtC (s + 1) t ≃ₗ[F2τ] ({i : Fin (c.base.num (s + 1)) // c.base.dgr (s + 1) i = t} → F2τ) :=
  (hc.resolution.extSuccEquiv (Y := pointC.shiftObj (t : ℤ)) (t := t) (by exact_mod_cast ht)
    (fun _ ↦ pointC_shift_piece t) (fun _ ↦ deg_eq_bot) s
    (hc.diff_comp_noUnit (s + 1) t h₁) (hc.diff_comp_noUnit s t h₂)).trans
      (homEquivFree c (s + 1) t)

open MotivicSteenrod in
/-- `Ext⁰,ᵗ` is free as well (`Ext⁰,ᵗ = 0` for `t ≠ 0`, and `𝔽₂[τ]` for `t = 0`). -/
noncomputable def extZeroEquiv (hc : c.Valid) {t : ℕ} (ht : t ≤ c.base.top)
    (h : c.noUnitAt 0 t = true) :
    ExtC 0 t ≃ₗ[F2τ] ({i : Fin (c.base.num 0) // c.base.dgr 0 i = t} → F2τ) :=
  (hc.resolution.ext0Equiv (Y := pointC.shiftObj (t : ℤ)) (t := t) (by exact_mod_cast ht)
    (fun _ ↦ pointC_shift_piece t) (fun _ ↦ deg_eq_bot) (hc.diff_comp_noUnit 0 t h)).trans
      (homEquivFree c 0 t)

end ExtCertificateC

/-- The certificate passes the check, by computation in the kernel. -/
theorem motivicCertificate_check : motivicCertificate.check = true := by decide +kernel

/-- The certificate is valid. -/
theorem motivicValid : motivicCertificate.Valid :=
  motivicCertificate.valid_of_check motivicCertificate_check

open MotivicSteenrod ExtCertificateC in
/-- The one unit entry of the certificate: `d e₁ = τ · e₂ + …` from `C₄` to `C₃`, both of degree
`8`. -/
theorem ucoef_three : ∀ j : Fin (motivicCertificate.base.num 3),
    motivicCertificate.ucoef 3 1 j = if j.1 = 2 then τ else 0 := by
  have hterms : motivicCertificate.base.terms 3 1 = [(0, 12), (2, 1), (1, 4)] := by decide
  have he : motivicCertificate.eterm 3 1 (2, 1) = 1 := by decide
  intro j
  simp only [ucoef, hterms, he, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  by_cases h : j.1 = 2
  · simp [h]
  · simp [h, Ne.symm h]

open MotivicSteenrod ExtCertificateC in
/-- **`Ext³,⁸ = 0`**: the class `h₁⁴` of `Ext⁴,⁸` is killed by `τ`, and `Ext³,⁸` would need a free
`τ`-torsion free part. -/
theorem subsingleton_extC_three_eight : Subsingleton (ExtC 3 8) := by
  have hv := motivicValid
  have hmin1 : motivicCertificate.noUnitAt 2 8 = true := by decide
  refine hv.resolution.extOf_subsingleton (Y := pointC.shiftObj ((8 : ℕ) : ℤ)) (t := 8)
    (by decide) (fun _ ↦ pointC_shift_piece 8) (fun _ ↦ deg_eq_bot) 2 ?_
  intro f hf
  have hdeg : ∀ i : Fin (motivicCertificate.base.num 3), motivicCertificate.base.dgr 3 i = 8 →
      i.1 = 2 := by decide
  have hzero : ∀ i : Fin (motivicCertificate.base.num 3), i.1 ≠ 2 →
      ((f.hom (freeGenerator i) : pointC.shiftObj ((8 : ℕ) : ℤ)) : Fτ) = 0 := by
    intro i hi
    have hne : motivicCertificate.base.fam 3 i ≠ ((8 : ℕ) : ℤ) := by
      unfold ExtCertificate.fam
      exact_mod_cast fun h ↦ hi (hdeg i h)
    have hmem := map_mem f (freeGenerator_mem_free_piece (𝒜 := MotivicSteenrod.deg)
      (d := motivicCertificate.base.fam 3) i)
    rw [pointC_shift_piece _ hne] at hmem
    exact (Submodule.mem_bot _).1 hmem ▸ rfl
  have hcoc0 : (((hv.diff 3 ≫ f).hom (freeGenerator (⟨1, by decide⟩ :
      Fin (motivicCertificate.base.num 4))) : pointC.shiftObj ((8 : ℕ) : ℤ)) : Fτ) = 0 := by
    have h3 : hv.diff 3 ≫ f = 0 := hf
    rw [h3]; rfl
  have hcoc := (hv.diff_comp_apply (s := 3) ((8 : ℕ) : ℤ) ⟨1, by decide⟩ f).symm.trans hcoc0
  rw [Finset.sum_eq_single (⟨2, by decide⟩ : Fin (motivicCertificate.base.num 3))] at hcoc
  · rw [ucoef_three] at hcoc
    have hmul : (τ : F2τ) * (show F2τ from (f.hom (freeGenerator (⟨2, by decide⟩ :
        Fin (motivicCertificate.base.num 3))) : pointC.shiftObj ((8 : ℕ) : ℤ))) = 0 := by
      rw [ite_eq_left rfl] at hcoc
      exact hcoc
    have hv0 := (mul_eq_zero.1 hmul).resolve_left Polynomial.X_ne_zero
    have h2 : ((f.hom (freeGenerator (⟨2, by decide⟩ : Fin (motivicCertificate.base.num 3))) :
        pointC.shiftObj ((8 : ℕ) : ℤ)) : Fτ) = 0 := hv0
    refine free_hom_ext fun i ↦ ?_
    rw [GradedModuleCat.hom_zero]
    by_cases hi : i.1 = 2
    · obtain rfl : i = ⟨2, by decide⟩ := Fin.ext hi
      exact h2
    · exact hzero i hi
  · intro j _ hj
    exact (congrArg (_ • ·) (hzero j (fun h ↦ hj (Fin.ext h)))).trans (smul_zero _)
  · intro h; exact absurd (Finset.mem_univ _) h

open MotivicSteenrod ExtCertificateC in
/-- A map `C₃ ⟶ 𝔽₂[τ]{8}` vanishes on every generator other than `e₂`, the only one of degree `8`.
-/
theorem hom_gen_zero_three
    (f : free MotivicSteenrod.deg (motivicCertificate.base.fam 3) ⟶ pointC.shiftObj ((8 : ℕ) : ℤ))
    (i : Fin (motivicCertificate.base.num 3)) (hi : i.1 ≠ 2) :
    ((f.hom (freeGenerator i) : pointC.shiftObj ((8 : ℕ) : ℤ)) : Fτ) = 0 := by
  have hdeg : ∀ i : Fin (motivicCertificate.base.num 3), motivicCertificate.base.dgr 3 i = 8 →
      i.1 = 2 := by decide
  have hne : motivicCertificate.base.fam 3 i ≠ ((8 : ℕ) : ℤ) := by
    unfold ExtCertificate.fam
    exact_mod_cast fun h ↦ hi (hdeg i h)
  have hmem := map_mem f (freeGenerator_mem_free_piece (𝒜 := MotivicSteenrod.deg)
    (d := motivicCertificate.base.fam 3) i)
  rw [pointC_shift_piece _ hne] at hmem
  exact (Submodule.mem_bot _).1 hmem ▸ rfl

open MotivicSteenrod ExtCertificateC in
/-- The cochain differential from `C₃` to `C₄` in degree `8`: `(d ≫ f)(e₁) = τ • f(e₂)`. -/
theorem diff_three_apply
    (f : free MotivicSteenrod.deg (motivicCertificate.base.fam 3) ⟶ pointC.shiftObj ((8 : ℕ) : ℤ)) :
    (((motivicValid.diff 3 ≫ f).hom (freeGenerator (⟨1, by decide⟩ :
      Fin (motivicCertificate.base.num 4))) : pointC.shiftObj ((8 : ℕ) : ℤ)) : Fτ) =
    τ • ((f.hom (freeGenerator (⟨2, by decide⟩ : Fin (motivicCertificate.base.num 3))) :
      pointC.shiftObj ((8 : ℕ) : ℤ)) : Fτ) := by
  refine (motivicValid.diff_comp_apply (s := 3) ((8 : ℕ) : ℤ) ⟨1, by decide⟩ f).trans ?_
  rw [Finset.sum_eq_single (⟨2, by decide⟩ : Fin (motivicCertificate.base.num 3))]
  · rw [ucoef_three, ite_eq_left rfl]
  · intro j _ hj
    exact (congrArg (_ • ·) (hom_gen_zero_three f j (fun h ↦ hj (Fin.ext h)))).trans (smul_zero _)
  · intro h; exact absurd (Finset.mem_univ _) h

open MotivicSteenrod ExtCertificateC in
/-- **`Ext⁴,⁸ ≅ 𝔽₂[τ]/τ`**: the class `h₁⁴`, killed by `τ`. -/
theorem nonempty_extC_four_eight :
    Nonempty (ExtC 4 8 ≃ₗ[F2τ] (F2τ ⧸ (Ideal.span {τ} : Ideal F2τ))) := by
  have hv := motivicValid
  have h4 : motivicCertificate.noUnitAt 4 8 = true := by decide
  have hdeg4 : ∀ i : Fin (motivicCertificate.base.num 4), motivicCertificate.base.dgr 4 i = 8 →
      i.1 = 1 := by decide
  let _inst :
      Unique {i : Fin (motivicCertificate.base.num 4) // motivicCertificate.base.dgr 4 i = 8} :=
    ⟨⟨⟨⟨1, by decide⟩, by decide⟩⟩, fun i ↦ Subtype.ext (Fin.ext (hdeg4 i.1 i.2))⟩
  let E := hv.resolution.extSuccQuot (Y := pointC.shiftObj ((8 : ℕ) : ℤ)) (t := 8)
    (by decide) (fun _ ↦ pointC_shift_piece 8) (fun _ ↦ deg_eq_bot) 3
    (hv.diff_comp_noUnit 4 8 h4)
  let e1 : (free MotivicSteenrod.deg (motivicCertificate.base.fam 4) ⟶
      pointC.shiftObj ((8 : ℕ) : ℤ)) ≃ₗ[F2τ] F2τ :=
    (homEquivFree motivicCertificate 4 8).trans
      (LinearEquiv.funUnique _ F2τ F2τ)
  refine ⟨E.symm.trans (Submodule.Quotient.equiv _ _ e1 ?_)⟩
  have he1 : ∀ h, e1 h = (((h.hom (freeGenerator (⟨1, by decide⟩ :
      Fin (motivicCertificate.base.num 4))) : pointC.shiftObj ((8 : ℕ) : ℤ))) : Fτ) :=
    fun h ↦ rfl
  have hcomp : ∀ g, (Linear.leftComp F2τ (pointC.shiftObj ((8 : ℕ) : ℤ)) (hv.resolution.d 3)) g =
      hv.diff 3 ≫ g := fun g ↦ rfl
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_range, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨((g.hom (freeGenerator (⟨2, by decide⟩ : Fin (motivicCertificate.base.num 3))) :
      pointC.shiftObj ((8 : ℕ) : ℤ)) : Fτ), ?_⟩
    refine Eq.trans ?_ (he1 _).symm
    exact (mul_comm _ _).trans (diff_three_apply g).symm
  · rintro ⟨v, rfl⟩
    let g := (homEquivFree motivicCertificate 3 8).symm (fun _ ↦ v)
    have hg : (((g.hom (freeGenerator (⟨2, by decide⟩ : Fin (motivicCertificate.base.num 3))) :
        pointC.shiftObj ((8 : ℕ) : ℤ))) : Fτ) = v :=
      congrFun ((homEquivFree motivicCertificate 3 8).apply_symm_apply (fun _ ↦ v))
        ⟨⟨2, by decide⟩, by decide⟩
    refine ⟨hv.diff 3 ≫ g, ⟨g, rfl⟩, ?_⟩
    refine (he1 _).trans ?_
    refine (diff_three_apply g).trans ?_
    rw [hg]
    exact mul_comm (τ : F2τ) v

/-- The number of generators of `Cₛ` of degree `t` is the number of occurrences of `t` in the list
of degrees. -/
theorem card_subtype_dgr (c : ExtCertificate) (s t : ℕ) :
    Fintype.card {i : Fin (c.num s) // c.dgr s i = t} = (c.degs s).count t := by
  rw [Fintype.card_subtype, Finset.card_filter, ← sum_getD_eq_count]
  exact Finset.sum_congr rfl fun i _ ↦ rfl

/-- The certificate has no unit entry into degree `t ≤ 8` except at `(3, 8)`. -/
theorem noUnitAt_motivic {s t : ℕ} (ht : t ≤ 8) (h : (s, t) ≠ (3, 8)) :
    motivicCertificate.noUnitAt s t = true := by
  by_cases hs : s < 9
  · have : ∀ s < 9, ∀ t < 9, (s, t) ≠ (3, 8) → motivicCertificate.noUnitAt s t = true := by
      decide +kernel
    exact this s hs t (by omega) h
  · have h1 : motivicCertificate.base.degs (s + 1) = [] :=
      List.length_eq_zero_iff.1 (motivicCertificate.base.num_eq_zero (by
        have : motivicCertificate.base.gens.length = 9 := by decide
        omega))
    simp [ExtCertificateC.noUnitAt, h1]

open MotivicSteenrod in
/-- For `t ≤ 8`, except at `(3, 8)` and `(4, 8)`, `Extˢ,ᵗ` over ℂ is `𝔽₂[τ]ⁿ`, `n` the number of
generators of degree `t` in the resolution. -/
theorem nonempty_extC_equiv (s t : ℕ) (ht : t ≤ 8) (h3 : (s, t) ≠ (3, 8)) (h4 : (s, t) ≠ (4, 8)) :
    Nonempty (ExtC s t ≃ₗ[F2τ] (Fin ((motivicCertificate.base.degs s).count t) → F2τ)) := by
  have hv := motivicValid
  have htop : t ≤ motivicCertificate.base.top := by
    have : motivicCertificate.base.top = 8 := by decide
    omega
  rcases s with _ | s
  · have e := ExtCertificateC.extZeroEquiv hv htop (noUnitAt_motivic ht (by simp))
    exact ⟨e.trans (LinearEquiv.funCongrLeft F2τ F2τ
      (Fintype.equivFinOfCardEq (card_subtype_dgr _ _ _)).symm)⟩
  · have e := ExtCertificateC.extFreeEquiv hv htop
      (noUnitAt_motivic ht (by simpa using h3))
      (noUnitAt_motivic ht (by
        intro h
        apply h4
        simp only [Prod.mk.injEq] at h ⊢
        omega))
    exact ⟨e.trans (LinearEquiv.funCongrLeft F2τ F2τ
      (Fintype.equivFinOfCardEq (card_subtype_dgr _ _ _)).symm)⟩

/-- **`Extˢ,ᵗ` over ℂ for `t ≤ 8` is free, except at `(4, 8)`** (at `(3, 8)` it is zero): no
`τ`-torsion. -/
theorem free_extC (s t : ℕ) (ht : t ≤ 8) (h4 : (s, t) ≠ (4, 8)) : Module.Free F2τ (ExtC s t) := by
  by_cases h3 : (s, t) = (3, 8)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    have := subsingleton_extC_three_eight
    exact Module.Free.of_subsingleton F2τ _
  · obtain ⟨e⟩ := nonempty_extC_equiv s t ht h3 h4
    exact Module.Free.of_equiv e.symm

/-- **The rank of `Extˢ,ᵗ` over ℂ for `t ≤ 8`, except at `(3, 8)` and `(4, 8)`**: the number of
generators of degree `t` in the resolution, which is the classical dimension (at `τ = 1`) there. -/
theorem finrank_extC (s t : ℕ) (ht : t ≤ 8) (h3 : (s, t) ≠ (3, 8)) (h4 : (s, t) ≠ (4, 8)) :
    Module.finrank F2τ (ExtC s t) = (motivicCertificate.base.degs s).count t := by
  obtain ⟨e⟩ := nonempty_extC_equiv s t ht h3 h4
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- The places `(s, t)`, `t ≤ 8`, where `Extˢ,ᵗ` over ℂ is free of rank `1`, other than `(3, 8)` and
`(4, 8)`: the powers of `h₀`, the classes `h₁`, `h₂`, `h₃`, `h₁²`, `h₀h₂`, `h₂²` and, at `(3, 6)`,
`h₁³` (`τ h₁³ = h₀²h₂`). The names are the usual ones for these places; the theorem is about the
groups only. -/
def extCPlaces : List (ℕ × ℕ) :=
  [(0, 0), (1, 1), (1, 2), (1, 4), (1, 8), (2, 2), (2, 4), (2, 5), (2, 8), (3, 3), (3, 6), (4, 4),
    (5, 5), (6, 6), (7, 7), (8, 8)]

/-- **`Extˢ,ᵗ` over the ℂ-motivic Steenrod algebra, `t ≤ 8`, all `s`**: rank `1` at the places of
`extCPlaces` and `0` elsewhere (and free, `free_extC`), except at `(3, 8)` (zero,
`subsingleton_extC_three_eight`) and at `(4, 8)` (`𝔽₂[τ]/τ`, the class `h₁⁴`,
`nonempty_extC_four_eight`). -/
theorem finrank_extC_table (s t : ℕ) (ht : t ≤ 8) (h3 : (s, t) ≠ (3, 8)) (h4 : (s, t) ≠ (4, 8)) :
    Module.finrank F2τ (ExtC s t) = if (s, t) ∈ extCPlaces then 1 else 0 := by
  rw [finrank_extC s t ht h3 h4]
  by_cases hs : s < 9
  · have : ∀ s < 9, ∀ t < 9, (s, t) ≠ (3, 8) → (s, t) ≠ (4, 8) →
        (motivicCertificate.base.degs s).count t = if (s, t) ∈ extCPlaces then 1 else 0 := by
      decide +kernel
    exact this s hs t (by omega) h3 h4
  · have h1 : motivicCertificate.base.degs s = [] :=
      List.length_eq_zero_iff.1 (motivicCertificate.base.num_eq_zero (by
        have : motivicCertificate.base.gens.length = 9 := by decide
        omega))
    have h2 : ∀ p ∈ extCPlaces, p.1 < 9 := by decide
    rw [h1, List.count_nil, ite_eq_right]
    intro h
    exact hs (h2 _ h)

end AtlasOfSpheres
