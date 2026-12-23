import AtlasOfSpheres.Theory.Steenrod.MotivicResolution
import AtlasOfSpheres.Theory.Steenrod.SteenrodExt

/-!
# Ext over the ℂ-motivic Steenrod algebra from a checked certificate

`ExtC s t` is `Ext^{s,t}(𝔽₂[τ], 𝔽₂[τ])` over the ℂ-motivic Steenrod algebra, an `𝔽₂[τ]`-module.

The resolution of `MotivicResolution.lean` is not minimal: the differentials of the complex
`Hom(Cₛ, Y)` have entries that are powers of `τ`, and they do not vanish into `Y = 𝔽₂[τ]{t}`. So
`TruncatedResolution.extEquiv`, which needs all differentials to vanish, does not apply, and we use
the description of `Ext` as the cohomology of this complex (`extOf`, `extOf_eq_zero_iff`,
`extOf_surjective`), which holds degree by degree.

When the generators cancel in pairs, with coefficient `τ` (`ExtCertificateC.pairCheck`, a finite
check), this cohomology is read off the pairs, in every degree at once: a copy of `𝔽₂[τ]` for each
generator in no pair, a copy of `𝔽₂[τ]/τ` for each target, and nothing for a source
(`ExtCertificateC.Valid.nonempty_ext_equiv`).
-/

namespace AtlasOfSpheres

open CategoryTheory TauCeti TauCeti.GradedModuleCat Abelian DualSteenrod ExtCheck

/-- The category of graded modules over the motivic Steenrod algebra has `Ext` groups, since it has
enough projectives. -/
noncomputable instance : HasExt.{0} (GradedModuleCat.{0} MotivicSteenrod.deg) :=
  hasExt_of_enoughProjectives _

/-! ### Complexes in which the generators cancel in pairs -/

section Pairs

variable {R : Type} [CommRing R] (a : R) {A B C : Type}

/-- The map `Rᴬ → Rᴮ` which on the coordinate `b` is `a` times the coordinate `p b`, or zero. -/
def pairMap (p : B → Option A) : (A → R) →ₗ[R] (B → R) where
  toFun f b := (p b).elim 0 fun x ↦ a * f x
  map_add' f g := by funext b; cases h : p b <;> simp [h, mul_add]
  map_smul' r f := by funext b; cases h : p b <;> simp [h, mul_left_comm]

theorem pairMap_apply (p : B → Option A) (f : A → R) (b : B) :
    pairMap a p f b = (p b).elim 0 fun x ↦ a * f x := rfl

/-- The cohomology of `Rᴬ → Rᴮ → Rᶜ` for two maps that pair coordinates: free on the coordinates in
no pair, and `R/a` for each coordinate that is a target. -/
theorem exists_pairMap_cohomology (ha : ∀ x : R, a * x = 0 → x = 0) (p : B → Option A)
    (q : C → Option B) (hp : ∀ b b' x, p b = some x → p b' = some x → b = b')
    (hpq : ∀ c b, q c = some b → p b = none) :
    ∃ φ : LinearMap.ker (pairMap a q) →ₗ[R]
        ({b // p b = none ∧ ∀ c, q c ≠ some b} → R) ×
          ({b // p b ≠ none} → R ⧸ (Ideal.span {a} : Ideal R)),
      Function.Surjective φ ∧ ∀ x, φ x = 0 ↔ ∃ g, pairMap a p g = x.1 := by
  classical
  have hker (f : B → R) : f ∈ LinearMap.ker (pairMap a q) ↔ ∀ c b, q c = some b → f b = 0 := by
    rw [LinearMap.mem_ker]
    constructor
    · intro h c b hc
      have := congrFun h c
      rw [pairMap_apply, hc] at this
      exact ha _ this
    · intro h
      funext c
      rw [pairMap_apply]
      cases hc : q c with
      | none => rfl
      | some b => simp [h c b hc]
  refine ⟨((LinearMap.funLeft R R Subtype.val).prod
    (((Ideal.span {a} : Ideal R).mkQ.compLeft _).comp (LinearMap.funLeft R R Subtype.val))).comp
      (LinearMap.ker (pairMap a q)).subtype, ?_, ?_⟩
  · rintro ⟨g, h⟩
    choose h' hh' using fun b ↦ Submodule.mkQ_surjective (Ideal.span {a} : Ideal R) (h b)
    refine ⟨⟨fun b ↦ if hb : p b ≠ none then h' ⟨b, hb⟩ else
      if hb' : p b = none ∧ ∀ c, q c ≠ some b then g ⟨b, hb'⟩ else 0, (hker _).2 ?_⟩, ?_⟩
    · intro c b hc
      have h1 := hpq c b hc
      have h2 : ¬ (p b = none ∧ ∀ c, q c ≠ some b) := fun h ↦ h.2 c hc
      simp only [h1, ne_eq, not_true_eq_false, dite_false]
      exact dite_eq_right fun h ↦ h.2 c hc
    · refine Prod.ext (funext fun b ↦ ?_) (funext fun b ↦ ?_)
      · change (if hb : p b.1 ≠ none then _ else _) = _
        rw [dite_eq_right (not_not.2 b.2.1), dite_eq_left b.2]
      · change (Ideal.span {a} : Ideal R).mkQ (if hb : p b.1 ≠ none then _ else _) = _
        rw [dite_eq_left b.2]
        exact hh' b
  · rintro ⟨f, hf⟩
    have hf' := (hker f).1 hf
    constructor
    · intro h
      have h1 : ∀ b, p b = none → f b = 0 := fun b hb ↦ by
        by_cases hq : ∀ c, q c ≠ some b
        · exact congrFun (congrArg Prod.fst h) ⟨b, hb, hq⟩
        · push Not at hq
          obtain ⟨c, hc⟩ := hq
          exact hf' c b hc
      have h2 : ∀ b, p b ≠ none → ∃ x, a * x = f b := fun b hb ↦ by
        have h3 : (Ideal.span {a} : Ideal R).mkQ (f b) = 0 :=
          congrFun (congrArg Prod.snd h) ⟨b, hb⟩
        obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h3)
        exact ⟨x, hx.symm⟩
      choose x hx using h2
      refine ⟨fun y ↦ if hy : ∃ b, p b = some y then
        x hy.choose (by rw [hy.choose_spec]; exact Option.some_ne_none _) else 0, ?_⟩
      funext b
      rw [pairMap_apply]
      cases hb : p b with
      | none => exact (h1 b hb).symm
      | some y =>
        have hy : ∃ b, p b = some y := ⟨b, hb⟩
        have e : hy.choose = b := hp _ _ y hy.choose_spec hb
        change a * (if hy : ∃ b, p b = some y then _ else _) = f b
        rw [dite_eq_left hy, hx, e]
    · rintro ⟨g, hg⟩
      change pairMap a p g = f at hg
      subst hg
      refine Prod.ext (funext fun b ↦ ?_) (funext fun b ↦ ?_)
      · change pairMap a p g b.1 = 0
        rw [pairMap_apply, b.2.1]; rfl
      · change (Ideal.span {a} : Ideal R).mkQ (pairMap a p g b.1) = 0
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 b.2
        rw [pairMap_apply, hy]
        exact (Submodule.Quotient.mk_eq_zero _).2
          (Ideal.mem_span_singleton.2 (Dvd.intro _ rfl))

end Pairs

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

/-- **`Ext⁰(M, Y)`**, when the first differential vanishes into `Y`. -/
noncomputable def ext0Equiv (hmin : ∀ f : free 𝒜 (R.deg 0) ⟶ Y, R.d 0 ≫ f = 0) :
    Ext.{0} M Y 0 ≃ₗ[k] (free 𝒜 (R.deg 0) ⟶ Y) :=
  ((Ext.linearEquiv₀ (R := k)).trans ((R.extend h𝒜).augmentationLinearEquiv
    (fun f ↦ (R.D_comp_iff ht hY 0 f).2 (hmin _)))).trans (R.homEquiv ht hY 0)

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

include ht hY h𝒜 in
/-- `Extˢ⁺¹(M, Y)` is any quotient of the cocycles `Cₛ₊₁ ⟶ Y` by the coboundaries. -/
theorem nonempty_ext_equiv_of_surjective (s : ℕ) {Q : Type} [AddCommGroup Q] [Module k Q]
    (φ : LinearMap.ker (Linear.leftComp k Y (R.d (s + 1))) →ₗ[k] Q) (hφ : Function.Surjective φ)
    (hker : ∀ f, φ f = 0 ↔ ∃ g : free 𝒜 (R.deg s) ⟶ Y, R.d s ≫ g = f.1) :
    Nonempty (Ext.{0} M Y (s + 1) ≃ₗ[k] Q) := by
  let ψ : LinearMap.ker (Linear.leftComp k Y (R.d (s + 1))) →ₗ[k] Ext.{0} M Y (s + 1) :=
    { toFun := fun f ↦ R.extOf ht hY h𝒜 s f.1 f.2
      map_add' := fun f g ↦ R.extOf_add ht hY h𝒜 s f.1 g.1 f.2 g.2 (f + g).2
      map_smul' := fun a f ↦ R.extOf_smul ht hY h𝒜 s a f.1 f.2 (a • f).2 }
  have hψ : Function.Surjective ψ := fun α ↦ by
    obtain ⟨f, hf, rfl⟩ := R.extOf_surjective ht hY h𝒜 s α
    exact ⟨⟨f, hf⟩, rfl⟩
  have e : LinearMap.ker ψ = LinearMap.ker φ := by
    ext f
    rw [LinearMap.mem_ker, LinearMap.mem_ker, hker]
    exact R.extOf_eq_zero_iff ht hY h𝒜 s f.1 f.2
  exact ⟨((ψ.quotKerEquivOfSurjective hψ).symm.trans (Submodule.quotEquivOfEq _ _ e)).trans
    (φ.quotKerEquivOfSurjective hφ)⟩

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
/-- `Ext⁰,ᵗ` is free (`Ext⁰,ᵗ = 0` for `t ≠ 0`, and `𝔽₂[τ]` for `t = 0`). -/
noncomputable def extZeroEquiv (hc : c.Valid) {t : ℕ} (ht : t ≤ c.base.top)
    (h : c.noUnitAt 0 t = true) :
    ExtC 0 t ≃ₗ[F2τ] ({i : Fin (c.base.num 0) // c.base.dgr 0 i = t} → F2τ) :=
  (hc.resolution.ext0Equiv (Y := pointC.shiftObj (t : ℤ)) (t := t) (by exact_mod_cast ht)
    (fun _ ↦ pointC_shift_piece t) (fun _ ↦ deg_eq_bot) (hc.diff_comp_noUnit 0 t h)).trans
      (homEquivFree c 0 t)

/-! ### The generators cancel in pairs -/

/-- The terms `S = 1` of `d eᵢ`: the generator and the power of `τ`. -/
def units (c : ExtCertificateC) (s i : ℕ) : List (ℕ × ℕ) :=
  (c.base.terms s i).filterMap fun q ↦ if q.2 = 1 then some (q.1, c.eterm s i q) else none

theorem ucoef_eq_units (s i j : ℕ) :
    c.ucoef s i j = ((c.units s i).map fun u ↦ if u.1 = j then τ ^ u.2 else 0).sum := by
  unfold ucoef units
  induction c.base.terms s i with
  | nil => rfl
  | cons q T ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : q.2 = 1
    · simp [h]
    · simp [h]

/-- The generators cancel in pairs: `d eᵢ` has at most one term `S = 1`, it is `τ eⱼ` with `eⱼ` of
the same degree, no other `d eᵢ'` has it, and `d eⱼ` has no term `S = 1`. -/
def pairCheck (c : ExtCertificateC) : Bool :=
  (List.range c.base.gens.length).all fun s ↦ (List.range (c.base.num (s + 1))).all fun i ↦
    match c.units s i with
    | [] => true
    | [u] => decide (u.2 = 1 ∧ u.1 < c.base.num s ∧ c.base.dgr s u.1 = c.base.dgr (s + 1) i ∧
        s ≠ 0 ∧ c.units (s - 1) u.1 = []) &&
        (List.range (c.base.num (s + 1))).all fun i' ↦ decide (c.units s i' = [u] → i' = i)
    | _ => false

theorem units_of_pairCheck (h : c.pairCheck = true) (s i : ℕ) (hi : i < c.base.num (s + 1)) :
    c.units s i = [] ∨ ∃ j, c.units s i = [(j, 1)] ∧ j < c.base.num s ∧
      c.base.dgr s j = c.base.dgr (s + 1) i ∧ s ≠ 0 ∧ c.units (s - 1) j = [] ∧
      ∀ i' < c.base.num (s + 1), c.units s i' = [(j, 1)] → i' = i := by
  have hs : s < c.base.gens.length := by
    by_contra hs
    have := c.base.num_eq_zero (s := s + 1) (by omega)
    omega
  simp only [pairCheck, List.all_eq_true, List.mem_range] at h
  have h1 := h s hs i hi
  rcases hu : c.units s i with _ | ⟨u, _ | ⟨v, T⟩⟩
  · exact Or.inl rfl
  · rw [hu] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
    obtain ⟨⟨h2, h3, h4, h5, h6⟩, h7⟩ := h1
    obtain ⟨j, e⟩ := u
    obtain rfl : e = 1 := h2
    exact Or.inr ⟨j, rfl, h3, h4, h5, h6, h7⟩
  · rw [hu] at h1
    exact absurd h1 (by simp)

/-- The generators of degree `t` of `Cₛ`. -/
abbrev Gens (c : ExtCertificateC) (s t : ℕ) : Type :=
  {i : Fin (c.base.num s) // c.base.dgr s i = t}

/-- The partner of a generator of `Cₛ₊₁` in `Cₛ`, if it has one. -/
def partner (c : ExtCertificateC) (s t : ℕ) (i : c.Gens (s + 1) t) : Option (c.Gens s t) :=
  match c.units s i.1 with
  | [] => none
  | u :: _ => if h : ∃ h : u.1 < c.base.num s, c.base.dgr s (⟨u.1, h⟩ : Fin _) = t then
      some ⟨⟨u.1, h.1⟩, h.2⟩ else none

theorem partner_eq_some (h : c.pairCheck = true) {s t : ℕ} (i : c.Gens (s + 1) t)
    (j : c.Gens s t) : c.partner s t i = some j ↔ c.units s i.1 = [(j.1.1, 1)] := by
  unfold partner
  rcases units_of_pairCheck h s i.1 i.1.2 with hu | ⟨j', hu, h1, h2, -⟩
  · simp [hu]
  · have h3 : ∃ h : j' < c.base.num s, c.base.dgr s (⟨j', h⟩ : Fin _) = t := ⟨h1, h2.trans i.2⟩
    rw [hu]
    simp only [dite_eq_left h3, Option.some.injEq, List.cons.injEq, Prod.mk.injEq, and_true]
    exact ⟨fun e ↦ e ▸ rfl, fun e ↦ Subtype.ext (Fin.ext e)⟩

theorem partner_eq_none (h : c.pairCheck = true) {s t : ℕ} (i : c.Gens (s + 1) t) :
    c.partner s t i = none ↔ c.units s i.1 = [] := by
  unfold partner
  rcases units_of_pairCheck h s i.1 i.1.2 with hu | ⟨j', hu, h1, h2, -⟩
  · simp [hu]
  · have h3 : ∃ h : j' < c.base.num s, c.base.dgr s (⟨j', h⟩ : Fin _) = t := ⟨h1, h2.trans i.2⟩
    rw [hu]
    simp only [dite_eq_left h3, reduceCtorEq]

/-- The differential of `Hom(C, 𝔽₂[τ]{t})` pairs the generators. -/
theorem Valid.homEquivFree_diff (hc : c.Valid) (h : c.pairCheck = true) (s t : ℕ)
    (f : free MotivicSteenrod.deg (c.base.fam s) ⟶ pointC.shiftObj (t : ℤ)) :
    homEquivFree c (s + 1) t (hc.diff s ≫ f) =
      pairMap τ (c.partner s t) (homEquivFree c s t f) := by
  funext i
  refine (hc.diff_comp_apply (t : ℤ) i.1 f).trans ?_
  rw [pairMap_apply]
  cases hp : c.partner s t i with
  | none =>
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ucoef_eq_units, (partner_eq_none h i).1 hp]
    exact zero_smul _ _
  | some j =>
    have hu := (partner_eq_some h i j).1 hp
    refine (Finset.sum_eq_single j.1 (fun j' _ hj' ↦ ?_) (by simp)).trans ?_
    · rw [ucoef_eq_units, hu]
      have : j.1.1 ≠ j'.1 := fun e ↦ hj' (Fin.ext e.symm)
      simp [this]
    · rw [ucoef_eq_units, hu]
      simp
      rfl

/-- The generators of `Cₛ₊₁` of degree `t` in no pair. -/
abbrev FreeGens (c : ExtCertificateC) (s t : ℕ) : Type :=
  {i : c.Gens (s + 1) t // c.partner s t i = none ∧ ∀ l, c.partner (s + 1) t l ≠ some i}

/-- The generators of `Cₛ₊₁` of degree `t` whose `τ`-multiple is a coboundary. -/
abbrev TorsionGens (c : ExtCertificateC) (s t : ℕ) : Type :=
  {i : c.Gens (s + 1) t // c.partner s t i ≠ none}

/-- **`Extˢ⁺¹,ᵗ` from the pairs**: a copy of `𝔽₂[τ]` for each generator in no pair, and a copy of
`𝔽₂[τ]/τ` for each generator whose `τ`-multiple is a coboundary. -/
theorem Valid.nonempty_ext_equiv (hc : c.Valid) (h : c.pairCheck = true) {s t : ℕ}
    (ht : t ≤ c.base.top) :
    Nonempty (ExtC (s + 1) t ≃ₗ[F2τ]
      (c.FreeGens s t → F2τ) × (c.TorsionGens s t → F2τ ⧸ (Ideal.span {τ} : Ideal F2τ))) := by
  obtain ⟨φ, hφ, hker⟩ := exists_pairMap_cohomology (τ : F2τ)
    (fun x hx ↦ (mul_eq_zero.1 hx).resolve_left Polynomial.X_ne_zero)
    (c.partner s t) (c.partner (s + 1) t)
    (fun b b' x hb hb' ↦ by
      have h1 := (partner_eq_some h b x).1 hb
      have h2 := (partner_eq_some h b' x).1 hb'
      rcases units_of_pairCheck h s b.1 b.1.2 with hu | ⟨j, hu, -, -, -, -, h3⟩
      · simp [hu] at h1
      · rw [h1] at hu
        exact (Subtype.ext (Fin.ext (h3 b'.1 b'.1.2 (h2.trans hu)))).symm)
    (fun l b hl ↦ by
      have h1 := (partner_eq_some h l b).1 hl
      rcases units_of_pairCheck h (s + 1) l.1 l.1.2 with hu | ⟨j, hu, -, -, -, h3, -⟩
      · simp [hu] at h1
      · rw [h1] at hu
        simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hu
        rw [partner_eq_none h, hu]
        exact h3)
  let e := homEquivFree c (s + 1) t
  have hmem (f : LinearMap.ker (Linear.leftComp F2τ (pointC.shiftObj (t : ℤ))
      (hc.diff (s + 1)))) :
      e f.1 ∈ LinearMap.ker (pairMap (τ : F2τ) (c.partner (s + 1) t)) := by
    rw [LinearMap.mem_ker]
    refine (hc.homEquivFree_diff h (s + 1) t f.1).symm.trans ?_
    have h0 : hc.diff (s + 1) ≫ f.1 = 0 := f.2
    rw [h0, map_zero]
  let Φ : LinearMap.ker (Linear.leftComp F2τ (pointC.shiftObj (t : ℤ)) (hc.diff (s + 1))) →ₗ[F2τ]
      (c.FreeGens s t → F2τ) × (c.TorsionGens s t → F2τ ⧸ (Ideal.span {τ} : Ideal F2τ)) :=
    φ.comp ((e.toLinearMap.comp (Submodule.subtype _)).codRestrict _ hmem)
  refine hc.resolution.nonempty_ext_equiv_of_surjective (Y := pointC.shiftObj (t : ℤ)) (t := t)
    (by exact_mod_cast ht) (fun _ ↦ pointC_shift_piece t) (fun _ ↦ deg_eq_bot) s
    Φ ?_ ?_
  · intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := hφ y
    refine ⟨⟨e.symm x, ?_⟩, congrArg φ (Subtype.ext (e.apply_symm_apply x))⟩
    refine (homEquivFree c (s + 2) t).injective (Eq.trans ?_ (map_zero _).symm)
    refine (hc.homEquivFree_diff h (s + 1) t (e.symm x)).trans ?_
    rw [show homEquivFree c (s + 1) t (e.symm x) = x from e.apply_symm_apply x]
    exact hx
  · intro f
    refine (hker _).trans ⟨?_, ?_⟩
    · rintro ⟨g, hg⟩
      refine ⟨(homEquivFree c s t).symm g, e.injective ?_⟩
      refine (hc.homEquivFree_diff h s t _).trans ?_
      rw [LinearEquiv.apply_symm_apply]
      exact hg
    · rintro ⟨g, hg⟩
      refine ⟨homEquivFree c s t g, ?_⟩
      exact (hc.homEquivFree_diff h s t g).symm.trans (congrArg e hg)

end ExtCertificateC

end AtlasOfSpheres
