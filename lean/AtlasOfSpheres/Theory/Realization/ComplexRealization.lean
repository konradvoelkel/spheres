import AtlasOfSpheres.Theory.Realization.GmPoints
import AtlasOfSpheres.Theory.Realization.SphereRealization

/-!
# The loop of complex units and the circle

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The complex points of `𝔾ₘ` are `ℂˣ`, and `z ↦ z/|z|` retracts them onto the unit circle. Over `ℝ`
complex conjugation acts, and on the circle it is the sign representation in one coordinate: the
circle is `S^σ`. This file builds the data that the realizations over `ℂ` and over `ℝ` need for
the `𝔾ₘ`-suspension: a loop in `ℂˣ` around the circle and the retraction onto the circle.

## Main definitions

* `circUnit : S^σ ⟶ ℂˣ` and `unitCirc : ℂˣ ⟶ S^σ`, `z ↦ z/|z|`, a retraction
  (`unitCirc_circUnit`), turning conjugation into the action of `C₂` (`conj_circUnit`,
  `unitCirc_conj`).
* `unitLoop`: the loop of complex units around the circle, TauCeti's cube map `I ⟶ S^σ` read in
  `ℂˣ`.
* `complexGmLoop`, `c2GmLoop`: the loop in the complex points of `𝔾ₘ` over `ℂ` and over `ℝ`;
  `complexGmSphere`, `c2GmSphere`: the map to the circle, compatible with the loop and the action.

## Generality

The circle is the representation sphere `S^σ = RepSphere 0 1`, its first coordinate the sign
coordinate; nothing else about the realizations is used here.

## References

None read for this file: the computations with complex units are elementary.
-/

open TauCeti TauCeti.SchemePointTopology AlgebraicGeometry unitInterval
open scoped PointTopology


noncomputable section

namespace AtlasOfSpheres

/-! ### The circle in `ℂˣ` -/

/-- The sign coordinate of a point of the circle `S^σ`. -/
def circX (x : RepSphere 0 1) : ℝ := (RepSphere.toSphere x : RepSpace 0 1) (Sum.inl 0)

/-- The trivial coordinate of a point of the circle `S^σ`. -/
def circY (x : RepSphere 0 1) : ℝ := (RepSphere.toSphere x : RepSpace 0 1) (Sum.inr 0)

/-- The two coordinates of a point of the circle `S^σ` satisfy `x² + y² = 1`. -/
lemma circ_sq (x : RepSphere 0 1) : circX x ^ 2 + circY x ^ 2 = 1 := by
  have h := RepSphere.sum_sq_eq_one x
  rwa [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at h

/-- A point of the circle `S^σ` is determined by its two coordinates. -/
lemma circ_ext {x y : RepSphere 0 1} (h₁ : circX x = circX y) (h₂ : circY x = circY y) :
    x = y := by
  ext i
  rcases i with ⟨i, hi⟩ | ⟨i, hi⟩ <;> obtain rfl : i = 0 := by omega
  exacts [h₁, h₂]

/-- The sign coordinate is continuous. -/
lemma continuous_circX : Continuous circX := by
  have h : Continuous fun x : RepSphere 0 1 ↦ (RepSphere.toSphere x : RepSpace 0 1) :=
    continuous_subtypeVal.comp RepSphere.homeomorphSphere.continuous
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl 0)).continuous.comp h

/-- The trivial coordinate is continuous. -/
lemma continuous_circY : Continuous circY := by
  have h : Continuous fun x : RepSphere 0 1 ↦ (RepSphere.toSphere x : RepSpace 0 1) :=
    continuous_subtypeVal.comp RepSphere.homeomorphSphere.continuous
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr 0)).continuous.comp h

/-- The generator of `C₂` negates the sign coordinate. -/
lemma circX_neg (x : RepSphere 0 1) : circX ((-1 : C₂) • x) = -circX x := by
  simp [circX, RepSphere.toSphere_smul, signRep]

/-- The generator of `C₂` fixes the trivial coordinate. -/
lemma circY_neg (x : RepSphere 0 1) : circY ((-1 : C₂) • x) = circY x := by
  simp [circY, RepSphere.toSphere_smul, signRep]

/-- The base point of `S^σ` has sign coordinate `0`. -/
lemma circX_pt : circX (RepSphere.pt 0 1) = 0 := by simp [circX, RepSphere.pt]

/-- The base point of `S^σ` has trivial coordinate `1`. -/
lemma circY_pt : circY (RepSphere.pt 0 1) = 1 := by simp [circY, RepSphere.pt]

/-- The complex number `y - ix` of the point `(x, y)` of the circle `S^σ`, the first coordinate
being the sign coordinate. -/
def circVal (x : RepSphere 0 1) : ℂ := circY x - circX x * Complex.I

/-- The real part of `circVal x` is the trivial coordinate. -/
lemma circVal_re (x : RepSphere 0 1) : (circVal x).re = circY x := by simp [circVal]

/-- The imaginary part of `circVal x` is minus the sign coordinate. -/
lemma circVal_im (x : RepSphere 0 1) : (circVal x).im = -circX x := by simp [circVal]

/-- `circVal x` has norm `1`. -/
lemma norm_circVal (x : RepSphere 0 1) : ‖circVal x‖ = 1 := by
  have h := Complex.sq_norm (circVal x)
  rw [Complex.normSq_apply, circVal_re, circVal_im] at h
  have h' := circ_sq x
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- The points of `S^σ` as complex units. -/
def circUnit : C(RepSphere 0 1, ℂˣ) where
  toFun x := Units.mk0 (circVal x) fun h ↦ by simpa [h] using norm_circVal x
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.2 (by
    have := continuous_circX
    have := continuous_circY
    change Continuous fun x ↦ (circY x - circX x * Complex.I : ℂ)
    fun_prop)

/-- The complex number of `circUnit x` is `circVal x`. -/
lemma circUnit_val (x : RepSphere 0 1) : (circUnit x : ℂ) = circVal x := rfl

/-- The point `z/|z|` of the circle `S^σ` for a complex unit `z`. -/
def unitCirc : C(ℂˣ, RepSphere 0 1) where
  toFun z := RepSphere.toSphere.symm ⟨WithLp.toLp 2 (Sum.elim (fun _ ↦ -((z : ℂ).im / ‖(z : ℂ)‖))
    fun _ ↦ (z : ℂ).re / ‖(z : ℂ)‖), by
      have h : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 z.ne_zero
      have h' := Complex.sq_norm (z : ℂ)
      rw [Complex.normSq_apply] at h'
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one,
        Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Sum.elim_inl, Sum.elim_inr, Real.norm_eq_abs, sq_abs]
      field_simp
      linarith⟩
  continuous_toFun := by
    refine RepSphere.homeomorphSphere.symm.continuous.comp (Continuous.subtype_mk ?_ _)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    have h : Continuous fun z : ℂˣ ↦ (z : ℂ) := Units.continuous_val
    have h₀ (z : ℂˣ) : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.2 z.ne_zero
    rcases i with i | i
    · exact ((Complex.continuous_im.comp h).div h.norm h₀).neg
    · exact (Complex.continuous_re.comp h).div h.norm h₀

/-- The sign coordinate of `z/|z|` is `-Im z/|z|`. -/
lemma circX_unitCirc (z : ℂˣ) : circX (unitCirc z) = -((z : ℂ).im / ‖(z : ℂ)‖) := rfl

/-- The trivial coordinate of `z/|z|` is `Re z/|z|`. -/
lemma circY_unitCirc (z : ℂˣ) : circY (unitCirc z) = (z : ℂ).re / ‖(z : ℂ)‖ := rfl

/-- `z ↦ z/|z|` is a left inverse of `circUnit`. -/
lemma unitCirc_circUnit (x : RepSphere 0 1) : unitCirc (circUnit x) = x := by
  apply circ_ext
  · rw [circX_unitCirc, circUnit_val, norm_circVal, circVal_im, div_one, neg_neg]
  · rw [circY_unitCirc, circUnit_val, norm_circVal, circVal_re, div_one]

/-- The base point of `S^σ` is the unit `1`. -/
lemma circUnit_pt : circUnit (RepSphere.pt 0 1) = 1 :=
  Units.ext (by simp [circUnit_val, circVal, circX_pt, circY_pt])

/-- The unit `1` goes to the base point of `S^σ`. -/
lemma unitCirc_one : unitCirc 1 = RepSphere.pt 0 1 := by
  rw [← circUnit_pt, unitCirc_circUnit]

/-- **Complex conjugation is the action of `C₂` on the circle**: `conj (circUnit x) = circUnit
(-x)`. -/
lemma conj_circUnit (x : RepSphere 0 1) :
    (starRingEnd ℂ) (circUnit x : ℂ) = (circUnit ((-1 : C₂) • x) : ℂ) := by
  rw [circUnit_val, circUnit_val, circVal, circVal, circX_neg, circY_neg]
  simp

/-- `z ↦ z/|z|` turns complex conjugation into the action of `C₂` on `S^σ`. -/
lemma unitCirc_conj (z w : ℂˣ) (h : (w : ℂ) = (starRingEnd ℂ) (z : ℂ)) :
    unitCirc w = (-1 : C₂) • unitCirc z := by
  apply circ_ext
  · rw [circX_neg, circX_unitCirc, circX_unitCirc, h, Complex.norm_conj, Complex.conj_im, neg_div]
  · rw [circY_neg, circY_unitCirc, circY_unitCirc, h, Complex.norm_conj, Complex.conj_re]

/-! ### The loops in the complex points of `𝔾ₘ` -/

/-- The loop of complex units around the circle: TauCeti's cube map `I ⟶ S^σ`, read in `ℂˣ`. -/
def unitLoop : C(I, ℂˣ) := circUnit.comp ((repCube 1).comp ⟨fun t _ ↦ t, by fun_prop⟩)

/-- The loop of complex units at `t` is the unit of the point `t` of the cube map `I ⟶ S^σ`. -/
lemma unitLoop_apply (t : I) : unitLoop t = circUnit (repCube 1 fun _ ↦ t) := rfl

/-- The loop of complex units starts at `1`. -/
lemma unitLoop_zero : unitLoop 0 = 1 := by
  rw [unitLoop_apply, repCube_boundary 1 _ ⟨0, Or.inl rfl⟩, circUnit_pt]

/-- The loop of complex units ends at `1`. -/
lemma unitLoop_one : unitLoop 1 = 1 := by
  rw [unitLoop_apply, repCube_boundary 1 _ ⟨0, Or.inr rfl⟩, circUnit_pt]

/-- The loop in the complex points of `𝔾ₘ` over `ℂ`. -/
def complexGmLoop : complexRealization.GmLoop false :=
  gmLoopOfUnits _ false unitLoop unitLoop_zero unitLoop_one fun _ ↦ rfl

/-- The loop in the complex points of `𝔾ₘ` over `ℝ`; complex conjugation reverses it. -/
def c2GmLoop : c2Realization.GmLoop true :=
  gmLoopOfUnits _ true unitLoop unitLoop_zero unitLoop_one fun t ↦
    (conj_circUnit _).trans (congrArg (fun y ↦ (circUnit y : ℂ)) (repCube_symm 1 fun _ ↦ t).symm)

/-- The map `z ↦ z/|z|` from the complex points of `𝔾ₘ` over `ℂ` to the circle. -/
def complexGmSphere : Realization.GmSphere complexGmLoop false where
  g := unitCirc.comp ⟨gmHomeo (k := ℂ) (K := ℂ), gmHomeo.continuous⟩
  g_one := (congrArg unitCirc (gmCoord.apply_symm_apply 1)).trans unitCirc_one
  g_act z := congrArg (fun z ↦ unitCirc (gmCoord z))
    (gmCoord.injective (Units.ext (gmCoord_conjPt (.refl ℂ ℂ) z)))
  g_loop _ := (congrArg unitCirc (gmCoord.apply_symm_apply _)).trans (unitCirc_circUnit _)

/-- The map `z ↦ z/|z|` from the complex points of `𝔾ₘ` over `ℝ` to the circle `S^σ`. -/
def c2GmSphere : Realization.GmSphere c2GmLoop true where
  g := unitCirc.comp ⟨gmHomeo (k := ℝ) (K := ℂ), gmHomeo.continuous⟩
  g_one := (congrArg unitCirc (gmCoord.apply_symm_apply 1)).trans unitCirc_one
  g_act z := unitCirc_conj _ _ (gmCoord_conjPt .complex z)
  g_loop _ := (congrArg unitCirc (gmCoord.apply_symm_apply _)).trans (unitCirc_circUnit _)

end AtlasOfSpheres

end
