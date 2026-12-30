import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneSchemes

/-!
# The split Cayley plane as a smooth scheme

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Over a commutative ring `k`:

* `OP2.Coord k`, `OP2.generic`: the algebra of the equations of the points of rank one and trace
  one, and its universal point (`OP2.homCoord`);
* `OP2.chartEquiv`: the points with `d 0` invertible are the points of `𝔸¹⁶` with
  `1 + N y₁ + N y₂` invertible;
* the algebra of the plane is smooth over `k` (`OP2.smooth_coord`), by the three charts.

## Generality

Every commutative base ring.

## References

None was read for this file.
-/

universe u

open TauCeti MvPolynomial

noncomputable section

namespace AtlasOfSpheres.OP2

variable {R T : Type*} [CommRing R] [CommRing T]

/-! ## Coordinates -/

/-- The octonion with the given eight coordinates. -/
def octOf (c : Fin 8 → R) : Octonion R := ⟨c 0, c 1, ![c 2, c 3, c 4], ![c 5, c 6, c 7]⟩

/-- The eight coordinates of an octonion. -/
def octCoords (x : Octonion R) : Fin 8 → R :=
  ![x.a, x.b, x.v 0, x.v 1, x.v 2, x.w 0, x.w 1, x.w 2]

@[simp] lemma octOf_octCoords (x : Octonion R) : octOf (octCoords x) = x := by
  refine Octonion.ext rfl rfl (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> fin_cases i <;> rfl

@[simp] lemma octCoords_octOf (c : Fin 8 → R) : octCoords (octOf c) = c := by
  funext j
  fin_cases j <;> rfl

lemma octCoords_map (f : R →+* T) (x : Octonion R) :
    octCoords (Octonion.map f x) = f ∘ octCoords x := by
  funext j
  fin_cases j <;> rfl

lemma map_octOf (f : R →+* T) (c : Fin 8 → R) : Octonion.map f (octOf c) = octOf (f ∘ c) := by
  rw [← octOf_octCoords (Octonion.map f (octOf c)), octCoords_map, octCoords_octOf]

/-- The indices of the 27 coordinates of the Albert algebra. -/
abbrev AlbertIdx : Type := Fin 3 ⊕ (Fin 3 × Fin 8)

/-- The element of the Albert algebra with the given coordinates. -/
def ptOf (c : AlbertIdx → R) : AlbertAlgebra R :=
  ⟨fun i ↦ c (.inl i), fun i ↦ octOf fun j ↦ c (.inr (i, j))⟩

/-- The coordinates of an element of the Albert algebra. -/
def coords (A : AlbertAlgebra R) : AlbertIdx → R :=
  Sum.elim A.diag fun p ↦ octCoords (A.offDiag p.1) p.2

@[simp] lemma ptOf_coords (A : AlbertAlgebra R) : ptOf (coords A) = A :=
  AlbertAlgebra.ext rfl (funext fun i ↦ octOf_octCoords (A.offDiag i))

lemma map_ptOf (f : R →+* T) (c : AlbertIdx → R) : OP2.map f (ptOf c) = ptOf (f ∘ c) :=
  AlbertAlgebra.ext rfl (funext fun i ↦ map_octOf f _)

/-! ## The equations -/

/-- The indices of the equations of the plane. -/
abbrev EqnIdx : Type := Unit ⊕ Fin 3 ⊕ (Fin 3 × Fin 8)

/-- The equations of the points of rank one and trace one. -/
def eqns (A : AlbertAlgebra R) : EqnIdx → R
  | .inl _ => A.diag 0 + A.diag 1 + A.diag 2 - 1
  | .inr (.inl i) => A.diag (i + 1) * A.diag (i + 2) - Octonion.norm (A.offDiag i)
  | .inr (.inr (i, j)) =>
      octCoords (Octonion.conj (A.offDiag (i + 1) * A.offDiag (i + 2))) j -
        A.diag i * octCoords (A.offDiag i) j

lemma octCoords_smul (r : R) (x : Octonion R) (j : Fin 8) :
    octCoords (r • x) j = r * octCoords x j := by
  fin_cases j <;> rfl

lemma isRankOne_iff_eqns (A : AlbertAlgebra R) : IsRankOne A ↔ ∀ e, eqns A e = 0 := by
  constructor
  · intro h
    rintro (_ | i | ⟨i, j⟩)
    · exact sub_eq_zero.2 h.trace
    · exact sub_eq_zero.2 (h.diag i)
    · refine sub_eq_zero.2 ?_
      rw [h.off i, octCoords_smul]
  · intro h
    refine ⟨sub_eq_zero.1 (h (.inl ())), fun i ↦ sub_eq_zero.1 (h (.inr (.inl i))), fun i ↦ ?_⟩
    have e : octCoords (Octonion.conj (A.offDiag (i + 1) * A.offDiag (i + 2))) =
        octCoords (A.diag i • A.offDiag i) := funext fun j ↦ by
      rw [octCoords_smul]
      exact sub_eq_zero.1 (h (.inr (.inr (i, j))))
    simpa using congrArg octOf e

lemma eqns_map (f : R →+* T) (A : AlbertAlgebra R) (e : EqnIdx) :
    eqns (OP2.map f A) e = f (eqns A e) := by
  rcases e with _ | i | ⟨i, j⟩
  · simp [eqns, map_add, map_sub]
  · simp [eqns, norm_map, map_sub, map_mul]
  · have h : Octonion.conj (Octonion.map f (A.offDiag (i + 1)) *
        Octonion.map f (A.offDiag (i + 2))) =
        Octonion.map f (Octonion.conj (A.offDiag (i + 1) * A.offDiag (i + 2))) := by
      rw [← map_mul (Octonion.map f), conj_map]
    change octCoords (Octonion.conj (Octonion.map f (A.offDiag (i + 1)) *
        Octonion.map f (A.offDiag (i + 2)))) j -
      f (A.diag i) * octCoords (Octonion.map f (A.offDiag i)) j = f (_ - _)
    rw [h, octCoords_map, octCoords_map, f.map_sub, f.map_mul (A.diag i)]
    rfl

/-! ## The algebra of the plane -/

variable (k : Type u) [CommRing k]

/-- The element of the Albert algebra with indeterminate coordinates. -/
def indet : AlbertAlgebra (MvPolynomial AlbertIdx k) := ptOf X

/-- The ideal of the equations. -/
def eqnIdeal : Ideal (MvPolynomial AlbertIdx k) := Ideal.span (Set.range (eqns (indet k)))

/-- The algebra of the split Cayley plane. -/
abbrev Coord : Type u := MvPolynomial AlbertIdx k ⧸ eqnIdeal k

/-- The universal point of the plane. -/
def generic : AlbertAlgebra (Coord k) := OP2.map (Ideal.Quotient.mk (eqnIdeal k)) (indet k)

lemma isRankOne_generic : IsRankOne (generic k) := by
  refine (isRankOne_iff_eqns _).2 fun e ↦ ?_
  rw [generic, eqns_map]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨e, rfl⟩)

variable {k}

/-- The map of polynomials given by the coordinates of a point. -/
def evalPt [Algebra k R] (A : AlbertAlgebra R) : MvPolynomial AlbertIdx k →ₐ[k] R :=
  aeval (coords A)

lemma map_evalPt_indet [Algebra k R] (A : AlbertAlgebra R) :
    OP2.map (evalPt (k := k) A).toRingHom (indet k) = A := by
  rw [indet, map_ptOf]
  conv_rhs => rw [← ptOf_coords A]
  exact congrArg ptOf (funext fun i ↦ aeval_X _ _)

/-- *The points of the plane are the maps of its algebra.* -/
def homCoord [Algebra k R] : (Coord k →ₐ[k] R) ≃ {A : AlbertAlgebra R // IsRankOne A} where
  toFun f := ⟨OP2.map f.toRingHom (generic k), (isRankOne_generic k).map _⟩
  invFun A := Ideal.Quotient.liftₐ (eqnIdeal k) (evalPt A.1) (by
    intro a ha
    refine (Ideal.span_le (I := RingHom.ker (evalPt (k := k) A.1).toRingHom)).2 ?_ ha
    rintro _ ⟨e, rfl⟩
    change (evalPt (k := k) A.1).toRingHom (eqns (indet k) e) = 0
    rw [← eqns_map, map_evalPt_indet]
    exact (isRankOne_iff_eqns _).1 A.2 e)
  left_inv f := by
    refine Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext fun i ↦ ?_)
    change aeval (coords (OP2.map f.toRingHom (generic k))) (X i) =
      f (Ideal.Quotient.mk _ (X i))
    rw [aeval_X]
    have : OP2.map f.toRingHom (generic k) =
        ptOf fun i ↦ f (Ideal.Quotient.mk (eqnIdeal k) (X i)) := by
      rw [generic, indet, map_ptOf, map_ptOf]
      rfl
    rw [this]
    rcases i with i | ⟨i, j⟩
    · rfl
    · exact congrFun (octCoords_octOf _) j
  right_inv A := by
    refine Subtype.ext ?_
    refine Eq.trans ?_ (map_evalPt_indet (k := k) A.1)
    exact AlbertAlgebra.ext rfl (funext fun i ↦ rfl)

lemma map_homCoord [Algebra k R] [Algebra k T] (g : R →ₐ[k] T) (f : Coord k →ₐ[k] R) :
    (homCoord (g.comp f)).1 = OP2.map g.toRingHom (homCoord f).1 := by
  refine AlbertAlgebra.ext rfl (funext fun i ↦ ?_)
  exact rfl

/-! ## The charts, and smoothness -/

lemma map_chart (f : R →+* T) (y₁ y₂ : Octonion R) (t : R) :
    OP2.map f (chart y₁ y₂ t) = chart (Octonion.map f y₁) (Octonion.map f y₂) (f t) := by
  refine AlbertAlgebra.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · fin_cases i
    · rfl
    · change f (t * Octonion.norm y₂) = f t * Octonion.norm (Octonion.map f y₂)
      rw [norm_map, f.map_mul]
    · change f (t * Octonion.norm y₁) = f t * Octonion.norm (Octonion.map f y₁)
      rw [norm_map, f.map_mul]
  · fin_cases i
    · change Octonion.map f (t • Octonion.conj (y₁ * y₂)) =
        f t • Octonion.conj (Octonion.map f y₁ * Octonion.map f y₂)
      have h : Octonion.conj (Octonion.map f y₁ * Octonion.map f y₂) =
          Octonion.map f (Octonion.conj (y₁ * y₂)) := by
        rw [← _root_.map_mul (Octonion.map f), conj_map]
      rw [h]
      exact Octonion.map_smul f _ _
    · exact Octonion.map_smul f _ _
    · exact Octonion.map_smul f _ _

variable (k)

/-- The coordinate ring of `𝔸¹⁶`. -/
abbrev ChartPoly : Type u := MvPolynomial (Fin 2 × Fin 8) k

/-- The octonion with indeterminate coordinates, the first or the second. -/
def chartY (i : Fin 2) : Octonion (ChartPoly k) := octOf fun j ↦ X (i, j)

/-- The function `1 + N y₁ + N y₂` on `𝔸¹⁶`. -/
def chartFun : ChartPoly k := 1 + Octonion.norm (chartY k 0) + Octonion.norm (chartY k 1)

/-- The coordinate ring of the chart. -/
abbrev ChartRing : Type u := Localization.Away (chartFun k)

/-- The universal point of the chart, as a point of the plane. -/
def chartPoint : AlbertAlgebra (ChartRing k) :=
  chart (Octonion.map (algebraMap (ChartPoly k) (ChartRing k)) (chartY k 0))
    (Octonion.map (algebraMap (ChartPoly k) (ChartRing k)) (chartY k 1))
    (IsLocalization.Away.invSelf (chartFun k))

lemma invSelf_mul_chart :
    IsLocalization.Away.invSelf (S := ChartRing k) (chartFun k) *
      (1 + Octonion.norm (Octonion.map (algebraMap (ChartPoly k) (ChartRing k)) (chartY k 0)) +
        Octonion.norm (Octonion.map (algebraMap (ChartPoly k) (ChartRing k)) (chartY k 1))) = 1 := by
  rw [norm_map, norm_map, ← (algebraMap (ChartPoly k) (ChartRing k)).map_one, ← map_add,
    ← map_add, mul_comm]
  exact (IsLocalization.Away.mul_invSelf (S := ChartRing k) (chartFun k)).trans (map_one _).symm

/-- The open of the plane where `d 0` is invertible, as a ring. -/
abbrev PlaneRing₀ : Type u := Localization.Away ((generic k).diag 0)

/-- The map from the algebra of the plane to the chart. -/
def toChartCoord : Coord k →ₐ[k] ChartRing k :=
  (homCoord (R := ChartRing k)).symm ⟨chartPoint k, isRankOne_chart (invSelf_mul_chart k)⟩

lemma map_toChartCoord_generic : OP2.map (toChartCoord k).toRingHom (generic k) = chartPoint k :=
  congrArg Subtype.val ((homCoord (R := ChartRing k)).apply_symm_apply
    ⟨chartPoint k, isRankOne_chart (invSelf_mul_chart k)⟩)

lemma isUnit_toChartCoord_diag : IsUnit (toChartCoord k ((generic k).diag 0)) := by
  have h : toChartCoord k ((generic k).diag 0) = IsLocalization.Away.invSelf (chartFun k) :=
    congrArg (fun A : AlbertAlgebra (ChartRing k) ↦ A.diag 0) (map_toChartCoord_generic k)
  rw [h]
  exact IsUnit.of_mul_eq_one _ (invSelf_mul_chart k)

/-- The map from the open `d 0 ≠ 0` to the chart. -/
def toChart : PlaneRing₀ k →ₐ[k] ChartRing k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers ((generic k).diag 0)) (f := toChartCoord k)
    (fun y ↦ by
      obtain ⟨n, hn⟩ := y.2
      change IsUnit (toChartCoord k y.1)
      rw [← hn, map_pow]
      exact (isUnit_toChartCoord_diag k).pow n)

lemma toChart_algebraMap (a : Coord k) :
    toChart k (algebraMap (Coord k) (PlaneRing₀ k) a) = toChartCoord k a :=
  IsLocalization.lift_eq _ a

/-- The universal point over the open `d 0 ≠ 0`. -/
def point₀ : AlbertAlgebra (PlaneRing₀ k) :=
  OP2.map (algebraMap (Coord k) (PlaneRing₀ k)) (generic k)

/-- The inverse of `d 0`. -/
def inv₀ : PlaneRing₀ k := IsLocalization.Away.invSelf ((generic k).diag 0)

lemma inv₀_mul : inv₀ k * (point₀ k).diag 0 = 1 := by
  rw [mul_comm]
  exact IsLocalization.Away.mul_invSelf _

lemma point₀_chart :
    point₀ k = chart (inv₀ k • (point₀ k).offDiag 1) (inv₀ k • (point₀ k).offDiag 2)
      ((point₀ k).diag 0) ∧
    (point₀ k).diag 0 * (1 + Octonion.norm (inv₀ k • (point₀ k).offDiag 1) +
      Octonion.norm (inv₀ k • (point₀ k).offDiag 2)) = 1 :=
  chart_surj (A := point₀ k) ((isRankOne_generic k).map _) (inv₀ k) (inv₀_mul k)

/-- The coordinates of the chart over the open `d 0 ≠ 0`. -/
def chartCoords : ChartPoly k →ₐ[k] PlaneRing₀ k :=
  aeval fun p ↦ octCoords (inv₀ k • (point₀ k).offDiag p.1.succ) p.2

lemma map_chartCoords_chartY (i : Fin 2) :
    Octonion.map (chartCoords k).toRingHom (chartY k i) = inv₀ k • (point₀ k).offDiag i.succ := by
  rw [chartY, map_octOf, ← octOf_octCoords (inv₀ k • (point₀ k).offDiag i.succ)]
  exact congrArg octOf (funext fun j ↦ aeval_X _ _)

lemma chartCoords_chartFun_mul : chartCoords k (chartFun k) * (point₀ k).diag 0 = 1 := by
  have h : chartCoords k (chartFun k) = 1 +
      Octonion.norm (inv₀ k • (point₀ k).offDiag 1) +
      Octonion.norm (inv₀ k • (point₀ k).offDiag 2) := by
    rw [chartFun, map_add, map_add, map_one]
    refine congrArg₂ (· + ·) (congrArg (1 + ·) ?_) ?_
    · exact (norm_map (chartCoords k).toRingHom (chartY k 0)).symm.trans
        (congrArg Octonion.norm (map_chartCoords_chartY k 0))
    · exact (norm_map (chartCoords k).toRingHom (chartY k 1)).symm.trans
        (congrArg Octonion.norm (map_chartCoords_chartY k 1))
  rw [h, mul_comm]
  exact (point₀_chart k).2

/-- The map from the chart to the open `d 0 ≠ 0`. -/
def ofChart : ChartRing k →ₐ[k] PlaneRing₀ k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (chartFun k)) (f := chartCoords k)
    (fun y ↦ by
      obtain ⟨n, hn⟩ := y.2
      change IsUnit (chartCoords k y.1)
      rw [← hn, map_pow]
      exact (IsUnit.of_mul_eq_one _ (chartCoords_chartFun_mul k)).pow n)

lemma ofChart_algebraMap (a : ChartPoly k) :
    ofChart k (algebraMap (ChartPoly k) (ChartRing k) a) = chartCoords k a :=
  IsLocalization.lift_eq _ a

lemma ofChart_invSelf :
    ofChart k (IsLocalization.Away.invSelf (chartFun k)) = (point₀ k).diag 0 := by
  have h := congrArg (ofChart k) (IsLocalization.Away.mul_invSelf (S := ChartRing k) (chartFun k))
  rw [map_mul, map_one, ofChart_algebraMap] at h
  exact left_inv_eq_right_inv (a := chartCoords k (chartFun k))
    (by rw [mul_comm]; exact h) (chartCoords_chartFun_mul k)

lemma map_ofChart_chartPoint : OP2.map (ofChart k).toRingHom (chartPoint k) = point₀ k := by
  have hY (i : Fin 2) : Octonion.map (ofChart k).toRingHom
      (Octonion.map (algebraMap (ChartPoly k) (ChartRing k)) (chartY k i)) =
      inv₀ k • (point₀ k).offDiag i.succ := by
    refine Eq.trans ?_ (map_chartCoords_chartY k i)
    exact Octonion.ext (ofChart_algebraMap k _) (ofChart_algebraMap k _)
      (funext fun _ ↦ ofChart_algebraMap k _) (funext fun _ ↦ ofChart_algebraMap k _)
  rw [chartPoint, map_chart, hY, hY]
  exact (congrArg (chart _ _) (ofChart_invSelf k)).trans (point₀_chart k).1.symm

lemma ofChart_comp_toChart : (ofChart k).comp (toChart k) = AlgHom.id k (PlaneRing₀ k) := by
  have h : ((ofChart k).comp (toChartCoord k)) =
      IsScalarTower.toAlgHom k (Coord k) (PlaneRing₀ k) := by
    apply (homCoord (R := PlaneRing₀ k)).injective
    refine Subtype.ext ?_
    rw [map_homCoord]
    exact (congrArg (OP2.map (ofChart k).toRingHom) (map_toChartCoord_generic k)).trans
      (map_ofChart_chartPoint k)
  refine IsLocalization.algHom_ext (Submonoid.powers ((generic k).diag 0))
    (AlgHom.ext fun a ↦ ?_)
  change ofChart k (toChart k (algebraMap _ _ a)) = algebraMap _ _ a
  rw [toChart_algebraMap]
  exact AlgHom.congr_fun h a

lemma toChart_comp_ofChart : (toChart k).comp (ofChart k) = AlgHom.id k (ChartRing k) := by
  refine IsLocalization.algHom_ext (Submonoid.powers (chartFun k))
    (MvPolynomial.algHom_ext fun p ↦ ?_)
  change toChart k (ofChart k (algebraMap _ _ (X p))) = algebraMap _ _ (X p)
  rw [ofChart_algebraMap]
  have hp : OP2.map (toChart k).toRingHom (point₀ k) = chartPoint k := by
    refine Eq.trans ?_ (map_toChartCoord_generic k)
    exact AlbertAlgebra.ext (funext fun _ ↦ toChart_algebraMap k _)
      (funext fun _ ↦ Octonion.ext (toChart_algebraMap k _) (toChart_algebraMap k _)
        (funext fun _ ↦ toChart_algebraMap k _) (funext fun _ ↦ toChart_algebraMap k _))
  have hd : toChart k ((point₀ k).diag 0) = IsLocalization.Away.invSelf (chartFun k) :=
    congrArg (fun A : AlbertAlgebra (ChartRing k) ↦ A.diag 0) hp
  have ht : toChart k (inv₀ k) * IsLocalization.Away.invSelf (S := ChartRing k) (chartFun k) = 1 := by
    rw [← hd, ← map_mul, inv₀_mul, map_one]
  have hoff (i : Fin 2) : Octonion.map (toChart k).toRingHom
      (inv₀ k • (point₀ k).offDiag i.succ) =
      Octonion.map (algebraMap (ChartPoly k) (ChartRing k)) (chartY k i) := by
    refine (Octonion.map_smul (toChart k).toRingHom _ _).trans ?_
    have e : Octonion.map (toChart k).toRingHom ((point₀ k).offDiag i.succ) =
        IsLocalization.Away.invSelf (S := ChartRing k) (chartFun k) •
          Octonion.map (algebraMap (ChartPoly k) (ChartRing k)) (chartY k i) := by
      have := congrArg (fun A : AlbertAlgebra (ChartRing k) ↦ A.offDiag i.succ) hp
      refine this.trans ?_
      fin_cases i <;> rfl
    rw [e, smul_smul]
    exact (congrArg (· • _) ht).trans (one_smul _ _)
  have := congrArg (fun x ↦ octCoords x p.2) (hoff p.1)
  simp only [octCoords_map, chartY, octCoords_octOf] at this
  rw [chartCoords, aeval_X]
  exact this

/-- *The open `d 0 ≠ 0` of the plane is the chart.* -/
def chartAlgEquiv : PlaneRing₀ k ≃ₐ[k] ChartRing k :=
  AlgEquiv.ofAlgHom (toChart k) (ofChart k) (toChart_comp_ofChart k) (ofChart_comp_toChart k)

instance smooth_chartRing : Algebra.Smooth k (ChartRing k) := by
  have : Algebra.Smooth k (ChartPoly k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth (ChartPoly k) (ChartRing k) :=
    Algebra.Smooth.of_isLocalization_Away (chartFun k)
  exact Algebra.Smooth.comp k (ChartPoly k) (ChartRing k)

instance smooth_planeRing₀ : Algebra.Smooth k (PlaneRing₀ k) :=
  Algebra.Smooth.of_equiv (chartAlgEquiv k).symm

/-- The cyclic permutation, on the algebra of the plane. -/
def rotHom : Coord k →ₐ[k] Coord k :=
  (homCoord (R := Coord k)).symm ⟨rot (generic k), (isRankOne_generic k).rot⟩

lemma map_rotHom_generic : OP2.map (rotHom k).toRingHom (generic k) = rot (generic k) :=
  congrArg Subtype.val ((homCoord (R := Coord k)).apply_symm_apply
    ⟨rot (generic k), (isRankOne_generic k).rot⟩)

lemma rotHom_diag (i : Fin 3) : rotHom k ((generic k).diag i) = (generic k).diag (i + 2) :=
  congrArg (fun A : AlbertAlgebra (Coord k) ↦ A.diag i) (map_rotHom_generic k)

lemma rotHom_rotHom_rotHom (a : Coord k) : rotHom k (rotHom k (rotHom k a)) = a := by
  have h : (rotHom k).comp ((rotHom k).comp (rotHom k)) = AlgHom.id k (Coord k) := by
    apply (homCoord (R := Coord k)).injective
    refine Subtype.ext ?_
    rw [map_homCoord, map_homCoord]
    have e : (homCoord (rotHom k)).1 = rot (generic k) := map_rotHom_generic k
    rw [e, map_rot, map_rot, map_rotHom_generic]
    have e' : (homCoord (AlgHom.id k (Coord k))).1 = generic k :=
      AlbertAlgebra.ext rfl (funext fun _ ↦ rfl)
    rw [map_rot, map_rotHom_generic, e', rot_rot_rot]
  exact AlgHom.congr_fun h a

/-- The cyclic permutation is an automorphism of the algebra of the plane. -/
def rotEquiv : Coord k ≃ₐ[k] Coord k :=
  AlgEquiv.ofAlgHom (rotHom k) ((rotHom k).comp (rotHom k))
    (AlgHom.ext (rotHom_rotHom_rotHom k)) (AlgHom.ext (rotHom_rotHom_rotHom k))

/-- The open `d (i + 2) ≠ 0` is smooth if the open `d i ≠ 0` is. -/
lemma smooth_away_rot (i : Fin 3)
    (h : Algebra.Smooth k (Localization.Away ((generic k).diag i))) :
    Algebra.Smooth k (Localization.Away ((generic k).diag (i + 2))) := by
  have e : Localization.Away ((generic k).diag i) ≃ₐ[k]
      Localization.Away ((generic k).diag (i + 2)) :=
    IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers ((generic k).diag i))
      (T := Submonoid.powers ((generic k).diag (i + 2)))
      (Localization.Away ((generic k).diag i)) (Localization.Away ((generic k).diag (i + 2)))
      (rotEquiv k) (by
        refine (Submonoid.map_powers _ _).trans ?_
        exact congrArg Submonoid.powers (rotHom_diag k i))
  exact Algebra.Smooth.of_equiv e

/-- *The split Cayley plane is smooth.* -/
instance smooth_coord : Algebra.Smooth k (Coord k) := by
  have h (i : Fin 3) : Algebra.Smooth k (Localization.Away ((generic k).diag i)) := by
    have h0 : Algebra.Smooth k (Localization.Away ((generic k).diag 0)) := smooth_planeRing₀ k
    have h2 := smooth_away_rot k 0 h0
    have h1 := smooth_away_rot k _ h2
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.propertyIsLocal.ofLocalizationSpanTarget _
    {(generic k).diag 0, (generic k).diag 1, (generic k).diag 2}
    (span_diag_eq_top (isRankOne_generic k)) ?_
  rintro ⟨r, hr⟩
  have key (i : Fin 3) : ((algebraMap (Coord k) (Localization.Away ((generic k).diag i))).comp
      (algebraMap k (Coord k))).Smooth := by
    rw [← IsScalarTower.algebraMap_eq]
    exact RingHom.smooth_algebraMap.2 (h i)
  rcases hr with rfl | rfl | rfl
  · exact key 0
  · exact key 1
  · exact key 2

end AtlasOfSpheres.OP2

end
