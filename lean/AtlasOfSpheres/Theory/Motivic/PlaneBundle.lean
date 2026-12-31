import AtlasOfSpheres.Theory.Motivic.PlanePushout

/-!
# The bundle over the quaternionic plane that contains the chart

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The *bundle* has the triples `(e, n, w')` of a projection `e` to a nondegenerate plane and two
vectors orthogonal to it. The chart is the part where `c (2c - 1)` is invertible.

* `locSquare_bundle`: the bundle is locally the pushout of the chart and the locus `n ≠ 0`.
* `isA1Equiv_baseIncl`, `isA1Equiv_sphereIncl`: the zero section of the bundle, and the part
  `w' = 0` of its locus `n ≠ 0`, are A¹-equivalences. They use the general `isA1Equiv_triIncl_of_scale`.
  No hypothesis is needed for these.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

variable {S : Scheme.{u}}

/-- The condition of the bundle. -/
structure IsBundle {R : Type u} [CommRing R] (y : Tri R) : Prop where
  /-- `e` is a projection. -/
  proj : IsProj y.1
  /-- `n` is orthogonal to its plane. -/
  act_n : Biv.act y.1 y.2.1 = Vec.zero
  /-- `w'` is orthogonal to its plane. -/
  act_w : Biv.act y.1 y.2.2 = Vec.zero

lemma IsBundle.map {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) {y : Tri R}
    (h : IsBundle y) : IsBundle (y.map f) where
  proj := h.proj.map f
  act_n := by
    change Biv.act (y.1.map f) (y.2.1.map f) = _
    rw [← map_act, h.act_n, map_vzero]
  act_w := by
    change Biv.act (y.1.map f) (y.2.2.map f) = _
    rw [← map_act, h.act_w, map_vzero]

lemma IsChart.isBundle {R : Type u} [CommRing R] {y : Tri R} (h : IsChart y) : IsBundle y :=
  ⟨h.proj, h.act_n, h.act_w⟩

variable (S)

/-- The points of the bundle. -/
def bundleP : Pts S := triPts (fun _ y ↦ IsBundle y) fun g _ h ↦ h.map (pull g)

/-- The points of the bundle with `n ≠ 0`. -/
def bundleNP : Pts S := triPts (fun _ y ↦ IsBundle y ∧ y.2.1.Nonzero)
  fun g _ h ↦ ⟨h.1.map (pull g), h.2.map g⟩

/-- The inclusion of the locus `n ≠ 0`. -/
def bundleIncl : bundleNP S ⟶ bundleP S := triIncl fun _ _ h ↦ h.1

/-- The inclusion of the chart. -/
def chartToBundle : chartP S ⟶ bundleP S := triIncl fun _ _ h ↦ h.isBundle

/-- The inclusion of the chart, where `n ≠ 0`. -/
def chartToBundleN : chartNP S ⟶ bundleNP S := triIncl fun _ _ h ↦ ⟨h.1.isBundle, h.2⟩

/-- *The bundle is locally the pushout of the chart and the locus `n ≠ 0`.* -/
theorem locSquare_bundle :
    LocSquare (chartIncl S) (chartToBundleN S) (chartToBundle S) (bundleIncl S) where
  w := rfl
  inj_i _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  inj_j _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  pull V b c h := by
    have e : b.1 = c.1 := congrArg Subtype.val h
    exact ⟨⟨b.1, b.2, by rw [e]; exact c.2.2⟩, rfl⟩
  cover V y := by
    let T : Sieve V :=
      { arrows := fun W g ↦ (∃ c, (bundleIncl S).app _ c = (bundleP S).map g.op y) ∨
          ∃ b, (chartToBundle S).app _ b = (bundleP S).map g.op y
        downward_closed := by
          rintro W Z g (⟨c, hc⟩ | ⟨b, hb⟩) h
          · refine .inl ⟨(bundleNP S).map h.op c, ?_⟩
            rw [NatTrans.naturality_apply, hc, op_comp, Functor.map_comp_apply]
          · refine .inr ⟨(chartP S).map h.op b, ?_⟩
            rw [NatTrans.naturality_apply, hb, op_comp, Functor.map_comp_apply] }
    refine ⟨T, ?_, fun W g hg ↦ hg⟩
    refine nisCover_of_isUnit (Sum.elim y.1.2.1.crd fun _ : Unit ↦ y.1.c * (2 * y.1.c - 1))
      (fun x ↦ ?_) T fun W g i hi ↦ ?_
    · by_cases hx : ∃ i, x ∈ V.scheme.basicOpen (y.1.2.1.crd i)
      · obtain ⟨i, hi⟩ := hx
        exact ⟨.inl i, hi⟩
      · refine ⟨.inr (), (V.scheme.evaluation_ne_zero_iff_mem_basicOpen x trivial _).1 ?_⟩
        change valAt x (y.1.c * (2 * y.1.c - 1)) ≠ 0
        have k := valAt_form_eq_zero y.1.2.1 y.1.2.2 x (not_exists.1 hx)
        rw [map_mul, map_sub, map_mul, map_one, map_ofNat, Tri.c, map_sub, map_one, k]
        norm_num
    · rcases i with i | _
      · refine .inl ⟨⟨y.1.map (pull g), y.2.map (pull g), Vec.nonzero_of_isUnit i ?_⟩, rfl⟩
        change IsUnit ((y.1.2.1.map (pull g)).crd i)
        rwa [crd_map]
      · refine .inr ⟨⟨y.1.map (pull g), (y.2.map (pull g)).proj, (y.2.map (pull g)).act_n,
          (y.2.map (pull g)).act_w, ?_⟩, rfl⟩
        have k : IsUnit (pull g (y.1.c * (2 * y.1.c - 1))) := hi
        rwa [map_mul, map_sub, map_mul, map_one, map_ofNat, ← Tri.c_map] at k
  glue V b b' h := by
    have e : b = b' := Subtype.ext (congrArg (fun t ↦ t.1) h)
    exact ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [e])⟩

/-! ## Contractions -/

variable {S}

/-- *Scaling*: let `σ y t` be an operation of the scalars on triples that commutes with base change
and preserves the condition `c`. If `σ y 1 = y`, if `σ y 0` satisfies the stronger condition `d` and
if `σ y 0 = y` for `y` with `d`, then the inclusion of the triples with `d` is an A¹-equivalence. -/
theorem isA1Equiv_triIncl_of_scale {c d : ∀ V : SmFtSite S, Tri (Fun V) → Prop} {hc hd}
    (h : ∀ V y, d V y → c V y) (σ : ∀ {R : Type u} [CommRing R], Tri R → R → Tri R)
    (σ_map : ∀ {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (y : Tri R) (t : R),
      σ (y.map f) (f t) = (σ y t).map f)
    (σ_mem : ∀ V y t, c V y → c V (σ y t)) (σ_one : ∀ {R : Type u} [CommRing R] (y : Tri R),
      σ y 1 = y) (σ_zero : ∀ V y, c V y → d V (σ y 0)) (σ_fix : ∀ V y, d V y → σ y 0 = y) :
    IsA1Equiv (dis.map (triIncl h : triPts d hd ⟶ triPts c hc)) := by
  let r : triPts c hc ⟶ triPts d hd :=
    { app := fun _ ↦ TypeCat.ofHom fun y ↦ ⟨σ y.1 0, σ_zero _ _ y.2⟩
      naturality := fun _ _ g ↦ typ_ext fun y ↦ Subtype.ext (by
        have k := σ_map (pull g.unop) y.1 0
        rw [map_zero] at k
        exact k) }
  let H : timesLine (triPts c hc) ⟶ triPts c hc :=
    { app := fun _ ↦ TypeCat.ofHom fun y ↦ ⟨σ y.1.1 y.2, σ_mem _ _ _ y.1.2⟩
      naturality := fun _ _ g ↦ typ_ext fun y ↦ Subtype.ext (σ_map (pull g.unop) y.1.1 y.2) }
  refine (isA1Equiv_of_lineRetract (triIncl h) r ?_ H ?_ ?_).1
  · exact NatTrans.ext (funext fun V ↦ typ_ext fun y ↦ Subtype.ext (σ_fix _ _ y.2))
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun y ↦ Subtype.ext ?_)
    change σ y.1 ((0 : ℤ) : Fun V.unop) = σ y.1 0
    rw [Int.cast_zero]
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun y ↦ Subtype.ext ?_)
    change σ y.1 ((1 : ℤ) : Fun V.unop) = y.1
    rw [Int.cast_one, σ_one]

lemma smul_one' {R : Type u} [CommRing R] (x : Vec R) : Vec.smul 1 x = x := by
  ext <;> simp only [Vec.smul, one_mul]

lemma smul_zero_left {R : Type u} [CommRing R] (x : Vec R) : Vec.smul 0 x = Vec.zero := by
  ext <;> simp only [Vec.smul, Vec.zero, zero_mul]

lemma smul_vzero {R : Type u} [CommRing R] (t : R) : Vec.smul t (Vec.zero : Vec R) = Vec.zero := by
  ext <;> simp only [Vec.smul, Vec.zero, mul_zero]

variable (S)

/-- The quaternionic plane, as the zero section `n = w' = 0` of the bundle. -/
def baseP : Pts S := triPts (fun _ y ↦ IsBundle y ∧ y.2.1 = Vec.zero ∧ y.2.2 = Vec.zero)
  fun g y h ↦ ⟨h.1.map (pull g), by
    change y.2.1.map (pull g) = _ ∧ y.2.2.map (pull g) = _
    rw [h.2.1, h.2.2, map_vzero]
    exact ⟨rfl, rfl⟩⟩

/-- The pairs of a point of the quaternionic plane and a vector `n ≠ 0` orthogonal to it, as the
part `w' = 0` of the bundle where `n ≠ 0`. -/
def sphereP : Pts S := triPts (fun _ y ↦ (IsBundle y ∧ y.2.1.Nonzero) ∧ y.2.2 = Vec.zero)
  fun g y h ↦ ⟨⟨h.1.1.map (pull g), h.1.2.map g⟩, by
    change y.2.2.map (pull g) = _
    rw [h.2, map_vzero]⟩

/-- The zero section of the bundle. -/
def baseIncl : baseP S ⟶ bundleP S := triIncl fun _ _ h ↦ h.1

/-- The part `w' = 0` of the bundle where `n ≠ 0`. -/
def sphereIncl : sphereP S ⟶ bundleNP S := triIncl fun _ _ h ↦ h.1

/-- *The bundle contracts to the quaternionic plane.* -/
theorem isA1Equiv_baseIncl : IsA1Equiv (dis.map (baseIncl S)) := by
  refine isA1Equiv_triIncl_of_scale _ (fun y t ↦ (y.1, Vec.smul t y.2.1, Vec.smul t y.2.2))
    (fun f y t ↦ ?_) (fun V y t h ↦ ⟨h.proj, ?_, ?_⟩) (fun y ↦ ?_) (fun V y h ↦ ⟨⟨h.proj, ?_, ?_⟩,
      smul_zero_left _, smul_zero_left _⟩) fun V y h ↦ ?_
  · exact Prod.ext rfl (Prod.ext (map_smul' _ _ _).symm (map_smul' _ _ _).symm)
  · exact (act_smul _ _ _).trans (by rw [h.act_n, smul_vzero])
  · exact (act_smul _ _ _).trans (by rw [h.act_w, smul_vzero])
  · exact Prod.ext rfl (Prod.ext (smul_one' _) (smul_one' _))
  · exact (act_smul _ _ _).trans (by rw [h.act_n, smul_vzero])
  · exact (act_smul _ _ _).trans (by rw [h.act_w, smul_vzero])
  · exact Prod.ext rfl (Prod.ext ((smul_zero_left _).trans h.2.1.symm)
      ((smul_zero_left _).trans h.2.2.symm))

/-- *Forgetting `w'` where `n ≠ 0`.* -/
theorem isA1Equiv_sphereIncl : IsA1Equiv (dis.map (sphereIncl S)) := by
  refine isA1Equiv_triIncl_of_scale _ (fun y t ↦ (y.1, y.2.1, Vec.smul t y.2.2))
    (fun f y t ↦ ?_) (fun V y t h ↦ ⟨⟨h.1.proj, h.1.act_n, ?_⟩, h.2⟩) (fun y ↦ ?_)
    (fun V y h ↦ ⟨⟨⟨h.1.proj, h.1.act_n, ?_⟩, h.2⟩, smul_zero_left _⟩) fun V y h ↦ ?_
  · exact Prod.ext rfl (Prod.ext rfl (map_smul' _ _ _).symm)
  · exact (act_smul _ _ _).trans (by rw [h.1.act_w, smul_vzero])
  · exact Prod.ext rfl (Prod.ext rfl (smul_one' _))
  · exact (act_smul _ _ _).trans (by rw [h.1.act_w, smul_vzero])
  · exact Prod.ext rfl (Prod.ext rfl ((smul_zero_left _).trans h.2.symm))

end AtlasOfSpheres.OP2.Symplectic

end
