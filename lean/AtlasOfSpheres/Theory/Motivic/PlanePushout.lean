import AtlasOfSpheres.Theory.Motivic.PlanePoints

/-!
# The plane, glued from the locus `n ≠ 0` and a bundle

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `locSquare_plane`. The chart of `PlanePoints.lean`, the locus `n ≠ 0` of the plane and
the locus `n ≠ 0` of the chart form a square that is a pullback and locally, for the Nisnevich
topology, a pushout. The étale algebra is the one of the eigenvalue `c`, a root of
`c² - c + ω(n,w)`; at the points with `n = 0` it has the root `1`. Every base scheme.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Polynomial
open AtlasOfSpheres.Steinberg

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-! ## The algebra of the eigenvalue -/

/-- The étale algebra of the roots `c` of `c² - c + β` with `c (2c - 1)` invertible. -/
def rootPair {R : Type u} [CommRing R] (β : R) : StandardEtalePair R where
  f := X ^ 2 - X + C β
  monic_f := by monicity!
  g := X * (2 * X - 1)
  cond := ⟨X, 0, 1, by simp; ring⟩

lemma aeval_rootPair_f {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] (β : R) (a : T) :
    aeval a (rootPair β).f = a ^ 2 - a + algebraMap R T β := by
  simp [rootPair]

lemma aeval_rootPair_g {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] (β : R) (a : T) :
    aeval a (rootPair β).g = a * (2 * a - 1) := by
  simp only [rootPair, map_mul, map_sub, aeval_X, map_one, map_ofNat]

lemma rootPair_hom {R T : Type u} [CommRing R] [CommRing T] (β : R) (h : R →+* T)
    (φ : (rootPair β).Ring →+* T) (hφ : φ.comp (algebraMap R _) = h) :
    ∃ c : T, c * (1 - c) = h β ∧ IsUnit (c * (2 * c - 1)) := by
  let := h.toAlgebra
  let ψ : (rootPair β).Ring →ₐ[R] T := { φ with commutes' := fun r ↦ RingHom.congr_fun hφ r }
  obtain ⟨h₁, h₂⟩ := (rootPair β).hasMap_X.map ψ
  rw [aeval_rootPair_f] at h₁
  rw [aeval_rootPair_g] at h₂
  refine ⟨_, ?_, h₂⟩
  change _ = algebraMap R T β
  linear_combination -h₁

lemma rootPair_one {R T : Type u} [CommRing R] [CommRing T] (β : R) (h : R →+* T) (hβ : h β = 0) :
    ∃ φ : (rootPair β).Ring →+* T, φ.comp (algebraMap R _) = h := by
  let := h.toAlgebra
  have k : (rootPair β).HasMap (1 : T) := by
    constructor
    · rw [aeval_rootPair_f, show algebraMap R T β = 0 from hβ]
      ring
    · rw [aeval_rootPair_g]
      norm_num
  exact ⟨((rootPair β).lift 1 k).toRingHom, RingHom.ext fun r ↦
    ((rootPair β).lift 1 k).commutes r⟩

namespace OP2.Symplectic

/-! ## The four presheaves -/

/-- The inclusion of the triples with a stronger condition. -/
def triIncl {c d : ∀ V : SmFtSite S, Tri (Fun V) → Prop} {hc hd} (h : ∀ V y, c V y → d V y) :
    triPts c hc ⟶ triPts d hd where
  app _ := TypeCat.ofHom fun y ↦ ⟨y.1, h _ _ y.2⟩
  naturality _ _ _ := rfl

variable (S)

/-- The points of the plane. -/
def planeP : Pts S := triPts (fun _ y ↦ IsPlane y.1 y.2.1 y.2.2) fun g _ h ↦ h.map (pull g)

/-- The points of the plane with `n ≠ 0`. -/
def planeNP : Pts S := triPts (fun _ y ↦ IsPlane y.1 y.2.1 y.2.2 ∧ y.2.1.Nonzero)
  fun g _ h ↦ ⟨h.1.map (pull g), h.2.map g⟩

/-- The points of the chart. -/
def chartP : Pts S := triPts (fun _ y ↦ IsChart y) fun g _ h ↦ h.map (pull g)

/-- The points of the chart with `n ≠ 0`. -/
def chartNP : Pts S := triPts (fun _ y ↦ IsChart y ∧ y.2.1.Nonzero)
  fun g _ h ↦ ⟨h.1.map (pull g), h.2.map g⟩

/-- The map from the chart to the plane. -/
def chartToPlane : chartP S ⟶ planeP S where
  app _ := TypeCat.ofHom fun y ↦ ⟨y.1.toPlane, y.2.isPlane⟩
  naturality _ _ g := typ_ext fun y ↦ Subtype.ext (Tri.toPlane_map (pull g.unop) y.1)

/-- The map from the chart to the plane, where `n ≠ 0`. -/
def chartToPlaneN : chartNP S ⟶ planeNP S where
  app _ := TypeCat.ofHom fun y ↦ ⟨y.1.toPlane, y.2.1.isPlane, y.2.2⟩
  naturality _ _ g := typ_ext fun y ↦ Subtype.ext (Tri.toPlane_map (pull g.unop) y.1)

/-- The inclusion of the locus `n ≠ 0` in the plane. -/
def planeIncl : planeNP S ⟶ planeP S := triIncl fun _ _ h ↦ h.1

/-- The inclusion of the locus `n ≠ 0` in the chart. -/
def chartIncl : chartNP S ⟶ chartP S := triIncl fun _ _ h ↦ h.1

variable {S}

/-- A point of the plane with an eigenvalue `c` lifts to the chart; `d` is the inverse of
`c (2c - 1)`. -/
lemma exists_chart_of {R : Type u} [CommRing R] {y : Tri R} (h : IsPlane y.1 y.2.1 y.2.2) {c d : R}
    (hc : c * (1 - c) = Vec.form y.2.1 y.2.2) (hd : d * (c * (2 * c - 1)) = 1) :
    ∃ z : Tri R, IsChart z ∧ z.toPlane = y ∧ z.1 = proj y.1 y.2.1 y.2.2 c d := by
  obtain ⟨A, n, w⟩ := y
  have hu : IsUnit (c * (2 * c - 1)) := IsUnit.of_mul_eq_one_right d hd
  let z : Tri R := (proj A n w c d, n, Vec.smul (d * (2 * c - 1)) w)
  have hz : z.c = c := by
    have e : Vec.form n (Vec.smul (d * (2 * c - 1)) w) = d * (2 * c - 1) * Vec.form n w := by
      simp only [Vec.form, Vec.smul]
      ring
    change 1 - Vec.form n (Vec.smul (d * (2 * c - 1)) w) = c
    rw [e, ← hc]
    linear_combination -(1 - c) * hd
  refine ⟨z, ⟨h.isProj_proj hc hd, h.act_proj_n c d, ?_, by rw [hz]; exact hu⟩, ?_, rfl⟩
  · change Biv.act (proj A n w c d) (Vec.smul (d * (2 * c - 1)) w) = _
    rw [act_smul, h.act_proj_w]
    ext <;> simp only [Vec.smul, Vec.zero, mul_zero]
  · refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change ofProj _ _ _ z.c = A
      rw [hz]
      exact h.ofProj_proj hc hd
    · change Vec.smul z.c (Vec.smul (d * (2 * c - 1)) w) = w
      rw [hz]
      ext <;> simp only [Vec.smul]
      · linear_combination w.x1 * hd
      · linear_combination w.x2 * hd
      · linear_combination w.x3 * hd
      · linear_combination w.x4 * hd
      · linear_combination w.x5 * hd
      · linear_combination w.x6 * hd

/-- A point of the plane with an eigenvalue lifts to the chart. -/
lemma exists_chart {R : Type u} [CommRing R] {y : Tri R} (h : IsPlane y.1 y.2.1 y.2.2) {c : R}
    (hc : c * (1 - c) = Vec.form y.2.1 y.2.2) (hu : IsUnit (c * (2 * c - 1))) :
    ∃ z : Tri R, IsChart z ∧ z.toPlane = y := by
  obtain ⟨d, hd⟩ := hu.exists_left_inv
  obtain ⟨z, h₁, h₂, -⟩ := exists_chart_of h hc hd
  exact ⟨z, h₁, h₂⟩

/-- `c (1 - c) = ω(n, w)` on the chart. -/
lemma Tri.c_mul {R : Type u} [CommRing R] (z : Tri R) :
    z.c * (1 - z.c) = Vec.form z.toPlane.2.1 z.toPlane.2.2 := by
  simp only [Tri.toPlane, Tri.c, Vec.form, Vec.smul]
  ring

/-- Two points of the chart with the same image and the same eigenvalue agree. -/
lemma IsChart.ext_of_c {R : Type u} [CommRing R] {z z' : Tri R} (h : IsChart z) (h' : IsChart z')
    (e : z.toPlane = z'.toPlane) (hc : z.c = z'.c) : z = z' := by
  obtain ⟨d, hd⟩ := h.unit.exists_left_inv
  have e₁ := congrArg Prod.fst e
  have e₂ : z.2.1 = z'.2.1 := congrArg (fun t ↦ t.2.1) e
  have e₃ : Vec.smul z.c z.2.2 = Vec.smul z'.c z'.2.2 := congrArg (fun t ↦ t.2.2) e
  have p := h.proj.proj_ofProj h.act_n h.act_w (c := z.c) (d := d) (by rw [Tri.c]; ring) hd
  have p' := h'.proj.proj_ofProj h'.act_n h'.act_w (c := z'.c) (d := d) (by rw [Tri.c]; ring)
    (by rw [← hc]; exact hd)
  refine Prod.ext ?_ (Prod.ext e₂ ?_)
  · change Symplectic.proj z.toPlane.1 z.2.1 (Vec.smul z.c z.2.2) z.c d = z.1 at p
    change Symplectic.proj z'.toPlane.1 z'.2.1 (Vec.smul z'.c z'.2.2) z'.c d = z'.1 at p'
    rw [← p, ← p', e₁, e₂, e₃, hc]
  · have k (x : Vec R) : Vec.smul (d * (2 * z.c - 1)) (Vec.smul z.c x) = x := by
      ext <;> simp only [Vec.smul]
      · linear_combination x.x1 * hd
      · linear_combination x.x2 * hd
      · linear_combination x.x3 * hd
      · linear_combination x.x4 * hd
      · linear_combination x.x5 * hd
      · linear_combination x.x6 * hd
    rw [← k z.2.2, e₃, ← hc, k]

/-! ## The square -/

/-- The value of `ω(n, w)` is zero at a point where `n` is zero. -/
lemma valAt_form_eq_zero {V : SmFtSite S} (n w : Vec (Fun V)) (x : V.scheme)
    (h : ∀ i, x ∉ V.scheme.basicOpen (n.crd i)) : valAt x (Vec.form n w) = 0 := by
  have k (i) : valAt x (n.crd i) = 0 := by
    by_contra hne
    exact h i ((V.scheme.evaluation_ne_zero_iff_mem_basicOpen x trivial _).1 hne)
  rw [map_form]
  have e := fun i ↦ (crd_map (valAt x) n i).trans (k i)
  have e1 : (n.map (valAt x)).x1 = 0 := e 0
  have e2 : (n.map (valAt x)).x2 = 0 := e 1
  have e3 : (n.map (valAt x)).x3 = 0 := e 2
  have e4 : (n.map (valAt x)).x4 = 0 := e 3
  have e5 : (n.map (valAt x)).x5 = 0 := e 4
  have e6 : (n.map (valAt x)).x6 = 0 := e 5
  simp only [Vec.form, e1, e2, e3, e4, e5, e6]
  ring

variable (S) in
/-- *The plane is locally the pushout of the chart and the locus `n ≠ 0`.* -/
theorem locSquare_plane :
    LocSquare (chartIncl S) (chartToPlaneN S) (chartToPlane S) (planeIncl S) where
  w := rfl
  inj_i _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  inj_j _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  pull V b c h := by
    have e : b.1.toPlane = c.1 := congrArg Subtype.val h
    refine ⟨⟨b.1, b.2, ?_⟩, rfl⟩
    have k := c.2.2
    rw [← e] at k
    exact k
  cover V y := by
    let T : Sieve V :=
      { arrows := fun W g ↦ (∃ c, (planeIncl S).app _ c = (planeP S).map g.op y) ∨
          ∃ b, (chartToPlane S).app _ b = (planeP S).map g.op y
        downward_closed := by
          rintro W Z g (⟨c, hc⟩ | ⟨b, hb⟩) h
          · refine .inl ⟨(planeNP S).map h.op c, ?_⟩
            rw [NatTrans.naturality_apply, hc, op_comp, Functor.map_comp_apply]
          · refine .inr ⟨(chartP S).map h.op b, ?_⟩
            rw [NatTrans.naturality_apply, hb, op_comp, Functor.map_comp_apply] }
    refine ⟨T, ?_, fun W g hg ↦ hg⟩
    let β : Fun V := Vec.form y.1.2.1 y.1.2.2
    refine nisCover_of_etale V (rootPair β).Ring y.1.2.1.crd (fun x ↦ ?_) T (fun W g i hi ↦ ?_)
      fun W g φ hφ ↦ ?_
    · by_cases hx : ∃ i, x ∈ V.scheme.basicOpen (y.1.2.1.crd i)
      · exact .inl hx
      · exact .inr (rootPair_one β (valAt x) (valAt_form_eq_zero _ _ x (not_exists.1 hx)))
    · refine .inl ⟨⟨y.1.map (pull g), y.2.map (pull g), Vec.nonzero_of_isUnit i ?_⟩, rfl⟩
      change IsUnit ((y.1.2.1.map (pull g)).crd i)
      rwa [crd_map]
    · obtain ⟨c, hc, hu⟩ := rootPair_hom β (pull g) φ hφ
      obtain ⟨z, hz, e⟩ := exists_chart (y := y.1.map (pull g)) (y.2.map (pull g)) (c := c)
        (hc.trans (map_form _ _ _)) hu
      exact .inr ⟨⟨z, hz⟩, Subtype.ext e⟩
  glue V b b' h := by
    have e : b.1.toPlane = b'.1.toPlane := congrArg Subtype.val h
    have en : b.1.2.1 = b'.1.2.1 := congrArg (fun t ↦ t.2.1) e
    let T : Sieve V :=
      { arrows := fun W g ↦ (chartP S).map g.op b = (chartP S).map g.op b' ∨
          ∃ a, (chartIncl S).app _ a = (chartP S).map g.op b
        downward_closed := by
          rintro W Z g (hc | ⟨a, ha⟩) h
          · refine .inl ?_
            rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hc]
          · refine .inr ⟨(chartNP S).map h.op a, ?_⟩
            rw [NatTrans.naturality_apply, ha, op_comp, Functor.map_comp_apply] }
    refine ⟨T, ?_, fun W g hg ↦ hg⟩
    refine nisCover_of_isUnit (Sum.elim b.1.2.1.crd fun _ : Unit ↦ 1 - b.1.c - b'.1.c)
      (fun x ↦ ?_) T fun W g i hi ↦ ?_
    · by_cases hx : ∃ i, x ∈ V.scheme.basicOpen (b.1.2.1.crd i)
      · obtain ⟨i, hi⟩ := hx
        exact ⟨.inl i, hi⟩
      · refine ⟨.inr (), (V.scheme.evaluation_ne_zero_iff_mem_basicOpen x trivial _).1 ?_⟩
        change valAt x (1 - b.1.c - b'.1.c) ≠ 0
        have k := valAt_form_eq_zero b.1.2.1 b.1.2.2 x (not_exists.1 hx)
        have k' := valAt_form_eq_zero b'.1.2.1 b'.1.2.2 x (by rw [← en]; exact not_exists.1 hx)
        rw [Tri.c, Tri.c, map_sub, map_sub, map_sub, map_sub, map_one, k, k']
        norm_num
    · rcases i with i | _
      · refine .inr ⟨⟨b.1.map (pull g), b.2.map (pull g), Vec.nonzero_of_isUnit i ?_⟩, rfl⟩
        change IsUnit ((b.1.2.1.map (pull g)).crd i)
        rwa [crd_map]
      · refine .inl (Subtype.ext ?_)
        change b.1.map (pull g) = b'.1.map (pull g)
        have e' : (b.1.map (pull g)).toPlane = (b'.1.map (pull g)).toPlane := by
          rw [Tri.toPlane_map, Tri.toPlane_map, e]
        refine (b.2.map (pull g)).ext_of_c (b'.2.map (pull g)) e' ?_
        have hc : b.1.c * (1 - b.1.c) = b'.1.c * (1 - b'.1.c) := by
          rw [Tri.c_mul, Tri.c_mul, e]
        rw [Tri.c_map, Tri.c_map]
        have k := congrArg (pull g) (show (1 - b.1.c - b'.1.c) * (b.1.c - b'.1.c) = 0 by
          linear_combination hc)
        rw [map_mul, map_zero, map_sub _ b.1.c] at k
        exact sub_eq_zero.1 ((IsUnit.mul_right_eq_zero hi).1 k)

end OP2.Symplectic

end AtlasOfSpheres

end
