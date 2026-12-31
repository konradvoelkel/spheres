import AtlasOfSpheres.Theory.Motivic.QuaternionicJoin
import AtlasOfSpheres.Theory.Motivic.PlanePole

/-!
# The octonionic line in the plane

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`linePart S` is the part of the plane with `A e₁ = A e₂ = 0` and `n`, `w` in `H`. Its points are the
points `((a₃₄, …, a₅₆), n, w)` of the split affine quadric of dimension eight,
`a₃₄ + a₅₆ = 1` and `a₃₄ a₅₆ - a₃₅ a₄₆ + a₃₆ a₄₅ = ω(n, w)`.

Main results: `chart_line_iff`, the chart carries the triples `(e, n, w')` with `e e₁ = e e₂ = 0`
and `n`, `w'` in `H` onto this part; `isA1Equiv_nMapLine`, from the hypothesis `NisnevichLocal S`:
over the part `n ≠ 0` of the line, `n` is an A¹-equivalence to `H ∖ 0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

/-- The conditions of the line, on triples. -/
structure OnLine (y : Tri R) : Prop where
  /-- `A` kills the first basis vector. -/
  h₁ : Biv.act y.1 e₁ = Vec.zero
  /-- `A` kills the second basis vector. -/
  h₂ : Biv.act y.1 e₂ = Vec.zero
  /-- `n` lies in `H`. -/
  hn : y.2.1.inK = Vec.zero
  /-- `w` lies in `H`. -/
  hw : y.2.2.inK = Vec.zero

lemma OnLine.map (f : R →+* T) {y : Tri R} (h : OnLine y) : OnLine (y.map f) where
  h₁ := by
    change Biv.act (y.1.map f) e₁ = _
    rw [← map_e₁ f, ← map_act, h.h₁, map_vzero]
  h₂ := by
    change Biv.act (y.1.map f) e₂ = _
    rw [← map_e₂ f, ← map_act, h.h₂, map_vzero]
  hn := by
    change (y.2.1.map f).inK = _
    rw [← map_inK, h.hn, map_vzero]
  hw := by
    change (y.2.2.map f).inK = _
    rw [← map_inK, h.hw, map_vzero]

lemma eq_inH {n : Vec R} (h : n.inK = Vec.zero) : n = ⟨n.x1, n.x2, 0, 0, 0, 0⟩ := by
  simp only [Vec.inK, Vec.zero, Vec.ext_iff] at h
  exact Vec.ext rfl rfl h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2

lemma act_ofProj_e₁ (e : Biv R) (n w : Vec R) (hn : n.inK = Vec.zero) (hw : w.inK = Vec.zero) :
    Biv.act (ofProj e n w (1 - Vec.form n w)) e₁ =
      Vec.smul (2 * (1 - Vec.form n w) - 1) (Biv.act e e₁) := by
  rw [eq_inH hn, eq_inH hw]
  ext <;> simp only [Biv.act, ofProj, Biv.comb, Biv.unit, Biv.wedge, Vec.form, e₁, Vec.smul] <;>
    ring

lemma act_ofProj_e₂ (e : Biv R) (n w : Vec R) (hn : n.inK = Vec.zero) (hw : w.inK = Vec.zero) :
    Biv.act (ofProj e n w (1 - Vec.form n w)) e₂ =
      Vec.smul (2 * (1 - Vec.form n w) - 1) (Biv.act e e₂) := by
  rw [eq_inH hn, eq_inH hw]
  ext <;> simp only [Biv.act, ofProj, Biv.comb, Biv.unit, Biv.wedge, Vec.form, e₂, Vec.smul] <;>
    ring

lemma smul_eq_zero_of_isUnit {c : R} (hc : IsUnit c) {x : Vec R} (h : Vec.smul c x = Vec.zero) :
    x = Vec.zero := by
  simp only [Vec.smul, Vec.zero, Vec.ext_iff] at h
  exact Vec.ext (hc.mul_right_eq_zero.1 h.1) (hc.mul_right_eq_zero.1 h.2.1)
    (hc.mul_right_eq_zero.1 h.2.2.1) (hc.mul_right_eq_zero.1 h.2.2.2.1)
    (hc.mul_right_eq_zero.1 h.2.2.2.2.1) (hc.mul_right_eq_zero.1 h.2.2.2.2.2)

lemma inK_smul (c : R) (x : Vec R) : (Vec.smul c x).inK = Vec.smul c x.inK := by
  ext <;> simp only [Vec.inK, Vec.smul, mul_zero]

/-- *The chart carries line to line.* -/
theorem chart_line_iff {y : Tri R} (h : IsChart y) : OnLine y.toPlane ↔ OnLine y := by
  have hc := isUnit_of_mul_isUnit_left h.unit
  have hd := isUnit_of_mul_isUnit_right h.unit
  constructor
  · intro k
    have hw : y.2.2.inK = Vec.zero := smul_eq_zero_of_isUnit hc ((inK_smul _ _).symm.trans k.hw)
    exact ⟨smul_eq_zero_of_isUnit hd ((act_ofProj_e₁ _ _ _ k.hn hw).symm.trans k.h₁),
      smul_eq_zero_of_isUnit hd ((act_ofProj_e₂ _ _ _ k.hn hw).symm.trans k.h₂), k.hn, hw⟩
  · intro k
    refine ⟨(act_ofProj_e₁ _ _ _ k.hn k.hw).trans ?_, (act_ofProj_e₂ _ _ _ k.hn k.hw).trans ?_,
      k.hn, (inK_smul _ _).trans ?_⟩
    · rw [k.h₁, smul_vzero]
    · rw [k.h₂, smul_vzero]
    · rw [k.hw, smul_vzero]

/-- The Pfaffian of a bivector of `K`. -/
def Biv.pfK (A : Biv R) : R := A.a34 * A.a56 - A.a35 * A.a46 + A.a36 * A.a45

/-- The equations of the line. -/
lemma line_eqs {y : Tri R} (h : OnLine y) (p : IsPlane y.1 y.2.1 y.2.2) :
    y.1.a34 + y.1.a56 = 1 ∧ y.1.pfK = Vec.form y.2.1 y.2.2 := by
  have e := eq_ofK h.h₁ h.h₂
  have t := p.tr
  have s := congrArg Biv.a12 p.sharp
  rw [e] at t s
  simp only [Biv.tr, Biv.ofK] at t
  simp only [Biv.sharp, Biv.ofK, Biv.wedge] at s
  refine ⟨by linear_combination t, ?_⟩
  rw [eq_inH h.hn, eq_inH h.hw]
  simp only [Biv.pfK, Vec.form]
  linear_combination s

/-- A solution of the equations is a point of the line. -/
lemma line_of_eqs {a b c d e f x₁ x₂ y₁ y₂ : R} (t : a + f = 1)
    (s : a * f - b * e + c * d = x₁ * y₂ - x₂ * y₁) :
    IsPlane (Biv.ofK a b c d e f) ⟨x₁, x₂, 0, 0, 0, 0⟩ ⟨y₁, y₂, 0, 0, 0, 0⟩ ∧
      OnLine (Biv.ofK a b c d e f, (⟨x₁, x₂, 0, 0, 0, 0⟩ : Vec R), (⟨y₁, y₂, 0, 0, 0, 0⟩ : Vec R))
      := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, rfl, rfl⟩
  · simp only [Biv.tr, Biv.ofK]
    linear_combination t
  · ext <;> simp only [Biv.sharp, Biv.ofK, Biv.wedge]
    · linear_combination s
    all_goals ring
  · ext <;> simp only [Biv.act, Biv.ofK, Vec.zero] <;> ring
  · ext <;> simp only [Biv.act, Biv.ofK, Vec.zero] <;> ring
  · ext <;> simp only [Biv.act, Biv.ofK, e₁, Vec.zero] <;> ring
  · ext <;> simp only [Biv.act, Biv.ofK, e₂, Vec.zero] <;> ring

/-- The bivector of the contraction. -/
def lineA (t : R) (A : Biv R) : Biv R :=
  Biv.ofK (t * A.a34) (t * A.a35) (t * A.a36) (t * A.a45) (t * A.a46) (1 - t * A.a34)

/-- The scalar that corrects `w` in the contraction. -/
def lineS (t : R) (A : Biv R) : R := (lineA t A).pfK - t * A.pfK

/-- The contraction of the fibre over `n`, where the first coordinate (`i = 0`) or the second of
`n` has the inverse `q`. -/
def lineCon (i : Fin 2) (q t : R) (y : Tri R) : Tri R :=
  (lineA t y.1, y.2.1, if i = 0 then ⟨t * y.2.2.x1, t * y.2.2.x2 + lineS t y.1 * q, 0, 0, 0, 0⟩
    else ⟨t * y.2.2.x1 - lineS t y.1 * q, t * y.2.2.x2, 0, 0, 0, 0⟩)

lemma map_lineA (f : R →+* T) (t : R) (A : Biv R) :
    (lineA t A).map f = lineA (f t) (A.map f) := by
  ext <;> simp only [lineA, Biv.ofK, Biv.map, map_sub, map_mul, map_one, map_zero]

lemma map_pfK (f : R →+* T) (A : Biv R) : f A.pfK = (A.map f).pfK := by
  simp only [Biv.pfK, Biv.map, map_add, map_sub, map_mul]

lemma map_lineS (f : R →+* T) (t : R) (A : Biv R) : f (lineS t A) = lineS (f t) (A.map f) := by
  rw [lineS, map_sub, map_mul, map_pfK, map_pfK, map_lineA]
  rfl

lemma map_lineCon (f : R →+* T) (i : Fin 2) (q t : R) (y : Tri R) :
    (lineCon i q t y).map f = lineCon i (f q) (f t) (y.map f) := by
  refine Prod.ext (map_lineA f t _) (Prod.ext rfl ?_)
  fin_cases i
  · change Vec.map f ⟨t * y.2.2.x1, t * y.2.2.x2 + lineS t y.1 * q, 0, 0, 0, 0⟩ =
      ⟨f t * f y.2.2.x1, f t * f y.2.2.x2 + lineS (f t) (y.1.map f) * f q, 0, 0, 0, 0⟩
    rw [← map_lineS]
    ext <;> simp only [Vec.map, map_add, map_mul, map_zero]
  · change Vec.map f ⟨t * y.2.2.x1 - lineS t y.1 * q, t * y.2.2.x2, 0, 0, 0, 0⟩ =
      ⟨f t * f y.2.2.x1 - lineS (f t) (y.1.map f) * f q, f t * f y.2.2.x2, 0, 0, 0, 0⟩
    rw [← map_lineS]
    ext <;> simp only [Vec.map, map_sub, map_mul, map_zero]

/-- The coordinates of a vector in `H`. -/
def Vec.crdH (n : Vec R) : Fin 2 → R := ![n.x1, n.x2]

lemma lineCon_mem {i : Fin 2} {q : R} {y : Tri R} (hq : q * y.2.1.crdH i = 1) (h : OnLine y)
    (p : IsPlane y.1 y.2.1 y.2.2) (t : R) : IsPlane (lineCon i q t y).1 (lineCon i q t y).2.1
      (lineCon i q t y).2.2 ∧ OnLine (lineCon i q t y) := by
  obtain ⟨-, k⟩ := line_eqs h p
  have hn := eq_inH h.hn
  rw [hn, eq_inH h.hw] at k
  simp only [Vec.form] at k
  have key {w : Vec R} (w₁ w₂ : R) (hw : w = ⟨w₁, w₂, 0, 0, 0, 0⟩)
      (e : (lineA t y.1).pfK = y.2.1.x1 * w₂ - y.2.1.x2 * w₁) :
      IsPlane (lineA t y.1) y.2.1 w ∧ OnLine (lineA t y.1, y.2.1, w) := by
    rw [hw, hn]
    exact line_of_eqs (by ring) e
  fin_cases i
  · change q * y.2.1.x1 = 1 at hq
    refine key _ _ rfl ?_
    have s : lineS t y.1 = (lineA t y.1).pfK - t * y.1.pfK := rfl
    linear_combination (-lineS t y.1) * hq - s + t * k
  · change q * y.2.1.x2 = 1 at hq
    refine key _ _ rfl ?_
    have s : lineS t y.1 = (lineA t y.1).pfK - t * y.1.pfK := rfl
    linear_combination (-lineS t y.1) * hq - s + t * k

lemma lineCon_one (i : Fin 2) (q : R) {y : Tri R} (h : OnLine y)
    (p : IsPlane y.1 y.2.1 y.2.2) : lineCon i q 1 y = y := by
  obtain ⟨k, -⟩ := line_eqs h p
  have a : lineA 1 y.1 = y.1 := by
    refine Eq.trans ?_ (eq_ofK h.h₁ h.h₂).symm
    ext <;> simp only [lineA, Biv.ofK, one_mul]
    linear_combination -k
  have s : lineS 1 y.1 = 0 := by rw [lineS, a, one_mul, sub_self]
  refine Prod.ext a (Prod.ext rfl ?_)
  refine Eq.trans ?_ (eq_inH h.hw).symm
  fin_cases i
  · change (⟨1 * y.2.2.x1, 1 * y.2.2.x2 + lineS 1 y.1 * q, 0, 0, 0, 0⟩ : Vec R) = _
    rw [s, one_mul, one_mul, zero_mul, add_zero]
  · change (⟨1 * y.2.2.x1 - lineS 1 y.1 * q, 1 * y.2.2.x2, 0, 0, 0, 0⟩ : Vec R) = _
    rw [s, one_mul, one_mul, zero_mul, sub_zero]

/-- The point of the fibre to which it contracts. -/
def lineCtr (n : Vec R) : Tri R := (Biv.ofK 0 0 0 0 0 1, n, Vec.zero)

lemma lineCon_zero (i : Fin 2) (q : R) (y : Tri R) : lineCon i q 0 y = lineCtr y.2.1 := by
  have a : lineA 0 y.1 = Biv.ofK 0 0 0 0 0 1 := by
    simp only [lineA, zero_mul, sub_zero]
  have s : lineS 0 y.1 = 0 := by
    rw [lineS, a]
    simp only [Biv.pfK, Biv.ofK]
    ring
  refine Prod.ext a (Prod.ext rfl ?_)
  fin_cases i
  · change (⟨0 * y.2.2.x1, 0 * y.2.2.x2 + lineS 0 y.1 * q, 0, 0, 0, 0⟩ : Vec R) = _
    rw [s, zero_mul, zero_mul, zero_mul, add_zero]
    rfl
  · change (⟨0 * y.2.2.x1 - lineS 0 y.1 * q, 0 * y.2.2.x2, 0, 0, 0, 0⟩ : Vec R) = _
    rw [s, zero_mul, zero_mul, zero_mul, sub_zero]
    rfl

lemma lineCtr_mem {n : Vec R} (h : n.inK = Vec.zero) :
    IsPlane (lineCtr n).1 (lineCtr n).2.1 (lineCtr n).2.2 ∧ OnLine (lineCtr n) := by
  have k := line_of_eqs (R := R) (a := 0) (b := 0) (c := 0) (d := 0) (e := 0) (f := 1)
    (x₁ := n.x1) (x₂ := n.x2) (y₁ := 0) (y₂ := 0) (by ring) (by ring)
  rw [← eq_inH h] at k
  exact k

lemma map_lineCtr (f : R →+* T) (n : Vec R) : (lineCtr n).map f = lineCtr (n.map f) :=
  Prod.ext (by ext <;> simp only [Tri.map, lineCtr, Biv.map, Biv.ofK, map_one, map_zero])
    (Prod.ext rfl (map_vzero f))

end Algebra

lemma nzH_of_inK {S : Scheme.{u}} {V : SmFtSite S} {n : Vec (Fun V)} (h : n.Nonzero)
    (hn : n.inK = Vec.zero) : n.inH.Nonzero := by
  have e : n.inH = n := (eq_inH hn).symm
  rwa [e]

variable (S : Scheme.{u})

/-- *The octonionic line*, as a part of the plane. -/
def linePart : Part (planeP S) := ⟨fun _ y ↦ OnLine y.1, fun g _ h ↦ h.map (pull g.unop)⟩

/-- The part `n ≠ 0` of the line. -/
def lineNP : Pts S := ((linePart S).comap (planeIncl S)).pts

/-- The map `(A, n, w) ↦ n` on the line. -/
def nMapLine : lineNP S ⟶ vecsP ((VCond.nzH S).inH) where
  app _ := TypeCat.ofHom fun y ↦
    ⟨(Biv.zero, y.1.1.2.1, Vec.zero), ⟨nzH_of_inK y.1.2.2 y.2.hn, y.2.hn⟩, rfl, rfl⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext
    (Prod.ext (map_bzero (pull g.unop)).symm (Prod.ext rfl (map_vzero (pull g.unop)).symm))

/-- The coordinates in `H`, as functions on the vectors. -/
def vecCrdH (E : VCond S) (i : Fin 2) : PtsFun (vecsP E) :=
  ⟨fun _ y ↦ y.1.2.1.crdH i, fun g _ ↦ by fin_cases i <;> rfl⟩

variable {S}

lemma isA1Equiv_nMapLine_part (i : Fin 2) (P : Part (vecsP (VCond.nzH S).inH))
    (hP : ∀ V x, P.mem V x → (vecCrdH S _ i).unitPart.mem V x) :
    IsA1Equiv (dis.map (Part.restr (nMapLine S) P)) := by
  have unit {V} (x : (P.comap (nMapLine S)).pts.obj V) : IsUnit (x.1.1.1.2.1.crdH i) :=
    hP _ _ x.2
  let s : P.pts ⟶ (P.comap (nMapLine S)).pts :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦
        have k := lineCtr_mem x.1.2.1.2
        ⟨⟨⟨lineCtr x.1.1.2.1, k.1, nz_of_inH x.1.2.1.1⟩, k.2⟩, by
          have e : (nMapLine S).app V ⟨⟨lineCtr x.1.1.2.1, k.1, nz_of_inH x.1.2.1.1⟩, k.2⟩ = x.1 :=
            Subtype.ext (Prod.ext x.1.2.2.1.symm (Prod.ext rfl x.1.2.2.2.symm))
          change P.mem V _
          rw [e]
          exact x.2⟩
      naturality := fun V W g ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext (Subtype.ext
        (map_lineCtr (pull g.unop) x.1.1.2.1).symm)) }
  let H : timesLine (P.comap (nMapLine S)).pts ⟶ (P.comap (nMapLine S)).pts :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦
        have k := lineCon_mem (y := x.1.1.1.1) (Ring.inverse_mul_cancel _ (unit x.1)) x.1.1.2
          x.1.1.1.2.1 x.2
        ⟨⟨⟨lineCon i (Ring.inverse (x.1.1.1.1.2.1.crdH i)) x.2 x.1.1.1.1, k.1, x.1.1.1.2.2⟩, k.2⟩,
          x.1.2⟩
      naturality := fun V W g ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext (Subtype.ext (by
        have k := map_lineCon (pull g.unop) i (Ring.inverse (x.1.1.1.1.2.1.crdH i)) x.2 x.1.1.1.1
        rw [map_ringInverse _ (unit x.1)] at k
        have e : pull g.unop (x.1.1.1.1.2.1.crdH i) = (x.1.1.1.1.2.1.map (pull g.unop)).crdH i := by
          fin_cases i <;> rfl
        rw [e] at k
        exact k.symm))) }
  refine (isA1Equiv_of_lineRetract s (Part.restr (nMapLine S) P) ?_ H ?_ ?_).2
  · exact NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext
      (Prod.ext x.1.2.2.1.symm (Prod.ext rfl x.1.2.2.2.symm))))
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext (Subtype.ext ?_)))
    change lineCon i _ ((0 : ℤ) : Fun V.unop) x.1.1.1 = lineCtr x.1.1.1.2.1
    rw [Int.cast_zero]
    exact lineCon_zero _ _ _
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext (Subtype.ext ?_)))
    change lineCon i _ ((1 : ℤ) : Fun V.unop) x.1.1.1 = x.1.1.1
    rw [Int.cast_one]
    exact lineCon_one _ _ x.1.2 x.1.1.2.1

/-- *Over the part `n ≠ 0` of the line, `n` is an A¹-equivalence to `H ∖ 0`.* -/
theorem isA1Equiv_nMapLine (H : NisnevichLocal S) : IsA1Equiv (dis.map (nMapLine S)) := by
  refine isA1Equiv_of_local H (nMapLine S) (List.ofFn (vecCrdH S _)) (fun V x p ↦ ?_)
    fun a ha P hP ↦ ?_
  · obtain ⟨j, hj⟩ := x.2.1.1 p
    have no (hp : p ∈ V.unop.scheme.basicOpen (0 : Fun V.unop)) : False :=
      (mem_basicOpen_iff_valAt _ p).1 hp (map_zero _)
    have key (i : Fin 2) (hi : p ∈ V.unop.scheme.basicOpen (x.1.2.1.crdH i)) :
        ∃ a ∈ List.ofFn (vecCrdH S ((VCond.nzH S).inH)),
          p ∈ V.unop.scheme.basicOpen (a.val V.unop x) :=
      ⟨vecCrdH S _ i, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, hi⟩
    fin_cases j
    · exact key 0 hj
    · exact key 1 hj
    · exact (no hj).elim
    · exact (no hj).elim
    · exact (no hj).elim
    · exact (no hj).elim
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    exact isA1Equiv_nMapLine_part i P hP

end AtlasOfSpheres.OP2.Symplectic

end
