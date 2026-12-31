import AtlasOfSpheres.Theory.Motivic.HomotopySquare
import AtlasOfSpheres.Theory.Motivic.PlanePole
import AtlasOfSpheres.Theory.Motivic.SymplecticIsometry

/-!
# A neighbourhood of the locus `ē = 0` in the quaternionic plane

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a projection `e` let `ē` be the component of `e ℓ` in `K`. We consider pairs `(e, n)` with
`e ℓ ≠ ℓ` at every point and `n` orthogonal to the plane of `e`, where `n` is arbitrary or nonzero
at every point; the two cases are treated together by a condition `C`. The map
`κ_t : (e', g, x, n') ↦ (κ(e', g, t x), u_{tx} h_g n')` is a homotopy of squares.

Main results: `locSquare_w` and `locSquare_kappa`. At `t = 1` the locus where `1 - ω(g,x)` is
invertible is a common neighbourhood of `g = 0` and of `ē = 0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

/-! ## Algebra -/

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

/-- The component `ē` in `K` of the image of the first basis vector. -/
def bar (e : Biv R) : Vec R := Vec.lin 1 (Biv.act e e₁) (-e.a12) e₁ 0 e₁

lemma map_bar (f : R →+* T) (e : Biv R) : (bar e).map f = bar (e.map f) := by
  rw [bar, map_lin, map_act, map_e₁, map_one, map_zero, map_neg]
  rfl

lemma act_e₁_x1 (e : Biv R) : (Biv.act e e₁).x1 = e.a12 := by
  simp only [Biv.act, e₁]; ring

lemma IsLinePt.x1_g {e : Biv R} {g x : Vec R} (h : IsLinePt e g x) : g.x1 = 0 := by
  rw [eq_ofK_vec h.h₁ h.h₂ h.hg]
  rfl

lemma kap_a12 {e : Biv R} {g x : Vec R} (h : IsLinePt e g x) : (kap e g x).a12 = Vec.form g x := by
  rw [← act_e₁_x1, act_kap_e₁ h]
  simp only [Vec.lin, e₁, h.x1_g]
  ring

lemma bar_kap {e : Biv R} {g x : Vec R} (h : IsLinePt e g x) : bar (kap e g x) = g := by
  rw [bar, kap_a12 h, act_kap_e₁ h]
  ext <;> simp only [Vec.lin] <;> ring

lemma IsLinePt.smul {e : Biv R} {g x : Vec R} (h : IsLinePt e g x) (t : R) :
    IsLinePt e g (Vec.smul t x) where
  proj := h.proj
  h₁ := h.h₁
  h₂ := h.h₂
  hg := h.hg
  hx := by
    have k : Biv.act e (Vec.smul t x) = Vec.smul t (Biv.act e x) := by
      ext <;> simp only [Biv.act, Vec.smul] <;> ring
    rw [k, h.hx]

/-- `κ` is injective where `1 - ω(g,x)` is a unit. -/
lemma kap_inj {e e' : Biv R} {g x g' x' : Vec R} (h : IsLinePt e g x) (h' : IsLinePt e' g' x')
    (u : IsUnit (1 - Vec.form g x)) (k : kap e g x = kap e' g' x') : e = e' ∧ g = g' ∧ x = x' := by
  have hg : g = g' := by rw [← bar_kap h, k, bar_kap h']
  have hθ : Vec.form g x = Vec.form g' x' := by rw [← kap_a12 h, k, kap_a12 h']
  obtain ⟨i, hi⟩ := u.exists_left_inv
  have c (a b : R) (hab : (1 - Vec.form g x) * a = (1 - Vec.form g x) * b) : a = b := by
    linear_combination (b - a) * hi + i * hab
  have he := eq_ofK h.h₁ h.h₂
  have he' := eq_ofK h'.h₁ h'.h₂
  have hx := eq_ofK_vec h.h₁ h.h₂ h.hx
  have hx' := eq_ofK_vec h'.h₁ h'.h₂ h'.hx
  rw [kap_eq h, kap_eq h', ← hθ, ← hg] at k
  generalize Vec.form g x = θ at *
  rw [he, he', hx, hx'] at k
  simp only [Biv.comb, Biv.wedge, Vec.lin, e₁, e₂, Vec.ofK, Biv.ofK, Biv.ext_iff] at k
  obtain ⟨-, k13, k14, k15, k16, -, -, -, -, k34, k35, k36, k45, k46, k56⟩ := k
  refine ⟨?_, hg, ?_⟩
  · rw [he, he']
    ext <;> simp only [Biv.ofK]
    · exact c _ _ (by linear_combination k34)
    · exact c _ _ (by linear_combination k35)
    · exact c _ _ (by linear_combination k36)
    · exact c _ _ (by linear_combination k45)
    · exact c _ _ (by linear_combination k46)
    · exact c _ _ (by linear_combination k56)
  · rw [hx, hx']
    ext <;> simp only [Vec.ofK]
    · exact c _ _ (by linear_combination k13)
    · exact c _ _ (by linear_combination k14)
    · exact c _ _ (by linear_combination k15)
    · exact c _ _ (by linear_combination k16)

/-- Every projection with `1 - e₁₂` a unit is a value of `κ`. -/
lemma kap_surj {e : Biv R} (h : IsProj e) (u : IsUnit (1 - e.a12)) :
    ∃ e' g x, IsLinePt e' g x ∧ IsUnit (1 - Vec.form g x) ∧ kap e' g x = e := by
  obtain ⟨i, hi⟩ := u.exists_left_inv
  let p := KappaData.ofBiv e i h hi
  have hp : p.toBiv = e := congrArg (fun q ↦ q.1.1) (kappaEquiv.right_inv ⟨(e, i), h, hi⟩)
  have l : IsLinePt (Biv.ofK p.a p.b p.c p.d p.e p.f) (Vec.ofK p.g3 p.g4 p.g5 p.g6)
      (Vec.ofK p.x3 p.x4 p.x5 p.x6) := by
    refine ⟨p.line.isProj, ?_, ?_, p.hg, p.hx⟩ <;>
      ext <;> simp only [Biv.act, Biv.ofK, e₁, e₂, Vec.zero] <;> ring
  have hθ : Vec.form (Vec.ofK p.g3 p.g4 p.g5 p.g6) (Vec.ofK p.x3 p.x4 p.x5 p.x6) = p.θ := by
    simp only [Vec.form, Vec.ofK, KappaData.θ]; ring
  refine ⟨_, _, _, l, ?_, ?_⟩
  · rw [hθ]
    exact IsUnit.of_mul_eq_one_right p.i p.hi
  · rw [kap_eq l, hθ, ← hp]
    ext <;> simp only [Biv.comb, Biv.wedge, Vec.lin, e₁, e₂, Vec.ofK, Biv.ofK,
      KappaData.toBiv] <;> ring

end Algebra

variable {S : Scheme.{u}}

/-- A vector is nonzero at every point if and only if its values are nonzero. -/
lemma nonzero_iff {V : SmFtSite S} (n : Vec (Fun V)) :
    n.Nonzero ↔ ∀ x : V.scheme, n.map (valAt x) ≠ Vec.zero := by
  refine ⟨fun h x k ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨i, hi⟩ := h x
    refine (mem_basicOpen_iff_valAt _ x).1 hi ?_
    rw [← crd_map, k]
    fin_cases i <;> rfl
  · by_contra k
    exact h x (valAt_vec_eq_zero n x (not_exists.1 k))

variable (S) in
/-- A condition on vectors that is stable under base change and under maps that are injective at
every point. -/
structure VecCond where
  /-- The condition. -/
  mem : ∀ V : SmFtSite S, Vec (Fun V) → Prop
  /-- It is stable under base change. -/
  map : ∀ {V W : SmFtSite S} (g : W ⟶ V) n, mem V n → mem W (n.map (pull g))
  /-- It is stable under maps that are injective at every point. -/
  inj : ∀ {V : SmFtSite S} {n n' : Vec (Fun V)},
    (∀ x : V.scheme, n'.map (valAt x) = Vec.zero → n.map (valAt x) = Vec.zero) → mem V n → mem V n'

namespace VecCond

variable (S) in
/-- No condition. -/
def all : VecCond S := ⟨fun _ _ ↦ True, fun _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩

variable (S) in
/-- The vector is nonzero at every point. -/
def nonzero : VecCond S := ⟨fun _ n ↦ n.Nonzero, fun g _ h ↦ h.map g, fun h k ↦
  (nonzero_iff _).2 fun x e ↦ (nonzero_iff _).1 k x (h x e)⟩

/-- Isometries preserve the condition. -/
lemma vec (C : VecCond S) {V : SmFtSite S} (L : Tvs (Fun V)) {n : Vec (Fun V)} (h : C.mem V n) :
    C.mem V (L.vec n) := C.inj (fun x k ↦ by
  rw [Tvs.map_vec] at k
  exact Tvs.vec_eq_zero _ k) h

end VecCond

/-! ## The presheaves -/

/-- A triple and a vector. -/
abbrev Quad (R : Type u) : Type u := Tri R × Vec R

/-- Base change. -/
def Quad.map {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (y : Quad R) : Quad T :=
  (y.1.map f, y.2.map f)

/-- The points of quadruples with a condition that is stable under base change. -/
def quadPts (c : ∀ V : SmFtSite S, Quad (Fun V) → Prop)
    (hc : ∀ {V W : SmFtSite S} (g : W ⟶ V) y, c V y → c W (y.map (pull g))) : Pts S where
  obj V := {y : Quad (Fun V.unop) // c _ y}
  map g := TypeCat.ofHom fun y ↦ ⟨y.1.map (pull g.unop), hc g.unop _ y.2⟩
  map_id V := typ_ext fun y : {y : Quad (Fun V.unop) // c _ y} ↦ Subtype.ext (by
    have h : pull (𝟙 V.unop) = RingHom.id _ := RingHom.ext pull_id
    change y.1.map (pull (𝟙 V.unop)) = y.1
    rw [h]
    rfl)
  map_comp {U _ _} g h := typ_ext fun y : {y : Quad (Fun U.unop) // c _ y} ↦ Subtype.ext (by
    have e : pull (h.unop ≫ g.unop) = (pull h.unop).comp (pull g.unop) :=
      RingHom.ext (pull_comp _ _)
    change y.1.map (pull (h.unop ≫ g.unop)) = (y.1.map (pull g.unop)).map (pull h.unop)
    rw [e]
    rfl)

/-- The inclusion of the quadruples with a stronger condition. -/
def quadIncl {c d : ∀ V : SmFtSite S, Quad (Fun V) → Prop} {hc hd} (h : ∀ V y, c V y → d V y) :
    quadPts c hc ⟶ quadPts d hd where
  app _ := TypeCat.ofHom fun y ↦ ⟨y.1, h _ _ y.2⟩
  naturality _ _ _ := rfl

/-- The quadruples `(e', g, x, n')`: `n'` is orthogonal to the plane of `e'`. -/
def IsW (C : VecCond S) (V : SmFtSite S) (y : Quad (Fun V)) : Prop :=
  IsLinePt y.1.1 y.1.2.1 y.1.2.2 ∧ Biv.act y.1.1 y.2 = Vec.zero ∧ C.mem V y.2

lemma IsW.map {C : VecCond S} {V W : SmFtSite S} (g : W ⟶ V) {y : Quad (Fun V)} (h : IsW C V y) :
    IsW C W (y.map (pull g)) :=
  ⟨h.1.map (pull g), by
    change Biv.act (y.1.1.map (pull g)) (y.2.map (pull g)) = _
    rw [← map_act, h.2.1, map_vzero], C.map g _ h.2.2⟩

/-- `1 - ω(g,x)` is invertible. -/
def Quad.Small {R : Type u} [CommRing R] (y : Quad R) : Prop :=
  IsUnit (1 - Vec.form y.1.2.1 y.1.2.2)

lemma Quad.Small.map {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) {y : Quad R}
    (h : y.Small) : (y.map f).Small := by
  have k := IsUnit.map f h
  rwa [map_sub, map_one, map_form] at k

/-- The points `(e', g, x, n')`. -/
def wP (C : VecCond S) : Pts S := quadPts (IsW C) fun g _ h ↦ h.map g

/-- The points with `g ≠ 0`. -/
def wN (C : VecCond S) : Pts S := quadPts (fun V y ↦ IsW C V y ∧ y.1.2.1.Nonzero)
  fun g _ h ↦ ⟨h.1.map g, h.2.map g⟩

/-- The points with `1 - ω(g,x)` invertible. -/
def smallP (C : VecCond S) : Pts S := quadPts (fun V y ↦ IsW C V y ∧ y.Small)
  fun g _ h ↦ ⟨h.1.map g, h.2.map (pull g)⟩

/-- The points with `1 - ω(g,x)` invertible and `g ≠ 0`. -/
def smallN (C : VecCond S) : Pts S := quadPts (fun V y ↦ (IsW C V y ∧ y.Small) ∧ y.1.2.1.Nonzero)
  fun g _ h ↦ ⟨⟨h.1.1.map g, h.1.2.map (pull g)⟩, h.2.map g⟩

/-- The pairs `(e, n)`, as triples `(e, n, 0)`. -/
def IsY (C : VecCond S) (V : SmFtSite S) (y : Tri (Fun V)) : Prop :=
  (IsProj y.1 ∧ (off y.1).Nonzero ∧ Biv.act y.1 y.2.1 = Vec.zero) ∧ C.mem V y.2.1 ∧ y.2.2 = Vec.zero

lemma IsY.map {C : VecCond S} {V W : SmFtSite S} (g : W ⟶ V) {y : Tri (Fun V)} (h : IsY C V y) :
    IsY C W (y.map (pull g)) := by
  refine ⟨⟨h.1.1.map (pull g), ?_, ?_⟩, C.map g _ h.2.1, ?_⟩
  · change (off (y.1.map (pull g))).Nonzero
    rw [← map_off]
    exact h.1.2.1.map g
  · change Biv.act (y.1.map (pull g)) (y.2.1.map (pull g)) = _
    rw [← map_act, h.1.2.2, map_vzero]
  · change y.2.2.map (pull g) = _
    rw [h.2.2, map_vzero]

/-- The points `(e, n)`. -/
def yP (C : VecCond S) : Pts S := triPts (IsY C) fun g _ h ↦ h.map g

/-- The points with `ē ≠ 0`. -/
def yN (C : VecCond S) : Pts S := triPts (fun V y ↦ IsY C V y ∧ (bar y.1).Nonzero)
  fun g y h ↦ ⟨h.1.map g, by
    change (bar (y.1.map (pull g))).Nonzero
    rw [← map_bar]
    exact h.2.map g⟩

/-! ## The homotopy -/

/-- The point `(κ(e', g, t x), u_{tx} h_g n')`. -/
def Quad.kap {R : Type u} [CommRing R] (y : Quad R) (t : R) : Tri R :=
  (Symplectic.kap y.1.1 y.1.2.1 (Vec.smul t y.1.2.2),
    (iso y.1.2.1 (Vec.smul t y.1.2.2)).vec y.2, Vec.zero)

lemma Quad.map_kap {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (y : Quad R) (t : R) :
    (y.map f).kap (f t) = (y.kap t).map f := by
  refine Prod.ext ?_ (Prod.ext ?_ (map_vzero f).symm)
  · change Symplectic.kap _ _ _ = (Symplectic.kap _ _ _).map f
    rw [Symplectic.map_kap, map_smul']
    rfl
  · change Tvs.vec _ _ = (Tvs.vec _ _).map f
    rw [Tvs.map_vec, map_iso, map_smul']
    rfl

/-- The image of `κ` avoids the pole. -/
lemma off_kap {V : SmFtSite S} {e : Biv (Fun V)} {g x : Vec (Fun V)} (h : IsLinePt e g x) :
    (off (kap e g x)).Nonzero := (nonzero_iff _).2 fun p k ↦ by
  have h' := h.map (valAt p)
  rw [map_off, map_kap, off, act_kap_e₁ h'] at k
  generalize e.map (valAt p) = e' at h' k
  generalize x.map (valAt p) = x' at h' k
  generalize g.map (valAt p) = g' at h' k
  have hg := eq_ofK_vec h'.h₁ h'.h₂ h'.hg
  have hx := eq_ofK_vec h'.h₁ h'.h₂ h'.hx
  rw [hg, hx] at k
  simp only [Vec.lin, Vec.form, Vec.ofK, e₁, Vec.zero, Vec.ext_iff] at k
  obtain ⟨k1, -, k3, k4, k5, k6⟩ := k
  refine one_ne_zero (α := V.scheme.residueField p) ?_
  linear_combination k1 - x'.x4 * k3 + x'.x3 * k4 - x'.x6 * k5 + x'.x5 * k6

lemma IsW.isY {C : VecCond S} {V : SmFtSite S} {y : Quad (Fun V)} (h : IsW C V y) (t : Fun V) :
    IsY C V (y.kap t) :=
  ⟨⟨kap_isProj h.1.proj _ _, off_kap (h.1.smul t), act_kap_iso h.2.1 _ _⟩, C.vec _ h.2.2, rfl⟩

lemma IsW.bar_kap {C : VecCond S} {V : SmFtSite S} {y : Quad (Fun V)} (h : IsW C V y)
    (t : Fun V) : bar (y.kap t).1 = y.1.2.1 := Symplectic.bar_kap (h.1.smul t)

/-- The homotopy `κ_t`. -/
def kappaH (C : VecCond S) : timesLine (wP C) ⟶ yP C where
  app _ := TypeCat.ofHom fun y ↦ ⟨y.1.1.kap y.2, y.1.2.isY _⟩
  naturality _ _ g := typ_ext fun y ↦ Subtype.ext (Quad.map_kap (pull g.unop) y.1.1 y.2)

/-- The homotopy `κ_t` where `g ≠ 0`. -/
def kappaHN (C : VecCond S) : timesLine (wN C) ⟶ yN C where
  app _ := TypeCat.ofHom fun y ↦ ⟨y.1.1.kap y.2, y.1.2.1.isY _, by
    rw [y.1.2.1.bar_kap]
    exact y.1.2.2⟩
  naturality _ _ g := typ_ext fun y ↦ Subtype.ext (Quad.map_kap (pull g.unop) y.1.1 y.2)

/-- The inclusion of `g ≠ 0`. -/
def wIncl (C : VecCond S) : wN C ⟶ wP C := quadIncl fun _ _ h ↦ h.1

/-- The inclusion of `ē ≠ 0`. -/
def yIncl (C : VecCond S) : yN C ⟶ yP C := triIncl fun _ _ h ↦ h.1

/-- The inclusion of `g ≠ 0` in the neighbourhood. -/
def smallIncl (C : VecCond S) : smallN C ⟶ smallP C := quadIncl fun _ _ h ↦ h.1

/-- The inclusion of the neighbourhood. -/
def smallToW (C : VecCond S) : smallP C ⟶ wP C := quadIncl fun _ _ h ↦ h.1

/-- The inclusion of the neighbourhood where `g ≠ 0`. -/
def smallToWN (C : VecCond S) : smallN C ⟶ wN C := quadIncl fun _ _ h ↦ ⟨h.1.1, h.2⟩

/-- *The locus where `1 - ω(g,x)` is invertible is a neighbourhood of `g = 0`.* -/
theorem locSquare_w (C : VecCond S) :
    LocSquare (smallIncl C) (smallToWN C) (smallToW C) (wIncl C) where
  w := rfl
  inj_i _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  inj_j _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  pull V b c h := by
    have e : b.1 = c.1 := congrArg (fun t ↦ t.1) h
    exact ⟨⟨b.1, b.2, by rw [e]; exact c.2.2⟩, rfl⟩
  cover V y := by
    let T : Sieve V :=
      { arrows := fun W g ↦ (∃ c, (wIncl C).app _ c = (wP C).map g.op y) ∨
          ∃ b, (smallToW C).app _ b = (wP C).map g.op y
        downward_closed := by
          rintro W Z g (⟨c, hc⟩ | ⟨b, e⟩) h
          · refine .inl ⟨(wN C).map h.op c, ?_⟩
            rw [NatTrans.naturality_apply, hc, op_comp, Functor.map_comp_apply]
          · refine .inr ⟨(smallP C).map h.op b, ?_⟩
            rw [NatTrans.naturality_apply, e, op_comp, Functor.map_comp_apply] }
    refine ⟨T, ?_, fun W g hg ↦ hg⟩
    let a : Fin 6 ⊕ Unit → Fun V :=
      Sum.elim y.1.1.2.1.crd fun _ ↦ 1 - Vec.form y.1.1.2.1 y.1.1.2.2
    refine nisCover_of_isUnit a (fun x ↦ ?_) T fun W g i hi ↦ ?_
    · by_cases hx : ∃ i, x ∈ V.scheme.basicOpen (y.1.1.2.1.crd i)
      · obtain ⟨i, hi⟩ := hx
        exact ⟨.inl i, hi⟩
      · refine ⟨.inr (), (mem_basicOpen_iff_valAt _ x).2 ?_⟩
        change valAt x (1 - Vec.form y.1.1.2.1 y.1.1.2.2) ≠ 0
        rw [map_sub, map_one, valAt_form_eq_zero _ _ x (not_exists.1 hx), sub_zero]
        exact one_ne_zero
    · rcases i with i | _
      · refine .inl ⟨⟨y.1.map (pull g), y.2.map g, Vec.nonzero_of_isUnit i ?_⟩, rfl⟩
        change IsUnit ((y.1.1.2.1.map (pull g)).crd i)
        rwa [crd_map]
      · refine .inr ⟨⟨y.1.map (pull g), y.2.map g, ?_⟩, rfl⟩
        have k : IsUnit (pull g (1 - Vec.form y.1.1.2.1 y.1.1.2.2)) := hi
        rwa [map_sub, map_one, map_form] at k
  glue V b b' h := by
    have e : b = b' := Subtype.ext (congrArg (fun t ↦ t.1) h)
    exact ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [e])⟩

lemma Quad.kap_one {R : Type u} [CommRing R] (y : Quad R) : y.kap ((1 : ℤ) : R) =
    (Symplectic.kap y.1.1 y.1.2.1 y.1.2.2, (iso y.1.2.1 y.1.2.2).vec y.2, Vec.zero) := by
  rw [Quad.kap, Int.cast_one, smul_one']

/-- *At `t = 1` the locus where `1 - ω(g,x)` is invertible is a neighbourhood of `ē = 0`.* -/
theorem locSquare_kappa (C : VecCond S) :
    LocSquare (smallIncl C) (smallToWN C ≫ atInt (wN C) 1 ≫ kappaHN C)
      (smallToW C ≫ atInt (wP C) 1 ≫ kappaH C) (yIncl C) where
  w := rfl
  inj_i _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  inj_j _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  pull V b c h := by
    have e : b.1.kap ((1 : ℤ) : Fun V.unop) = c.1 := congrArg (fun t ↦ t.1) h
    refine ⟨⟨b.1, b.2, ?_⟩, rfl⟩
    rw [← b.2.1.bar_kap ((1 : ℤ) : Fun V.unop), e]
    exact c.2.2
  cover V y := by
    let j := yIncl C
    let p := smallToW C ≫ atInt (wP C) 1 ≫ kappaH C
    let T : Sieve V :=
      { arrows := fun W g ↦ (∃ c, j.app _ c = (yP C).map g.op y) ∨
          ∃ b, p.app _ b = (yP C).map g.op y
        downward_closed := by
          rintro W Z g (⟨c, hc⟩ | ⟨b, e⟩) h
          · refine .inl ⟨(yN C).map h.op c, ?_⟩
            rw [NatTrans.naturality_apply, hc, op_comp, Functor.map_comp_apply]
          · refine .inr ⟨(smallP C).map h.op b, ?_⟩
            rw [NatTrans.naturality_apply, e, op_comp, Functor.map_comp_apply] }
    refine ⟨T, ?_, fun W g hg ↦ hg⟩
    let a : Fin 6 ⊕ Unit → Fun V := Sum.elim (bar y.1.1).crd fun _ ↦ 1 - y.1.1.a12
    refine nisCover_of_isUnit a (fun x ↦ ?_) T fun W g i hi ↦ ?_
    · by_cases hx : ∃ i, x ∈ V.scheme.basicOpen ((bar y.1.1).crd i)
      · obtain ⟨i, hi⟩ := hx
        exact ⟨.inl i, hi⟩
      · refine ⟨.inr (), (mem_basicOpen_iff_valAt _ x).2 fun k ↦ ?_⟩
        -- where `ē = 0` and `e₁₂ = 1` the vector `ℓ - e ℓ` vanishes
        have hb := valAt_vec_eq_zero _ x (not_exists.1 hx)
        refine (nonzero_iff _).1 y.2.1.2.1 x ?_
        have k' : valAt x (1 - y.1.1.a12) = 0 := k
        rw [map_sub, map_one] at k'
        have e : off y.1.1 = Vec.lin (1 - y.1.1.a12) e₁ (-1) (bar y.1.1) 0 e₁ := by
          ext <;> simp only [off, bar, Vec.lin] <;> ring
        rw [e, map_lin, hb, map_sub, map_one, k']
        ext <;> simp only [Vec.lin, Vec.zero, map_zero] <;> ring
    · rcases i with i | _
      · refine .inl ⟨⟨y.1.map (pull g), y.2.map g, Vec.nonzero_of_isUnit i ?_⟩, rfl⟩
        change IsUnit ((bar (y.1.1.map (pull g))).crd i)
        rw [← map_bar, crd_map]
        exact hi
      · have k : IsUnit (pull g (1 - y.1.1.a12)) := hi
        rw [map_sub, map_one] at k
        have hy := y.2.map g
        obtain ⟨e, a, x, l, u, hk⟩ := kap_surj hy.1.1 k
        let n := (iso a x).inv.vec (y.1.2.1.map (pull g))
        have hn : (iso a x).vec n = y.1.2.1.map (pull g) := Tvs.vec_inv _ _
        refine .inr ⟨⟨((e, a, x), n), ⟨l, ?_, C.vec _ hy.2.1⟩, u⟩, Subtype.ext ?_⟩
        · refine Tvs.vec_eq_zero (iso a x) ?_
          rw [← Tvs.act_biv, hn]
          exact (congrArg (fun z ↦ Biv.act z _) hk).trans hy.1.2.2
        · refine (Quad.kap_one _).trans (Prod.ext hk (Prod.ext hn ?_))
          exact hy.2.2.symm
  glue V b b' h := by
    have e : b.1.kap ((1 : ℤ) : Fun V) = b'.1.kap ((1 : ℤ) : Fun V) := congrArg (fun t ↦ t.1) h
    rw [Quad.kap_one, Quad.kap_one] at e
    obtain ⟨e₁, e₂, e₃⟩ := kap_inj b.2.1.1 b'.2.1.1 b.2.2 (congrArg Prod.fst e)
    have e₄ : b.1.2 = b'.1.2 := by
      have k := congrArg (fun t ↦ t.2.1) e
      change (iso b.1.1.2.1 b.1.1.2.2).vec b.1.2 = (iso b'.1.1.2.1 b'.1.1.2.2).vec b'.1.2 at k
      rw [e₂, e₃] at k
      rw [← Tvs.inv_vec (iso b'.1.1.2.1 b'.1.1.2.2) b.1.2, k, Tvs.inv_vec]
    have e₅ : b = b' := Subtype.ext (Prod.ext (Prod.ext e₁ (Prod.ext e₂ e₃)) e₄)
    exact ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [e₅])⟩

end AtlasOfSpheres.OP2.Symplectic

end
