import AtlasOfSpheres.Theory.Motivic.NisnevichCover
import AtlasOfSpheres.Theory.Motivic.SymplecticPlane

/-!
# Presheaves of points of the plane in symplectic coordinates

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The points of the plane are the triples `(A, n, w)` of `SymplecticPlane.lean`. The *chart* has the
triples `(e, n, w')` of a projection `e` to a nondegenerate plane and two vectors `n`, `w'`
orthogonal to it such that `c (2c - 1)` is invertible, where `c = 1 - ω(n, w')`. It maps to the
plane. This file has base change of these data and presheaves of triples with a condition.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

namespace OP2.Symplectic

/-! ## Base change of coordinates -/

section Map

variable {R T U : Type*} [CommRing R] [CommRing T] [CommRing U]

/-- Base change of a bivector. -/
def Biv.map (f : R →+* T) (A : Biv R) : Biv T :=
  ⟨f A.a12, f A.a13, f A.a14, f A.a15, f A.a16, f A.a23, f A.a24, f A.a25, f A.a26, f A.a34,
    f A.a35, f A.a36, f A.a45, f A.a46, f A.a56⟩

/-- Base change of a vector. -/
def Vec.map (f : R →+* T) (x : Vec R) : Vec T := ⟨f x.x1, f x.x2, f x.x3, f x.x4, f x.x5, f x.x6⟩

variable (f : R →+* T)

lemma map_wedge (x y : Vec R) : Biv.map f (Biv.wedge x y) = Biv.wedge (x.map f) (y.map f) := by
  ext <;> simp only [Biv.map, Biv.wedge, Vec.map, map_sub, map_mul]

lemma map_act (A : Biv R) (x : Vec R) :
    Vec.map f (Biv.act A x) = Biv.act (A.map f) (x.map f) := by
  ext <;> simp only [Biv.map, Biv.act, Vec.map, map_sub, map_add, map_mul]

lemma map_sharp (A : Biv R) : Biv.map f (Biv.sharp A) = Biv.sharp (A.map f) := by
  ext <;> simp only [Biv.map, Biv.sharp, map_sub, map_add, map_mul, map_neg]

lemma map_form (x y : Vec R) : f (Vec.form x y) = Vec.form (x.map f) (y.map f) := by
  simp only [Vec.form, Vec.map, map_sub, map_add, map_mul]

lemma map_tr (A : Biv R) : f (Biv.tr A) = Biv.tr (A.map f) := by
  simp only [Biv.tr, Biv.map, map_add]

lemma map_vzero : Vec.map f Vec.zero = Vec.zero := by
  ext <;> simp only [Vec.map, Vec.zero, map_zero]

lemma map_bzero : Biv.map f Biv.zero = Biv.zero := by
  ext <;> simp only [Biv.map, Biv.zero, map_zero]

lemma map_smul' (c : R) (x : Vec R) : Vec.map f (Vec.smul c x) = Vec.smul (f c) (x.map f) := by
  ext <;> simp only [Vec.map, Vec.smul, map_mul]

lemma map_ofProj (e : Biv R) (n w : Vec R) (c : R) :
    Biv.map f (ofProj e n w c) = ofProj (e.map f) (n.map f) (w.map f) (f c) := by
  ext <;> simp only [Biv.map, ofProj, Biv.comb, Biv.unit, Biv.wedge, Vec.map, map_sub, map_add,
    map_mul, map_neg, map_one, map_zero, map_ofNat]

lemma IsPlane.map {A : Biv R} {n w : Vec R} (h : IsPlane A n w) :
    IsPlane (A.map f) (n.map f) (w.map f) where
  tr := by rw [← map_tr, h.tr, map_one]
  sharp := by rw [← map_sharp, h.sharp, map_wedge]
  act_n := by rw [← map_act, h.act_n, map_vzero]
  act_w := by rw [← map_act, h.act_w, map_vzero]

lemma IsProj.map {e : Biv R} (h : IsProj e) : IsProj (e.map f) where
  tr := by rw [← map_tr, h.tr, map_one]
  sharp := by rw [← map_sharp, h.sharp, map_bzero]

/-- The coordinates of a vector. -/
def Vec.crd (x : Vec R) : Fin 6 → R := ![x.x1, x.x2, x.x3, x.x4, x.x5, x.x6]

lemma crd_map (x : Vec R) (i : Fin 6) : (x.map f).crd i = f (x.crd i) := by
  fin_cases i <;> rfl

end Map

/-- A vector of functions is nonzero at every point. -/
def Vec.Nonzero {V : SmFtSite S} (x : Vec (Fun V)) : Prop :=
  ∀ p : V.scheme, ∃ i, p ∈ V.scheme.basicOpen (x.crd i)

lemma Vec.Nonzero.map {V W : SmFtSite S} {x : Vec (Fun V)} (h : x.Nonzero) (g : W ⟶ V) :
    (x.map (pull g)).Nonzero := fun p ↦ by
  obtain ⟨i, hi⟩ := h (g.hom.left p)
  refine ⟨i, ?_⟩
  rw [crd_map]
  change p ∈ W.scheme.basicOpen (g.hom.left.appTop (x.crd i))
  rw [← Scheme.preimage_basicOpen_top]
  exact hi

lemma Vec.nonzero_of_isUnit {V : SmFtSite S} {x : Vec (Fun V)} (i : Fin 6)
    (h : IsUnit (x.crd i)) : x.Nonzero := fun p ↦ ⟨i, by
  rw [Scheme.basicOpen_of_isUnit _ h]
  trivial⟩

/-! ## The presheaves -/

/-- The data of a point of the plane. -/
abbrev Tri (R : Type u) : Type u := Biv R × Vec R × Vec R

/-- Base change. -/
def Tri.map {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (y : Tri R) : Tri T :=
  (y.1.map f, y.2.1.map f, y.2.2.map f)

/-- The points of triples with a condition that is stable under base change. -/
def triPts (c : ∀ V : SmFtSite S, Tri (Fun V) → Prop)
    (hc : ∀ {V W : SmFtSite S} (g : W ⟶ V) y, c V y → c W (y.map (pull g))) : Pts S where
  obj V := {y : Tri (Fun V.unop) // c _ y}
  map g := TypeCat.ofHom fun y ↦ ⟨y.1.map (pull g.unop), hc g.unop _ y.2⟩
  map_id V := typ_ext fun y : {y : Tri (Fun V.unop) // c _ y} ↦ Subtype.ext (by
    have h : pull (𝟙 V.unop) = RingHom.id _ := RingHom.ext pull_id
    change y.1.map (pull (𝟙 V.unop)) = y.1
    rw [h]
    rfl)
  map_comp {U _ _} g h := typ_ext fun y : {y : Tri (Fun U.unop) // c _ y} ↦ Subtype.ext (by
    have e : pull (h.unop ≫ g.unop) = (pull h.unop).comp (pull g.unop) :=
      RingHom.ext (pull_comp _ _)
    change y.1.map (pull (h.unop ≫ g.unop)) = (y.1.map (pull g.unop)).map (pull h.unop)
    rw [e]
    rfl)

/-- The scalar `c = 1 - ω(n, w')` of a point of the chart. -/
def Tri.c {R : Type u} [CommRing R] (y : Tri R) : R := 1 - Vec.form y.2.1 y.2.2

lemma Tri.c_map {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (y : Tri R) :
    (y.map f).c = f y.c := by
  rw [Tri.c, Tri.c, map_sub, map_one, map_form]
  rfl

/-- The condition of the chart. -/
structure IsChart {R : Type u} [CommRing R] (y : Tri R) : Prop where
  /-- `e` is a projection. -/
  proj : IsProj y.1
  /-- `n` is orthogonal to its plane. -/
  act_n : Biv.act y.1 y.2.1 = Vec.zero
  /-- `w'` is orthogonal to its plane. -/
  act_w : Biv.act y.1 y.2.2 = Vec.zero
  /-- `c (2c - 1)` is invertible. -/
  unit : IsUnit (y.c * (2 * y.c - 1))

lemma IsChart.map {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) {y : Tri R}
    (h : IsChart y) : IsChart (y.map f) where
  proj := h.proj.map f
  act_n := by
    change Biv.act (y.1.map f) (y.2.1.map f) = _
    rw [← map_act, h.act_n, map_vzero]
  act_w := by
    change Biv.act (y.1.map f) (y.2.2.map f) = _
    rw [← map_act, h.act_w, map_vzero]
  unit := by
    have := h.unit.map f
    rwa [map_mul, map_sub, map_mul, map_one, map_ofNat, ← Tri.c_map] at this

/-- The point of the plane of a point of the chart. -/
def Tri.toPlane {R : Type u} [CommRing R] (y : Tri R) : Tri R :=
  (ofProj y.1 y.2.1 y.2.2 y.c, y.2.1, Vec.smul y.c y.2.2)

lemma Tri.toPlane_map {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (y : Tri R) :
    (y.map f).toPlane = y.toPlane.map f := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change ofProj _ _ _ _ = Biv.map f (ofProj _ _ _ _)
    rw [map_ofProj, Tri.c_map]
    rfl
  · change Vec.smul _ _ = Vec.map f (Vec.smul _ _)
    rw [map_smul', Tri.c_map]
    rfl

lemma IsChart.isPlane {R : Type u} [CommRing R] {y : Tri R} (h : IsChart y) :
    IsPlane y.toPlane.1 y.toPlane.2.1 y.toPlane.2.2 :=
  h.proj.isPlane h.act_n h.act_w (by rw [Tri.c]; ring)

end OP2.Symplectic

end AtlasOfSpheres

end
