import AtlasOfSpheres.Theory.Motivic.PlanePoints
import AtlasOfSpheres.Theory.Motivic.SymplecticPlaneFibre
import AtlasOfSpheres.Theory.Motivic.SymplecticPlaneLine

/-!
# Products of symplectic transvections, and the map `κ`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A product of transvections is a list of pairs `(a, s)`. It acts on vectors and on bivectors, and
the two actions are compatible with everything in sight. For `g`, `x` in `K` the isometries `h_g`
and `u_x` are such products. The map `κ(e', g, x) = u_x h_g e'` therefore takes projections to
projections, and `u_x h_g` carries the vectors orthogonal to the plane of `e'` to those orthogonal
to the plane of `κ(e', g, x)`.

Main results: `kap_isProj`, `act_kap_iso`, `act_kap_e₁`, and `kap_eq`, the explicit formula.
-/

universe u

namespace AtlasOfSpheres.OP2.Symplectic

open Vec (form smul lin)
open Biv (comb wedge act tr sharp)

variable {R T : Type u} [CommRing R] [CommRing T]

/-- A product of transvections. -/
abbrev Tvs (R : Type u) : Type u := List (Vec R × R)

namespace Tvs

/-- The action on vectors. -/
def vec : Tvs R → Vec R → Vec R
  | [], n => n
  | (a, s) :: L, n => Vec.transv a s (vec L n)

/-- The action on bivectors. -/
def biv : Tvs R → Biv R → Biv R
  | [], A => A
  | (a, s) :: L, A => Biv.transv a s (biv L A)

/-- The inverse. -/
def inv : Tvs R → Tvs R
  | [] => []
  | (a, s) :: L => inv L ++ [(a, -s)]

/-- Base change. -/
def map (f : R →+* T) (L : Tvs R) : Tvs T := List.map (fun p ↦ (p.1.map f, f p.2)) L

/-- The conjugate by another product. -/
def conj (M L : Tvs R) : Tvs R := List.map (fun p ↦ (M.vec p.1, p.2)) L

lemma vec_append (L M : Tvs R) (n : Vec R) : vec (L ++ M) n = L.vec (M.vec n) := by
  induction L with
  | nil => rfl
  | cons p L ih => exact congrArg (Vec.transv p.1 p.2) ih

lemma biv_append (L M : Tvs R) (A : Biv R) : biv (L ++ M) A = L.biv (M.biv A) := by
  induction L with
  | nil => rfl
  | cons p L ih => exact congrArg (Biv.transv p.1 p.2) ih

lemma inv_vec (L : Tvs R) (n : Vec R) : L.inv.vec (L.vec n) = n := by
  induction L generalizing n with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, s⟩ := p
    change vec (inv L ++ [(a, -s)]) (Vec.transv a s (vec L n)) = n
    rw [vec_append]
    change vec (inv L) (Vec.transv a (-s) (Vec.transv a s (vec L n))) = n
    rw [Vec.transv_neg, ih]

lemma inv_biv (L : Tvs R) (A : Biv R) : L.inv.biv (L.biv A) = A := by
  induction L generalizing A with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, s⟩ := p
    change biv (inv L ++ [(a, -s)]) (Biv.transv a s (biv L A)) = A
    rw [biv_append]
    change biv (inv L) (Biv.transv a (-s) (Biv.transv a s (biv L A))) = A
    rw [Biv.transv_neg, ih]

lemma vec_inv (L : Tvs R) (n : Vec R) : L.vec (L.inv.vec n) = n := by
  induction L generalizing n with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, s⟩ := p
    change Vec.transv a s (vec L (vec (inv L ++ [(a, -s)]) n)) = n
    rw [vec_append, ih]
    have k := Vec.transv_neg a (-s) n
    rwa [neg_neg] at k

lemma biv_inv (L : Tvs R) (A : Biv R) : L.biv (L.inv.biv A) = A := by
  induction L generalizing A with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, s⟩ := p
    change Biv.transv a s (biv L (biv (inv L ++ [(a, -s)]) A)) = A
    rw [biv_append, ih]
    have k := Biv.transv_neg a (-s) A
    rwa [neg_neg] at k

lemma act_biv (L : Tvs R) (A : Biv R) (n : Vec R) : act (L.biv A) (L.vec n) = L.vec (act A n) := by
  induction L with
  | nil => rfl
  | cons p L ih => exact (act_transv _ _ _ _).trans (congrArg (Vec.transv p.1 p.2) ih)

lemma vec_zero (L : Tvs R) : L.vec Vec.zero = Vec.zero := by
  induction L with
  | nil => rfl
  | cons p L ih => exact (congrArg (Vec.transv p.1 p.2) ih).trans (transv_zero _ _)

lemma transv_bzero (a : Vec R) (s : R) : Biv.transv a s Biv.zero = Biv.zero := by
  ext <;> simp only [Biv.transv, comb, wedge, act, Biv.zero] <;> ring

lemma isProj (L : Tvs R) {A : Biv R} (h : IsProj A) : IsProj (L.biv A) := by
  induction L with
  | nil => exact h
  | cons p L ih =>
    exact ⟨(tr_transv _ _ _).trans ih.tr, by
      change sharp (Biv.transv _ _ _) = _
      rw [sharp_transv, ih.sharp, transv_bzero]⟩

lemma transv_lin (a : Vec R) (s r : R) (x : Vec R) (r' : R) (y : Vec R) (r'' : R) (z : Vec R) :
    Vec.transv a s (lin r x r' y r'' z) =
      lin r (Vec.transv a s x) r' (Vec.transv a s y) r'' (Vec.transv a s z) := by
  ext <;> simp only [Vec.transv, lin, form] <;> ring

lemma vec_lin (L : Tvs R) (r : R) (x : Vec R) (r' : R) (y : Vec R) (r'' : R) (z : Vec R) :
    L.vec (lin r x r' y r'' z) = lin r (L.vec x) r' (L.vec y) r'' (L.vec z) := by
  induction L with
  | nil => rfl
  | cons p L ih => exact (congrArg (Vec.transv p.1 p.2) ih).trans (transv_lin _ _ _ _ _ _ _ _)

lemma transv_transv (c : Vec R) (r : R) (a : Vec R) (s : R) (n : Vec R) :
    Vec.transv c r (Vec.transv a s n) = Vec.transv (Vec.transv c r a) s (Vec.transv c r n) := by
  ext <;> simp only [Vec.transv, lin, form] <;> ring

lemma transv_comb (a : Vec R) (s r : R) (A : Biv R) (r' : R) (B : Biv R) (r'' : R) (C : Biv R) :
    Biv.transv a s (comb r A r' B r'' C) =
      comb r (Biv.transv a s A) r' (Biv.transv a s B) r'' (Biv.transv a s C) := by
  ext <;> simp only [Biv.transv, comb, wedge, act] <;> ring

lemma transv_transv' (c : Vec R) (r : R) (a : Vec R) (s : R) (A : Biv R) :
    Biv.transv c r (Biv.transv a s A) = Biv.transv (Vec.transv c r a) s (Biv.transv c r A) := by
  change Biv.transv c r (comb _ _ _ _ _ _) = comb _ _ _ _ _ _
  rw [transv_comb, transv_wedge, act_transv]

lemma vec_transv (L : Tvs R) (a : Vec R) (s : R) (n : Vec R) :
    L.vec (Vec.transv a s n) = Vec.transv (L.vec a) s (L.vec n) := by
  induction L with
  | nil => rfl
  | cons p L ih => exact (congrArg (Vec.transv p.1 p.2) ih).trans (transv_transv _ _ _ _ _)

lemma biv_transv (L : Tvs R) (a : Vec R) (s : R) (A : Biv R) :
    L.biv (Biv.transv a s A) = Biv.transv (L.vec a) s (L.biv A) := by
  induction L with
  | nil => rfl
  | cons p L ih => exact (congrArg (Biv.transv p.1 p.2) ih).trans (transv_transv' _ _ _ _ _)

lemma vec_vec (M L : Tvs R) (n : Vec R) : M.vec (L.vec n) = (conj M L).vec (M.vec n) := by
  induction L with
  | nil => rfl
  | cons p L ih => exact (vec_transv _ _ _ _).trans (congrArg (Vec.transv (M.vec p.1) p.2) ih)

lemma biv_biv (M L : Tvs R) (A : Biv R) : M.biv (L.biv A) = (conj M L).biv (M.biv A) := by
  induction L with
  | nil => rfl
  | cons p L ih => exact (biv_transv _ _ _ _).trans (congrArg (Biv.transv (M.vec p.1) p.2) ih)

lemma map_transv (f : R →+* T) (a : Vec R) (s : R) (n : Vec R) :
    (Vec.transv a s n).map f = Vec.transv (a.map f) (f s) (n.map f) := by
  ext <;> simp only [Vec.transv, Vec.map, lin, form, map_add, map_sub, map_mul, map_one, map_zero]

lemma map_transv' (f : R →+* T) (a : Vec R) (s : R) (A : Biv R) :
    (Biv.transv a s A).map f = Biv.transv (a.map f) (f s) (A.map f) := by
  ext <;> simp only [Biv.transv, Biv.map, Vec.map, comb, wedge, act, map_add, map_sub, map_mul,
    map_neg, map_one, map_zero]

lemma map_vec (f : R →+* T) (L : Tvs R) (n : Vec R) :
    (L.vec n).map f = (L.map f).vec (n.map f) := by
  induction L with
  | nil => rfl
  | cons p L ih => exact (map_transv _ _ _ _).trans (congrArg (Vec.transv (p.1.map f) (f p.2)) ih)

lemma map_biv (f : R →+* T) (L : Tvs R) (A : Biv R) :
    (L.biv A).map f = (L.map f).biv (A.map f) := by
  induction L with
  | nil => rfl
  | cons p L ih => exact (map_transv' _ _ _ _).trans (congrArg (Biv.transv (p.1.map f) (f p.2)) ih)

lemma map_inv (f : R →+* T) (L : Tvs R) : L.inv.map f = (L.map f).inv := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨a, s⟩ := p
    change map f (inv L ++ [(a, -s)]) = inv (map f L) ++ [(a.map f, -f s)]
    rw [← ih]
    simp [map]

/-- Vectors are determined by their image. -/
lemma vec_eq_zero (L : Tvs R) {n : Vec R} (h : L.vec n = Vec.zero) : n = Vec.zero := by
  rw [← inv_vec L n, h, vec_zero]

end Tvs

/-! ## The map `κ` -/

/-- The second basis vector. -/
def e₂ : Vec R := ⟨0, 1, 0, 0, 0, 0⟩

lemma map_e₂ (f : R →+* T) : (e₂ : Vec R).map f = e₂ := by
  ext <;> simp only [e₂, Vec.map, map_one, map_zero]

lemma map_lin (f : R →+* T) (r : R) (x : Vec R) (s : R) (y : Vec R) (t : R) (z : Vec R) :
    (lin r x s y t z).map f = lin (f r) (x.map f) (f s) (y.map f) (f t) (z.map f) := by
  ext <;> simp only [Vec.map, lin, map_add, map_mul]

/-- The isometry `n ↦ n + s (ω(n,a) b + ω(n,b) a)`, for orthogonal `a` and `b`. -/
def el (a b : Vec R) (s : R) : Tvs R := [(lin 1 a 1 b 0 a, -s), (a, s), (b, s)]

lemma map_el (f : R →+* T) (a b : Vec R) (s : R) :
    (el a b s).map f = el (a.map f) (b.map f) (f s) := by
  simp only [el, Tvs.map, List.map, map_lin, map_one, map_zero, map_neg]

lemma conj_el (M : Tvs R) (a b : Vec R) (s : R) :
    Tvs.conj M (el a b s) = el (M.vec a) (M.vec b) s := by
  simp only [el, Tvs.conj, List.map, Tvs.vec_lin]

/-- The isometry `u_x h_g`. -/
def iso (g x : Vec R) : Tvs R := el e₁ x 1 ++ el e₂ g (-1)

/-- The bivector `κ(e, g, x) = u_x h_g e`. -/
def kap (e : Biv R) (g x : Vec R) : Biv R := (iso g x).biv e

lemma map_e₁' (f : R →+* T) : (e₁ : Vec R).map f = e₁ := by
  ext <;> simp only [e₁, Vec.map, map_one, map_zero]

lemma map_iso (f : R →+* T) (g x : Vec R) : (iso g x).map f = iso (g.map f) (x.map f) := by
  have h : (iso g x).map f = (el e₁ x 1).map f ++ (el e₂ g (-1)).map f := List.map_append ..
  rw [h, map_el, map_el, map_e₁', map_e₂, map_neg, map_one]
  rfl

lemma map_kap (f : R →+* T) (e : Biv R) (g x : Vec R) :
    (kap e g x).map f = kap (e.map f) (g.map f) (x.map f) := by
  rw [kap, Tvs.map_biv, map_iso]
  rfl

/-- The points `(e, g, x)`: a projection to a plane inside `K`, and two vectors of the plane. -/
structure IsLinePt (e : Biv R) (g x : Vec R) : Prop where
  /-- `e` is a projection. -/
  proj : IsProj e
  /-- The plane is orthogonal to the first basis vector. -/
  h₁ : act e e₁ = Vec.zero
  /-- The plane is orthogonal to the second basis vector. -/
  h₂ : act e e₂ = Vec.zero
  /-- `g` lies in the plane. -/
  hg : act e g = g
  /-- `x` lies in the plane. -/
  hx : act e x = x

lemma IsLinePt.map (f : R →+* T) {e : Biv R} {g x : Vec R} (h : IsLinePt e g x) :
    IsLinePt (e.map f) (g.map f) (x.map f) where
  proj := h.proj.map f
  h₁ := by rw [← map_e₁' f, ← map_act, h.h₁, map_vzero]
  h₂ := by rw [← map_e₂ f, ← map_act, h.h₂, map_vzero]
  hg := by rw [← map_act, h.hg]
  hx := by rw [← map_act, h.hx]

/-- The bivector of a plane inside `K` is a bivector of `K`. -/
lemma eq_ofK {e : Biv R} (h₁ : act e e₁ = Vec.zero) (h₂ : act e e₂ = Vec.zero) :
    e = Biv.ofK e.a34 e.a35 e.a36 e.a45 e.a46 e.a56 := by
  simp only [act, e₁, Vec.zero, Vec.ext_iff] at h₁
  simp only [act, e₂, Vec.zero, Vec.ext_iff] at h₂
  obtain ⟨a, -, b, c, d, k⟩ := h₁
  obtain ⟨-, -, b', c', d', k'⟩ := h₂
  ext <;> simp only [Biv.ofK]
  · linear_combination a
  · linear_combination b'
  · linear_combination c'
  · linear_combination d'
  · linear_combination k'
  · linear_combination -b
  · linear_combination -c
  · linear_combination -d
  · linear_combination -k

/-- The vectors of a plane inside `K` are vectors of `K`. -/
lemma eq_ofK_vec {e : Biv R} (h₁ : act e e₁ = Vec.zero) (h₂ : act e e₂ = Vec.zero) {g : Vec R}
    (hg : act e g = g) : g = Vec.ofK g.x3 g.x4 g.x5 g.x6 := by
  rw [eq_ofK h₁ h₂] at hg
  simp only [act, Biv.ofK, Vec.ext_iff] at hg
  obtain ⟨a, b, -⟩ := hg
  ext <;> simp only [Vec.ofK]
  · linear_combination -a
  · linear_combination -b

lemma kap_isProj {e : Biv R} (h : IsProj e) (g x : Vec R) : IsProj (kap e g x) := Tvs.isProj _ h

/-- `u_x h_g` carries the orthogonal complement of the plane of `e` to that of `κ(e, g, x)`. -/
lemma act_kap_iso {e : Biv R} {n : Vec R} (h : act e n = Vec.zero) (g x : Vec R) :
    act (kap e g x) ((iso g x).vec n) = Vec.zero := by
  rw [kap, Tvs.act_biv, h, Tvs.vec_zero]

lemma form_lin (a : Vec R) (r : R) (x : Vec R) (s : R) (y : Vec R) (t : R) (z : Vec R) :
    form a (lin r x s y t z) = r * form a x + s * form a y + t * form a z := by
  simp only [form, lin]; ring

lemma form_lin_left (a : Vec R) (r : R) (x : Vec R) (s : R) (y : Vec R) (t : R) (z : Vec R) :
    form (lin r x s y t z) a = r * form x a + s * form y a + t * form z a := by
  simp only [form, lin]; ring

lemma form_self (a : Vec R) : form a a = 0 := by simp only [form]; ring

lemma form_swap (a b : Vec R) : form a b = -form b a := by simp only [form]; ring

/-- The formula for the isometry of two orthogonal vectors. -/
lemma vec_el {a b : Vec R} (h : form a b = 0) (s : R) (n : Vec R) :
    (el a b s).vec n = lin 1 n (-s * form a n) b (-s * form b n) a := by
  have h' : form b a = 0 := by rw [form_swap, h, neg_zero]
  change Vec.transv _ _ (Vec.transv a s (Vec.transv b s n)) = _
  have k₁ : Vec.transv a s (Vec.transv b s n) =
      lin 1 n (s * form b n) b (s * form a n) a := by
    unfold Vec.transv
    rw [form_lin, h]
    ext <;> simp only [lin] <;> ring
  rw [k₁]
  unfold Vec.transv
  simp only [form_lin, form_lin_left, h, h', form_self]
  ext <;> simp only [lin] <;> ring

/-- `h_g` and `u_x` on a vector, for `g` and `x` in `K`. -/
lemma vec_iso {g : Vec R} (x : Vec R) (h : form e₂ g = 0) (n : Vec R) :
    (iso g x).vec n = (el e₁ x 1).vec (lin 1 n (form e₂ n) g (form g n) e₂) := by
  rw [iso, Tvs.vec_append, vec_el h]
  simp only [neg_neg, one_mul]

lemma vec_u {x : Vec R} (h : form e₁ x = 0) (n : Vec R) :
    (el e₁ x 1).vec n = lin 1 n (-form e₁ n) x (-form x n) e₁ := by
  rw [vec_el h]
  simp only [neg_mul, one_mul]

lemma iso_e₁ (a b c d a' b' c' d' : R) : (iso (Vec.ofK a b c d) (Vec.ofK a' b' c' d')).vec
    (lin 1 e₁ 1 (Vec.ofK a b c d) 0 e₁) = e₁ := by
  have h₁ : form (e₂ : Vec R) (Vec.ofK a b c d) = 0 := by simp only [form, e₂, Vec.ofK]; ring
  have h₂ : form (e₁ : Vec R) (Vec.ofK a' b' c' d') = 0 := by simp only [form, e₁, Vec.ofK]; ring
  have k : lin 1 (lin 1 e₁ 1 (Vec.ofK a b c d) 0 e₁) (form e₂ (lin 1 e₁ 1 (Vec.ofK a b c d) 0 e₁))
      (Vec.ofK a b c d) (form (Vec.ofK a b c d) (lin 1 e₁ 1 (Vec.ofK a b c d) 0 e₁)) e₂ = e₁ := by
    ext <;> simp only [lin, form, e₁, e₂, Vec.ofK] <;> ring
  rw [vec_iso _ h₁, k, vec_u h₂]
  ext <;> simp only [lin, form, e₁, Vec.ofK] <;> ring

lemma iso_g (a b c d a' b' c' d' : R) : (iso (Vec.ofK a b c d) (Vec.ofK a' b' c' d')).vec
    (Vec.ofK a b c d) = lin 1 (Vec.ofK a b c d) (form (Vec.ofK a b c d) (Vec.ofK a' b' c' d')) e₁
      0 e₁ := by
  have h₁ : form (e₂ : Vec R) (Vec.ofK a b c d) = 0 := by simp only [form, e₂, Vec.ofK]; ring
  have h₂ : form (e₁ : Vec R) (Vec.ofK a' b' c' d') = 0 := by simp only [form, e₁, Vec.ofK]; ring
  have k : lin 1 (Vec.ofK a b c d) (form e₂ (Vec.ofK a b c d))
      (Vec.ofK a b c d) (form (Vec.ofK a b c d) (Vec.ofK a b c d)) e₂ = Vec.ofK a b c d := by
    rw [h₁, form_self]
    ext <;> simp only [lin, Vec.ofK] <;> ring
  rw [vec_iso _ h₁, k, vec_u h₂]
  ext <;> simp only [lin, form, e₁, Vec.ofK] <;> ring

/-- The image of the first basis vector under `κ(e, g, x)` is `g + ω(g,x) ℓ`. -/
lemma act_kap_e₁ {e : Biv R} {g x : Vec R} (h : IsLinePt e g x) :
    act (kap e g x) e₁ = lin 1 g (form g x) e₁ 0 e₁ := by
  have hg := eq_ofK_vec h.h₁ h.h₂ h.hg
  have hx := eq_ofK_vec h.h₁ h.h₂ h.hx
  have k₁ : (iso g x).vec (lin 1 e₁ 1 g 0 e₁) = e₁ := by rw [hg, hx]; exact iso_e₁ ..
  have k₂ : (iso g x).vec g = lin 1 g (form g x) e₁ 0 e₁ := by
    have k := iso_g g.x3 g.x4 g.x5 g.x6 x.x3 x.x4 x.x5 x.x6
    rwa [← hg, ← hx] at k
  have k₃ : act e (lin 1 e₁ 1 g 0 e₁) = g := by
    have k : act e (lin 1 e₁ 1 g 0 e₁) = lin 1 (act e e₁) 1 (act e g) 0 e₁ := by
      ext <;> simp only [act, lin] <;> ring
    rw [k, h.h₁, h.hg]
    ext <;> simp only [lin, Vec.zero] <;> ring
  have k := Tvs.act_biv (iso g x) e (lin 1 e₁ 1 g 0 e₁)
  rwa [k₁, k₃, k₂] at k

lemma act_wedge' (x y v : Vec R) : act (wedge x y) v = lin (form x v) y (-form y v) x 0 x := by
  ext <;> simp only [act, wedge, lin, form] <;> ring

lemma act_lin (A : Biv R) (r : R) (x : Vec R) (s : R) (y : Vec R) (t : R) (z : Vec R) :
    act A (lin r x s y t z) = lin r (act A x) s (act A y) t (act A z) := by
  ext <;> simp only [act, lin] <;> ring

/-- `h_g` on the bivector of a plane that contains `g`. -/
lemma biv_h {e : Biv R} {g x : Vec R} (h : IsLinePt e g x) :
    (el e₂ g (-1)).biv e = comb 1 e 1 (wedge g e₂) 0 e := by
  have k₁ : Biv.transv g (-1) e = e := by
    rw [Biv.transv, h.hg]
    ext <;> simp only [comb, wedge] <;> ring
  have k₂ : Biv.transv e₂ (-1) e = e := by
    rw [Biv.transv, h.h₂]
    ext <;> simp only [comb, wedge, Vec.zero] <;> ring
  change Biv.transv _ _ (Biv.transv e₂ (-1) (Biv.transv g (-1) e)) = _
  rw [k₁, k₂, Biv.transv, act_lin, h.h₂, h.hg]
  ext <;> simp only [comb, wedge, lin, e₂, Vec.zero] <;> ring

/-- `u_x` on `e + g ∧ m`. -/
lemma biv_u {e : Biv R} {g x : Vec R} (h : IsLinePt e g x) :
    (el e₁ x 1).biv (comb 1 e 1 (wedge g e₂) 0 e) = comb 1 (comb 1 e 1 (wedge e₁ x) 0 e) 1
      (wedge (lin 1 g (form g x) e₁ 0 e₁) (lin 1 e₂ (-1) x 0 e₁)) 0 e := by
  have hg := eq_ofK_vec h.h₁ h.h₂ h.hg
  have hx := eq_ofK_vec h.h₁ h.h₂ h.hx
  have f₁ : form e₂ x = 0 := by rw [hx]; simp only [form, e₂, Vec.ofK]; ring
  have f₂ : form e₁ x = 0 := by rw [hx]; simp only [form, e₁, Vec.ofK]; ring
  have f₃ : form x e₁ = 0 := by rw [form_swap, f₂, neg_zero]
  have f₄ : form g e₁ = 0 := by rw [hg]; simp only [form, e₁, Vec.ofK]; ring
  have f₅ : form (e₂ : Vec R) e₁ = -1 := by simp only [form, e₁, e₂]; ring
  have a₁ : act (comb 1 e 1 (wedge g e₂) 0 e) x = lin 1 x (form g x) e₂ 0 x := by
    rw [act_comb, h.hx, act_wedge', f₁]
    ext <;> simp only [lin] <;> ring
  have a₂ : act (comb 1 e 1 (wedge g e₂) 0 e) e₁ = g := by
    rw [act_comb, h.h₁, act_wedge', f₄, f₅]
    ext <;> simp only [lin, Vec.zero] <;> ring
  generalize hθ : form g x = θ at a₁ ⊢
  generalize hM : comb 1 e 1 (wedge g e₂) 0 e = M at a₁ a₂ ⊢
  -- the first transvection
  let M₁ : Biv R := comb 1 M (-θ) (wedge x e₂) 0 M
  have k₁ : Biv.transv x 1 M = M₁ := by
    rw [Biv.transv, a₁]
    ext <;> simp only [M₁, comb, wedge, lin] <;> ring
  have b₁ : act M₁ x = lin 1 x θ e₂ 0 x := by
    rw [act_comb, a₁, act_wedge', form_self, f₁]
    ext <;> simp only [lin] <;> ring
  have b₂ : act M₁ e₁ = lin 1 g (-θ) x 0 x := by
    rw [act_comb, a₂, act_wedge', f₃, f₅]
    ext <;> simp only [lin] <;> ring
  -- the second
  let M₂ : Biv R := comb 1 M₁ (-1) (wedge e₁ (lin 1 g (-θ) x 0 x)) 0 M
  have k₂ : Biv.transv e₁ 1 M₁ = M₂ := by
    rw [Biv.transv, b₂]
    ext <;> simp only [M₂, comb] <;> ring
  have c₁ : act M₂ x = lin 1 x θ e₂ θ e₁ := by
    rw [act_comb, b₁, act_wedge', form_lin_left, hθ, form_self, f₂]
    ext <;> simp only [lin] <;> ring
  have c₂ : act M₂ e₁ = lin 1 g (-θ) x 0 x := by
    rw [act_comb, b₂, act_wedge', form_lin_left, f₄, f₃, form_self]
    ext <;> simp only [lin] <;> ring
  change Biv.transv _ _ (Biv.transv e₁ 1 (Biv.transv x 1 M)) = _
  rw [k₁, k₂, Biv.transv, act_lin, c₁, c₂]
  subst hM
  ext <;> simp only [M₂, M₁, comb, wedge, lin] <;> ring

/-- *The explicit formula for `κ`.* -/
lemma kap_eq {e : Biv R} {g x : Vec R} (h : IsLinePt e g x) : kap e g x =
    comb (1 - form g x) (comb 1 e 1 (wedge e₁ x) 0 e) 1
      (wedge (lin 1 g (form g x) e₁ 0 e₁) e₂) 0 e := by
  have hw := h.proj.wedge_eq h.hg h.hx
  rw [kap, iso, Tvs.biv_append, biv_h h, biv_u h]
  have w : comb 1 (comb 1 e 1 (wedge e₁ x) 0 e) 1
      (wedge (lin 1 g (form g x) e₁ 0 e₁) (lin 1 e₂ (-1) x 0 e₁)) 0 e =
      comb 1 (comb 1 e (1 - form g x) (wedge e₁ x) 1 (wedge (lin 1 g (form g x) e₁ 0 e₁) e₂)) (-1)
        (wedge g x) 0 e := by
    ext <;> simp only [comb, wedge, lin] <;> ring
  rw [w, hw]
  ext <;> simp only [comb] <;> ring

end AtlasOfSpheres.OP2.Symplectic
