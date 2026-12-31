import AtlasOfSpheres.Theory.Motivic.SymplecticIsometry

/-!
# The fibres over `ē`, in standard position

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `k₁` be the third basis vector, the first one of `K`. We describe the pairs `(e, n)` with
`ē = k₁` and the quadruples `(e', k₁, x, n')` by free coordinates, and scale these coordinates.
The isometry `tau` of `K` carries `k₁` to a vector with an invertible coordinate.

Main results: `ctrY_one` and `ctrW_one`, the coordinates determine the points, and `tau_k₁`.
-/

universe u

namespace AtlasOfSpheres.OP2.Symplectic

open Vec (form smul lin)
open Biv (comb wedge act tr sharp)

variable {R T : Type u} [CommRing R] [CommRing T]

/-- The first basis vector of `K`. -/
def k₁ : Vec R := ⟨0, 0, 1, 0, 0, 0⟩

lemma map_k₁ (f : R →+* T) : (k₁ : Vec R).map f = k₁ := by
  ext <;> simp only [k₁, Vec.map, map_one, map_zero]

/-! ## Pairs `(e, n)` -/

/-- The bivector `(k₁ + s ℓ) ∧ (r ℓ + m + (1 - s) k₂ + y₅ k₃ + y₆ k₄)`. -/
def stdA (r s y5 y6 : R) : Biv R := wedge ⟨s, 0, 1, 0, 0, 0⟩ ⟨r, 1, 0, 1 - s, y5, y6⟩

/-- The vector of the orthogonal complement with four given coordinates. -/
def stdN (r s y5 y6 n2 n3 n5 n6 : R) : Vec R :=
  ⟨r * n2 - (1 - s) * n3 + y5 * n6 - y6 * n5, n2, n3, -s * n2, n5, n6⟩

lemma map_stdA (f : R →+* T) (r s y5 y6 : R) :
    (stdA r s y5 y6).map f = stdA (f r) (f s) (f y5) (f y6) := by
  rw [stdA, map_wedge]
  simp only [Vec.map, map_one, map_zero, map_sub]
  rfl

lemma map_stdN (f : R →+* T) (r s y5 y6 n2 n3 n5 n6 : R) :
    (stdN r s y5 y6 n2 n3 n5 n6).map f =
      stdN (f r) (f s) (f y5) (f y6) (f n2) (f n3) (f n5) (f n6) := by
  ext <;> simp only [stdN, Vec.map, map_add, map_sub, map_mul, map_neg, map_one]

lemma stdA_isProj (r s y5 y6 : R) : IsProj (stdA r s y5 y6) := by
  constructor
  · simp only [tr, stdA, wedge]; ring
  · ext <;> simp only [sharp, stdA, wedge, Biv.zero] <;> ring

lemma act_stdA_e₁ (r s y5 y6 : R) : act (stdA r s y5 y6) e₁ = lin 1 k₁ s e₁ 0 e₁ := by
  ext <;> simp only [act, stdA, wedge, lin, e₁, k₁] <;> ring

lemma act_stdA_stdN (r s y5 y6 n2 n3 n5 n6 : R) :
    act (stdA r s y5 y6) (stdN r s y5 y6 n2 n3 n5 n6) = Vec.zero := by
  ext <;> simp only [act, stdA, stdN, wedge, Vec.zero] <;> ring

/-- Scaling of the coordinates of a pair. -/
def ctrY (t : R) (p : Biv R × Vec R) : Biv R × Vec R :=
  (stdA (-(t * p.1.a13)) (t * p.1.a12) (t * p.1.a35) (t * p.1.a36),
    stdN (-(t * p.1.a13)) (t * p.1.a12) (t * p.1.a35) (t * p.1.a36) p.2.x2 p.2.x3 p.2.x5 p.2.x6)

lemma map_ctrY (f : R →+* T) (t : R) (p : Biv R × Vec R) :
    ((ctrY t p).1.map f, (ctrY t p).2.map f) = ctrY (f t) (p.1.map f, p.2.map f) := by
  simp only [ctrY, map_stdA, map_stdN, map_neg, map_mul]
  rfl

/-- The coordinates determine a pair `(e, n)` with `ē = k₁`. -/
lemma ctrY_one {e : Biv R} {n : Vec R} (h : IsProj e) (h₁ : act e e₁ = lin 1 k₁ e.a12 e₁ 0 e₁)
    (hn : act e n = Vec.zero) : ctrY 1 (e, n) = (e, n) := by
  have ht := h.tr
  have hs := h.sharp
  simp only [act, lin, e₁, k₁, Vec.ext_iff] at h₁
  simp only [sharp, Biv.zero, Biv.ext_iff] at hs
  simp only [tr] at ht
  obtain ⟨-, -, a23, a24, a25, a26⟩ := h₁
  replace a23 : e.a23 = -1 := by linear_combination -a23
  replace a24 : e.a24 = 0 := by linear_combination -a24
  replace a25 : e.a25 = 0 := by linear_combination -a25
  replace a26 : e.a26 = 0 := by linear_combination -a26
  obtain ⟨-, -, -, -, -, s23, -, s25, s26, -, s35, s36, -, -, s56⟩ := hs
  rw [a23, a25, a26] at s23
  rw [a23, a24, a25] at s25
  rw [a23, a24, a26] at s26
  rw [a23, a25] at s35
  rw [a23, a26] at s36
  rw [a23, a24] at s56
  have a56 : e.a56 = 0 := by linear_combination s23
  have a45 : e.a45 = 0 := by linear_combination s25
  have a46 : e.a46 = 0 := by linear_combination s26
  have a34 : e.a34 = 1 - e.a12 := by linear_combination ht - a56
  have a15 : e.a15 = e.a12 * e.a35 := by linear_combination s35
  have a16 : e.a16 = e.a12 * e.a36 := by linear_combination s36
  have a14 : e.a14 = e.a12 * (1 - e.a12) := by linear_combination -s56 + e.a12 * a34
  simp only [act, Vec.zero, Vec.ext_iff] at hn
  obtain ⟨-, n4, n1, -⟩ := hn
  rw [a23, a24, a25, a26] at n4
  rw [a23, a34] at n1
  refine Prod.ext ?_ ?_
  · ext <;> simp only [ctrY, stdA, wedge]
    · ring
    · ring
    · linear_combination -a14
    · linear_combination -a15
    · linear_combination -a16
    · linear_combination -a23
    · linear_combination -a24
    · linear_combination -a25
    · linear_combination -a26
    · linear_combination -a34
    · ring
    · ring
    · linear_combination -a45
    · linear_combination -a46
    · linear_combination -a56
  · ext <;> simp only [ctrY, stdN]
    · linear_combination -n1
    · linear_combination -n4

/-! ## Quadruples `(e', g, x, n')` -/

/-- The bivector `k₁ ∧ (k₂ + y₅ k₃ + y₆ k₄)`. -/
def stdB (y5 y6 : R) : Biv R := wedge k₁ ⟨0, 0, 0, 1, y5, y6⟩

/-- A vector of the plane of `stdB`. -/
def stdX (y5 y6 x3 x4 : R) : Vec R := ⟨0, 0, x3, x4, x4 * y5, x4 * y6⟩

/-- The vector of the orthogonal complement with four given coordinates. -/
def stdM (y5 y6 n1 n2 n5 n6 : R) : Vec R := ⟨n1, n2, y5 * n6 - y6 * n5, 0, n5, n6⟩

lemma map_stdB (f : R →+* T) (y5 y6 : R) : (stdB y5 y6).map f = stdB (f y5) (f y6) := by
  rw [stdB, map_wedge, map_k₁]
  simp only [Vec.map, map_one, map_zero]
  rfl

lemma map_stdX (f : R →+* T) (y5 y6 x3 x4 : R) :
    (stdX y5 y6 x3 x4).map f = stdX (f y5) (f y6) (f x3) (f x4) := by
  ext <;> simp only [stdX, Vec.map, map_mul, map_zero]

lemma map_stdM (f : R →+* T) (y5 y6 n1 n2 n5 n6 : R) :
    (stdM y5 y6 n1 n2 n5 n6).map f = stdM (f y5) (f y6) (f n1) (f n2) (f n5) (f n6) := by
  ext <;> simp only [stdM, Vec.map, map_mul, map_sub, map_zero]

lemma stdB_isLinePt (y5 y6 x3 x4 : R) : IsLinePt (stdB y5 y6) k₁ (stdX y5 y6 x3 x4) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [tr, stdB, wedge, k₁]; ring
  all_goals ext <;> simp only [sharp, act, stdB, stdX, wedge, e₁, e₂, k₁, Vec.zero, Biv.zero] <;>
    ring

lemma act_stdB_stdM (y5 y6 n1 n2 n5 n6 : R) :
    act (stdB y5 y6) (stdM y5 y6 n1 n2 n5 n6) = Vec.zero := by
  ext <;> simp only [act, stdB, stdM, wedge, k₁, Vec.zero] <;> ring

/-- Scaling of the coordinates of a triple `(e', x, n')`. -/
def ctrW (t : R) (p : Biv R × Vec R × Vec R) : Biv R × Vec R × Vec R :=
  (stdB (t * p.1.a35) (t * p.1.a36),
    stdX (t * p.1.a35) (t * p.1.a36) (t * p.2.1.x3) (t * p.2.1.x4),
    stdM (t * p.1.a35) (t * p.1.a36) p.2.2.x1 p.2.2.x2 p.2.2.x5 p.2.2.x6)

lemma map_ctrW (f : R →+* T) (t : R) (p : Biv R × Vec R × Vec R) :
    ((ctrW t p).1.map f, (ctrW t p).2.1.map f, (ctrW t p).2.2.map f) =
      ctrW (f t) (p.1.map f, p.2.1.map f, p.2.2.map f) := by
  simp only [ctrW, map_stdB, map_stdX, map_stdM, map_mul]
  rfl

/-- The coordinates determine a quadruple `(e', k₁, x, n')`. -/
lemma ctrW_one {e : Biv R} {x n : Vec R} (h : IsLinePt e k₁ x) (hn : act e n = Vec.zero) :
    ctrW 1 (e, x, n) = (e, x, n) := by
  have ht := h.proj.tr
  have he := eq_ofK h.h₁ h.h₂
  have hg := h.hg
  have hx := h.hx
  have hx' := eq_ofK_vec h.h₁ h.h₂ h.hx
  rw [he] at hg hx hn ht
  simp only [tr, Biv.ofK] at ht
  simp only [act, Biv.ofK, k₁, Vec.ext_iff] at hg
  simp only [act, Biv.ofK, Vec.ext_iff] at hx
  simp only [act, Biv.ofK, Vec.zero, Vec.ext_iff] at hn
  obtain ⟨-, -, a34, -, a45, a46⟩ := hg
  replace a34 : e.a34 = 1 := by linear_combination a34
  replace a45 : e.a45 = 0 := by linear_combination -a45
  replace a46 : e.a46 = 0 := by linear_combination -a46
  have a56 : e.a56 = 0 := by linear_combination ht - a34
  obtain ⟨-, -, -, -, x5, x6⟩ := hx
  rw [a45, a56] at x5
  rw [a46, a56] at x6
  obtain ⟨-, -, n3, n4, -⟩ := hn
  rw [a34] at n3
  rw [a34, a45, a46] at n4
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change stdB (1 * e.a35) (1 * e.a36) = e
    rw [he]
    ext <;> simp only [stdB, wedge, Biv.ofK, k₁]
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · ring
    · linear_combination -a34
    · ring
    · ring
    · linear_combination -a45
    · linear_combination -a46
    · linear_combination -a56
  · change stdX (1 * e.a35) (1 * e.a36) (1 * x.x3) (1 * x.x4) = x
    have h1 : x.x1 = 0 := by rw [hx']; rfl
    have h2 : x.x2 = 0 := by rw [hx']; rfl
    ext <;> simp only [stdX]
    · exact h1.symm
    · exact h2.symm
    · ring
    · ring
    · linear_combination x5
    · linear_combination x6
  · ext <;> simp only [ctrW, stdM]
    · linear_combination -n3
    · linear_combination -n4

/-! ## The isometry from `k₁` to a vector of `K` -/

/-- The intermediate vector, for `g` with an invertible coordinate. -/
def midK (i : Fin 4) (g : Vec R) (q : R) : Vec R :=
  match i with
  | 0 => ⟨0, 0, 0, 1, 0, 0⟩
  | 1 => ⟨0, 0, (g.x3 - 1) * q, 1, 0, 0⟩
  | 2 => ⟨0, 0, 0, 1, 0, (1 - g.x3) * q⟩
  | 3 => ⟨0, 0, 0, 1, (g.x3 - 1) * q, 0⟩

/-- The inverse of `ω(g, midK)`. -/
def midKInv (i : Fin 4) (q : R) : R := if i = 0 then q else 1

/-- The coordinates of a vector in `K`. -/
def Vec.crdK (g : Vec R) (i : Fin 4) : R := g.crd (i.natAdd 2)

/-- The isometry of `K` that carries `k₁` to `g`. -/
def tau (i : Fin 4) (g : Vec R) (q : R) : Tvs R :=
  [(lin 1 g (-1) (midK i g q) 0 (midK i g q), midKInv i q),
    (lin 1 (midK i g q) (-1) k₁ 0 k₁, -1)]

lemma map_tau (f : R →+* T) (i : Fin 4) (g : Vec R) (q : R) :
    (tau i g q).map f = tau i (g.map f) (f q) := by
  have h₁ : (midK i g q).map f = midK i (g.map f) (f q) := by
    fin_cases i <;> ext <;> simp only [midK, Vec.map, map_mul, map_sub, map_one, map_zero]
  have h₂ : f (midKInv i q) = midKInv i (f q) := by
    unfold midKInv
    split_ifs <;> simp
  simp only [tau, Tvs.map, List.map, map_lin, h₁, h₂, map_k₁, map_one, map_neg, map_zero]

lemma tau_k₁ {i : Fin 4} {g : Vec R} {q : R} (h : q * g.crdK i = 1) :
    (tau i g q).vec k₁ = g := by
  have a : -1 * form (midK i g q) k₁ = 1 := by
    fin_cases i <;> simp only [midK, form, k₁] <;> ring
  have b : midKInv i q * form g (midK i g q) = 1 := by
    fin_cases i
    · change q * g.x3 = 1 at h
      change q * _ = 1
      simp only [midK, form]
      linear_combination h
    · change q * g.x4 = 1 at h
      change 1 * _ = (1 : R)
      simp only [midK, form]
      linear_combination (1 - g.x3) * h
    · change q * g.x5 = 1 at h
      change 1 * _ = (1 : R)
      simp only [midK, form]
      linear_combination (1 - g.x3) * h
    · change q * g.x6 = 1 at h
      change 1 * _ = (1 : R)
      simp only [midK, form]
      linear_combination (1 - g.x3) * h
  have c {n u : Vec R} {s : R} (hs : s * form n u = 1) :
      Vec.transv (lin 1 n (-1) u 0 u) s u = n := transv_eq hs
  change Vec.transv _ _ (Vec.transv _ _ k₁) = g
  rw [c a, c b]

lemma transv_fix {a v : Vec R} (h : form a v = 0) (s : R) : Vec.transv a s v = v := by
  rw [Vec.transv, h]
  ext <;> simp only [lin] <;> ring

lemma tau_fix {i : Fin 4} {g v : Vec R} {q : R} (h : form g v = 0)
    (h' : form (midK i g q) v = 0) (h'' : form k₁ v = 0) : (tau i g q).vec v = v := by
  have a : form (lin 1 g (-1) (midK i g q) 0 (midK i g q)) v = 0 := by
    rw [form_lin_left, h, h']; ring
  have b : form (lin 1 (midK i g q) (-1) k₁ 0 k₁) v = 0 := by
    rw [form_lin_left, h', h'']; ring
  change Vec.transv _ _ (Vec.transv _ _ v) = v
  rw [transv_fix b, transv_fix a]

lemma tau_e₁ (i : Fin 4) {g : Vec R} (q : R) (h2 : g.x2 = 0) : (tau i g q).vec e₁ = e₁ := by
  refine tau_fix ?_ ?_ ?_
  · simp only [form, e₁, h2]; ring
  · fin_cases i <;> simp only [midK, form, e₁] <;> ring
  · simp only [k₁, form, e₁]; ring

lemma tau_e₂ (i : Fin 4) {g : Vec R} (q : R) (h1 : g.x1 = 0) : (tau i g q).vec e₂ = e₂ := by
  refine tau_fix ?_ ?_ ?_
  · simp only [form, e₂, h1]; ring
  · fin_cases i <;> simp only [midK, form, e₂] <;> ring
  · simp only [k₁, form, e₂]; ring

/-! ## Isometries that fix `ℓ` and `m` -/

/-- Isometries preserve the form. -/
lemma Tvs.form_vec (L : Tvs R) (x y : Vec R) : form (L.vec x) (L.vec y) = form x y := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    refine Eq.trans ?_ ih
    change form (Vec.transv _ _ (vec L x)) (Vec.transv _ _ (vec L y)) = _
    unfold Vec.transv
    simp only [form_lin, form_lin_left, form_self]
    rw [form_swap (vec L x) p.1]
    ring

/-- An isometry that fixes `ℓ` and `m` commutes with `κ`. -/
lemma kap_biv {L : Tvs R} (h₁ : L.vec e₁ = e₁) (h₂ : L.vec e₂ = e₂) (e : Biv R) (g x : Vec R) :
    kap (L.biv e) (L.vec g) (L.vec x) = L.biv (kap e g x) := by
  have k : Tvs.conj L (iso g x) = iso (L.vec g) (L.vec x) := by
    have a : Tvs.conj L (iso g x) = Tvs.conj L (el e₁ x 1) ++ Tvs.conj L (el e₂ g (-1)) :=
      List.map_append ..
    rw [a, conj_el, conj_el, h₁, h₂]
    rfl
  rw [kap, ← k]
  exact (Tvs.biv_biv L (iso g x) e).symm

/-- An isometry that fixes `ℓ` and `m` commutes with the isometries of `κ`. -/
lemma iso_vec {L : Tvs R} (h₁ : L.vec e₁ = e₁) (h₂ : L.vec e₂ = e₂) (g x n : Vec R) :
    (iso (L.vec g) (L.vec x)).vec (L.vec n) = L.vec ((iso g x).vec n) := by
  have k : Tvs.conj L (iso g x) = iso (L.vec g) (L.vec x) := by
    have a : Tvs.conj L (iso g x) = Tvs.conj L (el e₁ x 1) ++ Tvs.conj L (el e₂ g (-1)) :=
      List.map_append ..
    rw [a, conj_el, conj_el, h₁, h₂]
    rfl
  rw [← k]
  exact (Tvs.vec_vec L (iso g x) n).symm

/-- An isometry that fixes `ℓ` and `m` preserves the coordinate `e₁₂`. -/
lemma biv_a12 {L : Tvs R} (h₁ : L.vec e₁ = e₁) (h₂ : L.vec e₂ = e₂) (e : Biv R) :
    (L.biv e).a12 = e.a12 := by
  have k (A : Biv R) : A.a12 = form (act A e₁) e₂ := by
    simp only [form, act, e₁, e₂]; ring
  rw [k, k e, ← Tvs.form_vec L (act e e₁) e₂, ← Tvs.act_biv, h₁, h₂]

/-- The value of `κ` at the base point in standard position. -/
lemma kap_std : kap (stdB 0 0) (k₁ : Vec R) Vec.zero = stdA 0 0 0 0 := by
  have h : IsLinePt (stdB 0 0) (k₁ : Vec R) Vec.zero := by
    have k := stdB_isLinePt (0 : R) 0 0 0
    have e : stdX (0 : R) 0 0 0 = Vec.zero := by
      ext <;> simp only [stdX, Vec.zero] <;> ring
    rwa [e] at k
  rw [kap_eq h]
  ext <;> simp only [comb, wedge, lin, form, stdA, stdB, k₁, e₁, e₂, Vec.zero] <;> ring

/-- The isometry of `κ` at the base point in standard position. -/
lemma iso_std (z1 z2 z5 z6 : R) : (iso k₁ Vec.zero).vec (⟨z1, z2, 0, 0, z5, z6⟩ : Vec R) =
    stdN 0 0 0 0 z2 (-z1) z5 z6 := by
  have h₁ : form (e₂ : Vec R) k₁ = 0 := by simp only [form, e₂, k₁]; ring
  have h₂ : form (e₁ : Vec R) Vec.zero = 0 := by simp only [form, e₁, Vec.zero]; ring
  rw [vec_iso _ h₁, vec_u h₂]
  ext <;> simp only [lin, form, stdN, e₁, e₂, k₁, Vec.zero] <;> ring

end AtlasOfSpheres.OP2.Symplectic
