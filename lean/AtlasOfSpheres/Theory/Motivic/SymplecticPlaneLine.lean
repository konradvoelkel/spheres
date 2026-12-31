import AtlasOfSpheres.Theory.Motivic.SymplecticPlane

/-!
# The quaternionic line in the quaternionic plane

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib only,
no `sorry`, no axioms beyond the standard three.

`U = H ⊕ K` with `H` spanned by the first two basis vectors `ℓ`, `m`. The *line* is the scheme of
projections `e'` to nondegenerate planes inside `K`. For `g`, `x` in the plane of `e'` and
`θ = ω(g,x)`, the isometries `h_g` and `u_x` carry `e'` to the projection
$$`κ(e',g,x) = (1-θ)\,e' + (1-θ)\, ℓ ∧ x + g ∧ m + θ\, ℓ ∧ m.`

Main result: `kappaEquiv`, the map `κ` is a bijection from the triples with `1 - θ` a unit to the
projections `e` with `1 - e₁₂` a unit. So it is an open immersion, and an open neighbourhood of the
locus `g = 0`, over every commutative ring.
-/

namespace AtlasOfSpheres.OP2.Symplectic

open Vec (form smul lin)
open Biv (comb wedge act tr sharp unit)

variable {R : Type*} [CommRing R]

/-- A bivector of `K`. -/
def Biv.ofK (a b c d e f : R) : Biv R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, a, b, c, d, e, f⟩

/-- A vector of `K`. -/
def Vec.ofK (a b c d : R) : Vec R := ⟨0, 0, a, b, c, d⟩

/-- The equations of the line: the bivector `(a, …, f)` of `K` has trace one and Pfaffian zero. -/
def IsLine (a b c d e f : R) : Prop := a + f = 1 ∧ a * f - b * e + c * d = 0

/-- The points of the line are projections. -/
lemma IsLine.isProj {a b c d e f : R} (h : IsLine a b c d e f) :
    IsProj (Biv.ofK a b c d e f) where
  tr := by simp only [tr, Biv.ofK]; linear_combination h.1
  sharp := by
    ext <;> simp only [sharp, Biv.ofK, Biv.zero]
    · linear_combination h.2
    all_goals ring

/-- The square of the action on bivectors: `(A g) ∧ (A x) = ω(A g, x) A - A♯ × (g ∧ x)`, the
product `×` being the polarization of the adjoint. -/
lemma wedge_act_act (A : Biv R) (g x : Vec R) :
    wedge (act A g) (act A x) = comb (form (act A g) x) A (-1)
      (comb 1 (sharp (comb 1 (sharp A) 1 (wedge g x) 0 A)) (-1) (sharp (sharp A)) (-1)
        (sharp (wedge g x))) 0 A := by
  ext <;> simp only [wedge, act, comb, form, sharp] <;> ring

/-- Two vectors of the plane of a projection `e` satisfy `g ∧ x = ω(g,x) e`. -/
lemma IsProj.wedge_eq {e : Biv R} (h : IsProj e) {g x : Vec R} (hg : act e g = g)
    (hx : act e x = x) : wedge g x = comb (form g x) e 0 e 0 e := by
  have k := wedge_act_act e g x
  rw [h.sharp, hg, hx] at k
  refine k.trans ?_
  ext <;> simp only [comb, Biv.sharp, Biv.wedge, Biv.zero] <;> ring

/-- The data of `κ`: a point of the line and two vectors `g`, `x` of its plane, all in
coordinates of `K`, with `1 - ω(g,x)` a unit. -/
@[ext]
structure KappaData (R : Type*) [CommRing R] where
  /-- The bivector of `K`. -/
  (a b c d e f : R)
  /-- The vector `g`. -/
  (g3 g4 g5 g6 : R)
  /-- The vector `x`. -/
  (x3 x4 x5 x6 : R)
  /-- The inverse of `1 - ω(g,x)`. -/
  i : R
  /-- The bivector is a point of the line. -/
  line : IsLine a b c d e f
  /-- `g` lies in the plane. -/
  hg : act (Biv.ofK a b c d e f) (Vec.ofK g3 g4 g5 g6) = Vec.ofK g3 g4 g5 g6
  /-- `x` lies in the plane. -/
  hx : act (Biv.ofK a b c d e f) (Vec.ofK x3 x4 x5 x6) = Vec.ofK x3 x4 x5 x6
  /-- `1 - ω(g,x)` is a unit. -/
  hi : i * (1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) = 1

/-- `ω(g,x)`. -/
def KappaData.θ (p : KappaData R) : R := p.g3 * p.x4 - p.g4 * p.x3 + p.g5 * p.x6 - p.g6 * p.x5

/-- The projection `κ(e',g,x)`. -/
def KappaData.toBiv (p : KappaData R) : Biv R where
  a12 := p.θ
  a13 := (1 - p.θ) * p.x3
  a14 := (1 - p.θ) * p.x4
  a15 := (1 - p.θ) * p.x5
  a16 := (1 - p.θ) * p.x6
  a23 := -p.g3
  a24 := -p.g4
  a25 := -p.g5
  a26 := -p.g6
  a34 := (1 - p.θ) * p.a
  a35 := (1 - p.θ) * p.b
  a36 := (1 - p.θ) * p.c
  a45 := (1 - p.θ) * p.d
  a46 := (1 - p.θ) * p.e
  a56 := (1 - p.θ) * p.f

/-- `κ` takes values in the projections. -/
theorem KappaData.isProj (p : KappaData R) : IsProj p.toBiv := by
  have hw := p.line.isProj.wedge_eq p.hg p.hx
  obtain ⟨a, b, c, d, e, f, g3, g4, g5, g6, x3, x4, x5, x6, i, ⟨ht, hp⟩, hg, hx, hi⟩ := p
  simp only [act, Biv.ofK, Vec.ofK, Vec.ext_iff] at hg hx
  simp only [wedge, comb, form, Biv.ofK, Vec.ofK, Biv.ext_iff] at hw
  obtain ⟨-, -, g1, g2, g3', g4'⟩ := hg
  obtain ⟨-, -, y1, y2, y3, y4⟩ := hx
  obtain ⟨-, -, -, -, -, -, -, -, -, w34, w35, w36, w45, w46, w56⟩ := hw
  constructor
  · simp only [tr, KappaData.toBiv, KappaData.θ]
    linear_combination (1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) * ht
  · ext <;> simp only [sharp, KappaData.toBiv, KappaData.θ, Biv.zero]
    · linear_combination (1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) ^ 2 * hp
    · linear_combination (1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) ^ 2 * y1 - (1 - (g3 * x4 -
        g4 * x3 + g5 * x6 - g6 * x5)) ^ 2 * x3 * ht
    · linear_combination (1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) ^ 2 * y2 - (1 - (g3 * x4 -
        g4 * x3 + g5 * x6 - g6 * x5)) ^ 2 * x4 * ht
    · linear_combination (1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) ^ 2 * y3 - (1 - (g3 * x4 -
        g4 * x3 + g5 * x6 - g6 * x5)) ^ 2 * x5 * ht
    · linear_combination (1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) ^ 2 * y4 - (1 - (g3 * x4 -
        g4 * x3 + g5 * x6 - g6 * x5)) ^ 2 * x6 * ht
    · linear_combination -(1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) * g1 + (1 - (g3 * x4 - g4
        * x3 + g5 * x6 - g6 * x5)) * g3 * ht
    · linear_combination -(1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) * g2 + (1 - (g3 * x4 - g4
        * x3 + g5 * x6 - g6 * x5)) * g4 * ht
    · linear_combination -(1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) * g3' + (1 - (g3 * x4 -
        g4 * x3 + g5 * x6 - g6 * x5)) * g5 * ht
    · linear_combination -(1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) * g4' + (1 - (g3 * x4 -
        g4 * x3 + g5 * x6 - g6 * x5)) * g6 * ht
    · linear_combination -(1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) * w56
    · linear_combination (1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) * w35
    · linear_combination (1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) * w36
    · linear_combination (1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) * w45
    · linear_combination (1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) * w46
    · linear_combination -(1 - (g3 * x4 - g4 * x3 + g5 * x6 - g6 * x5)) * w34

/-- The inverse of `κ`: from a projection `e` with `i (1 - e₁₂) = 1`. -/
def KappaData.ofBiv (e : Biv R) (i : R) (h : IsProj e) (hi : i * (1 - e.a12) = 1) :
    KappaData R :=
  have ht : e.a12 + e.a34 + e.a56 = 1 := h.tr
  have hs := h.sharp
  have hθ : -e.a23 * (i * e.a14) - -e.a24 * (i * e.a13) + -e.a25 * (i * e.a16)
      - -e.a26 * (i * e.a15) = e.a12 := by
    simp only [sharp, Biv.zero, Biv.ext_iff] at hs
    obtain ⟨-, -, -, -, -, -, -, -, -, s34, -, -, -, -, s56⟩ := hs
    linear_combination -i * (s34 + s56) + i * e.a12 * ht + e.a12 * hi
  { a := i * e.a34, b := i * e.a35, c := i * e.a36, d := i * e.a45, e := i * e.a46
    f := i * e.a56, g3 := -e.a23, g4 := -e.a24, g5 := -e.a25, g6 := -e.a26
    x3 := i * e.a13, x4 := i * e.a14, x5 := i * e.a15, x6 := i * e.a16, i := i
    line := by
      simp only [sharp, Biv.zero, Biv.ext_iff] at hs
      obtain ⟨s12, -⟩ := hs
      exact ⟨by linear_combination i * ht + hi, by linear_combination i ^ 2 * s12⟩
    hg := by
      simp only [sharp, Biv.zero, Biv.ext_iff] at hs
      obtain ⟨-, -, -, -, -, s23, s24, s25, s26, -⟩ := hs
      ext <;> simp only [act, Biv.ofK, Vec.ofK]
      · ring
      · ring
      · linear_combination -i * s23 - i * e.a23 * ht - e.a23 * hi
      · linear_combination -i * s24 - i * e.a24 * ht - e.a24 * hi
      · linear_combination -i * s25 - i * e.a25 * ht - e.a25 * hi
      · linear_combination -i * s26 - i * e.a26 * ht - e.a26 * hi
    hx := by
      simp only [sharp, Biv.zero, Biv.ext_iff] at hs
      obtain ⟨-, s13, s14, s15, s16, -⟩ := hs
      ext <;> simp only [act, Biv.ofK, Vec.ofK]
      · ring
      · ring
      · linear_combination i ^ 2 * s13 + i ^ 2 * e.a13 * ht + i * e.a13 * hi
      · linear_combination i ^ 2 * s14 + i ^ 2 * e.a14 * ht + i * e.a14 * hi
      · linear_combination i ^ 2 * s15 + i ^ 2 * e.a15 * ht + i * e.a15 * hi
      · linear_combination i ^ 2 * s16 + i ^ 2 * e.a16 * ht + i * e.a16 * hi
    hi := by rw [hθ]; exact hi }

/-- The projections `e` with `1 - e₁₂` a unit, together with its inverse. -/
def KappaImage (R : Type*) [CommRing R] : Type _ :=
  {q : Biv R × R // IsProj q.1 ∧ q.2 * (1 - q.1.a12) = 1}

/-- *`κ` is an open immersion with image the locus where `1 - e₁₂` is a unit*, on points. -/
def kappaEquiv : KappaData R ≃ KappaImage R where
  toFun p := ⟨(p.toBiv, p.i), p.isProj, p.hi⟩
  invFun q := KappaData.ofBiv q.1.1 q.1.2 q.2.1 q.2.2
  left_inv p := by
    have hi : p.i * (1 - p.θ) = 1 := p.hi
    have k (y : R) : p.i * ((1 - p.θ) * y) = y := by rw [← mul_assoc, hi, one_mul]
    ext <;> simp only [KappaData.ofBiv, KappaData.toBiv, k, neg_neg]
  right_inv q := by
    obtain ⟨⟨e, i⟩, h, hi⟩ := q
    have hi : i * (1 - e.a12) = 1 := hi
    have hθ : (KappaData.ofBiv e i h hi).θ = e.a12 := by
      have k : i * (1 - (KappaData.ofBiv e i h hi).θ) = 1 := (KappaData.ofBiv e i h hi).hi
      linear_combination (1 - (KappaData.ofBiv e i h hi).θ) * hi - (1 - e.a12) * k
    have k (y : R) : (1 - e.a12) * (i * y) = y := by linear_combination y * hi
    refine Subtype.ext (Prod.ext ?_ rfl)
    ext <;> simp only [KappaData.toBiv, hθ] <;> simp only [KappaData.ofBiv, k, neg_neg]

end AtlasOfSpheres.OP2.Symplectic
