import AtlasOfSpheres.Theory.Motivic.SymplecticPlane

/-!
# The part `n ≠ 0` of the split Cayley plane

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib only,
no `sorry`, no axioms beyond the standard three.

In the symplectic coordinates of `SymplecticPlane.lean`, the fibre of the plane over a vector `n` is
an affine space of dimension ten, locally in `n`. A symplectic transvection carries a fixed basis
vector to `n`, so it is enough to know the fibre over the first basis vector.

Main results:

* `IsPlane.transv`: a transvection $`x \mapsto x + s\,ω(a,x)\,a` maps the plane to itself.
* `transv_eq`: when `ω(n,u)` is a unit, a transvection carries `u` to `n`.
* `fibreEquiv`: the fibre over a vector `n` with `ω(n,u)` a unit is the fibre over `u`.
* `baseFibreEquiv`: the fibre over the first basis vector is `R¹⁰`.
-/

namespace AtlasOfSpheres.OP2.Symplectic

open Vec (form smul lin)
open Biv (comb wedge act tr sharp unit)

variable {R : Type*} [CommRing R]

/-- The symplectic transvection `x + s ω(a,x) a`. -/
def Vec.transv (a : Vec R) (s : R) (x : Vec R) : Vec R := lin 1 x (s * form a x) a 0 a

/-- The action of the transvection on bivectors: `A - s a ∧ (A a)`. -/
def Biv.transv (a : Vec R) (s : R) (A : Biv R) : Biv R := comb 1 A (-s) (wedge a (act A a)) 0 A

/-- A transvection acts on `n ∧ w` through `n` and `w`. -/
lemma transv_wedge (a : Vec R) (s : R) (n w : Vec R) :
    Biv.transv a s (wedge n w) = wedge (Vec.transv a s n) (Vec.transv a s w) := by
  ext <;> simp only [Biv.transv, Vec.transv, comb, wedge, act, lin, form] <;> ring

/-- A transvection preserves the half-size trace. -/
lemma tr_transv (a : Vec R) (s : R) (A : Biv R) : tr (Biv.transv a s A) = tr A := by
  simp only [Biv.transv, comb, wedge, act, tr]; ring

/-- A transvection commutes with the adjoint. -/
lemma sharp_transv (a : Vec R) (s : R) (A : Biv R) :
    sharp (Biv.transv a s A) = Biv.transv a s (sharp A) := by
  ext <;> simp only [Biv.transv, comb, wedge, act, sharp] <;> ring

/-- A transvection commutes with the action. -/
lemma act_transv (a : Vec R) (s : R) (A : Biv R) (x : Vec R) :
    act (Biv.transv a s A) (Vec.transv a s x) = Vec.transv a s (act A x) := by
  ext <;> simp only [Biv.transv, Vec.transv, comb, wedge, act, lin, form] <;> ring

/-- A transvection fixes zero. -/
lemma transv_zero (a : Vec R) (s : R) : Vec.transv a s Vec.zero = Vec.zero := by
  ext <;> simp only [Vec.transv, lin, form, Vec.zero] <;> ring

/-- The opposite transvection is the inverse, on vectors. -/
lemma Vec.transv_neg (a : Vec R) (s : R) (x : Vec R) :
    Vec.transv a (-s) (Vec.transv a s x) = x := by
  ext <;> simp only [Vec.transv, lin, form] <;> ring

/-- The opposite transvection is the inverse, on bivectors. -/
lemma Biv.transv_neg (a : Vec R) (s : R) (A : Biv R) :
    Biv.transv a (-s) (Biv.transv a s A) = A := by
  ext <;> simp only [Biv.transv, comb, wedge, act] <;> ring

/-- *A transvection maps the plane to itself.* -/
theorem IsPlane.transv {A : Biv R} {n w : Vec R} (h : IsPlane A n w) (a : Vec R) (s : R) :
    IsPlane (Biv.transv a s A) (Vec.transv a s n) (Vec.transv a s w) where
  tr := by rw [tr_transv, h.tr]
  sharp := by rw [sharp_transv, h.sharp, transv_wedge]
  act_n := by rw [act_transv, h.act_n, transv_zero]
  act_w := by rw [act_transv, h.act_w, transv_zero]

/-- *A transvection carries `u` to `n`* when `ω(n,u)` is a unit with inverse `s`. -/
lemma transv_eq {n u : Vec R} {s : R} (hs : s * form n u = 1) :
    Vec.transv (lin 1 n (-1) u 0 u) s u = n := by
  have e : form (lin 1 n (-1) u 0 u) u = form n u := by simp only [form, lin]; ring
  rw [Vec.transv, e, hs]
  ext <;> simp only [lin] <;> ring

/-- The fibre of the plane over a vector. -/
def Fibre (n : Vec R) : Type _ := {p : Biv R × Vec R // IsPlane p.1 n p.2}

/-- *The fibre over `n` is the fibre over `u`* when `ω(n,u)` is a unit. -/
def fibreEquiv {n u : Vec R} {s : R} (hs : s * form n u = 1) : Fibre u ≃ Fibre n where
  toFun p := ⟨(Biv.transv (lin 1 n (-1) u 0 u) s p.1.1, Vec.transv (lin 1 n (-1) u 0 u) s p.1.2),
    by have h := p.2.transv (lin 1 n (-1) u 0 u) s; rwa [transv_eq hs] at h⟩
  invFun p := ⟨(Biv.transv (lin 1 n (-1) u 0 u) (-s) p.1.1,
      Vec.transv (lin 1 n (-1) u 0 u) (-s) p.1.2), by
    have h := p.2.transv (lin 1 n (-1) u 0 u) (-s)
    have e := Vec.transv_neg (lin 1 n (-1) u 0 u) s u
    rw [transv_eq hs] at e
    rwa [e] at h⟩
  left_inv p := Subtype.ext (Prod.ext (Biv.transv_neg _ _ _) (Vec.transv_neg _ _ _))
  right_inv p := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simpa only [neg_neg] using Biv.transv_neg (lin 1 n (-1) u 0 u) (-s) p.1.1
    · simpa only [neg_neg] using Vec.transv_neg (lin 1 n (-1) u 0 u) (-s) p.1.2

/-- The first basis vector. -/
def e₁ : Vec R := ⟨1, 0, 0, 0, 0, 0⟩

/-- The bivector over `e₁` with parameters `z₃, …, z₆` (the image of the second basis vector),
`t` and the four remaining coordinates. -/
def baseBiv (z3 z4 z5 z6 t b c d e : R) : Biv R :=
  ⟨0, z3, z4, z5, z6, 0, 0, 0, 0, t, b, c, d, e, 1 - t⟩

/-- The vector `w` over `e₁`. -/
def baseVec (z3 z4 z5 z6 t b c d e a : R) : Vec R :=
  ⟨a, t * (1 - t) - b * e + c * d, -(z3 * (1 - t) - z5 * c + z6 * b),
    -(z4 * (1 - t) - z5 * e + z6 * d), -(z3 * d - z4 * b + z5 * t), -(z3 * e - z4 * c + z6 * t)⟩

/-- *The fibre of the plane over the first basis vector is an affine space of dimension ten.* -/
def baseFibreEquiv : (R × R × R × R) × R × (R × R × R × R) × R ≃ Fibre (e₁ : Vec R) where
  toFun p := ⟨(baseBiv p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1.1 p.2.2.1.2.1 p.2.2.1.2.2.1
      p.2.2.1.2.2.2, baseVec p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1 p.2.2.1.1 p.2.2.1.2.1
      p.2.2.1.2.2.1 p.2.2.1.2.2.2 p.2.2.2), by
    constructor
    · simp only [tr, baseBiv]; ring
    all_goals ext <;> simp only [sharp, wedge, act, baseBiv, baseVec, e₁, Vec.zero] <;> ring⟩
  invFun p := ((p.1.1.a13, p.1.1.a14, p.1.1.a15, p.1.1.a16), p.1.1.a34,
    (p.1.1.a35, p.1.1.a36, p.1.1.a45, p.1.1.a46), p.1.2.x1)
  left_inv _ := rfl
  right_inv p := by
    obtain ⟨⟨A, w⟩, h⟩ := p
    have hn := h.act_n
    have hs := h.sharp
    have ht := h.tr
    simp only [act, e₁, Vec.zero, Vec.ext_iff] at hn
    simp only [sharp, wedge, e₁, Biv.ext_iff] at hs
    simp only [tr] at ht
    obtain ⟨n1, -, n3, n4, n5, n6⟩ := hn
    obtain ⟨s1, s2, s3, s4, s5, -⟩ := hs
    have h12 : A.a12 = 0 := by linear_combination n1
    have h56 : A.a56 = 1 - A.a34 := by linear_combination ht - h12
    rw [h56] at s1 s2 s3
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext <;> simp only [baseBiv]
      · linear_combination -h12
      · linear_combination n3
      · linear_combination n4
      · linear_combination n5
      · linear_combination n6
      · linear_combination -h56
    · ext <;> simp only [baseVec]
      · linear_combination s1
      · linear_combination s2
      · linear_combination s3
      · linear_combination s4
      · linear_combination s5

end AtlasOfSpheres.OP2.Symplectic
