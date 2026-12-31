import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The split Cayley plane in symplectic coordinates

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib only,
no `sorry`, no axioms beyond the standard three.

Let `U` be the free module of rank six with the symplectic form $`e_{12}+e_{34}+e_{56}`. A bivector
`A` of `U` acts on `U`, and has a half-size trace `tr`, an adjoint `sharp` (quadratic in `A`) and a
Pfaffian. The *plane* is the scheme of triples `(A, n, w)` with
$`\operatorname{tr} A = 1`, $`A^\sharp = n \wedge w` and $`An = Aw = 0`; the *quaternionic plane* is
the scheme of bivectors `e` with $`\operatorname{tr} e = 1` and $`e^\sharp = 0`, the projections
to nondegenerate planes. Everything is over an arbitrary commutative ring.

Main results:

* `IsProj.isPlane`, `IsPlane.isProj_proj`: the two directions of the étale neighbourhood of the
  locus `n = 0`. A point of the plane together with a scalar `c` such that $`c(1-c) = ω(n,w)` and
  `c`, `2c-1` are units is the same as a projection `e`, two vectors `n`, `w'` killed by `e` with
  $`1 - ω(n,w') = c`, and the same units (`IsPlane.ofProj_proj`, `IsProj.proj_ofProj`).
-/

namespace AtlasOfSpheres.OP2.Symplectic

variable {R : Type*} [CommRing R]

/-- A bivector of the free module of rank six, by its coordinates `aij`, `i < j`. -/
@[ext]
structure Biv (R : Type*) where
  (a12 a13 a14 a15 a16 a23 a24 a25 a26 a34 a35 a36 a45 a46 a56 : R)

/-- A vector of the free module of rank six. -/
@[ext]
structure Vec (R : Type*) where
  (x1 x2 x3 x4 x5 x6 : R)

namespace Vec

/-- The zero vector. -/
def zero : Vec R := ⟨0, 0, 0, 0, 0, 0⟩

/-- The multiple of a vector. -/
def smul (c : R) (x : Vec R) : Vec R :=
  ⟨c * x.x1, c * x.x2, c * x.x3, c * x.x4, c * x.x5, c * x.x6⟩

/-- The linear combination `r x + s y + t z` of three vectors. -/
def lin (r : R) (x : Vec R) (s : R) (y : Vec R) (t : R) (z : Vec R) : Vec R :=
  ⟨r * x.x1 + s * y.x1 + t * z.x1, r * x.x2 + s * y.x2 + t * z.x2, r * x.x3 + s * y.x3 + t * z.x3,
    r * x.x4 + s * y.x4 + t * z.x4, r * x.x5 + s * y.x5 + t * z.x5, r * x.x6 + s * y.x6 + t * z.x6⟩

/-- The symplectic form. -/
def form (x y : Vec R) : R :=
  x.x1 * y.x2 - x.x2 * y.x1 + x.x3 * y.x4 - x.x4 * y.x3 + x.x5 * y.x6 - x.x6 * y.x5

end Vec

open Vec (form smul lin)

namespace Biv

/-- The linear combination `r A + s B + t C` of three bivectors. -/
def comb (r : R) (A : Biv R) (s : R) (B : Biv R) (t : R) (C : Biv R) : Biv R :=
  ⟨r * A.a12 + s * B.a12 + t * C.a12, r * A.a13 + s * B.a13 + t * C.a13,
    r * A.a14 + s * B.a14 + t * C.a14, r * A.a15 + s * B.a15 + t * C.a15,
    r * A.a16 + s * B.a16 + t * C.a16, r * A.a23 + s * B.a23 + t * C.a23,
    r * A.a24 + s * B.a24 + t * C.a24, r * A.a25 + s * B.a25 + t * C.a25,
    r * A.a26 + s * B.a26 + t * C.a26, r * A.a34 + s * B.a34 + t * C.a34,
    r * A.a35 + s * B.a35 + t * C.a35, r * A.a36 + s * B.a36 + t * C.a36,
    r * A.a45 + s * B.a45 + t * C.a45, r * A.a46 + s * B.a46 + t * C.a46,
    r * A.a56 + s * B.a56 + t * C.a56⟩

/-- The bivector `0`. -/
def zero : Biv R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The bivector that acts as the identity. -/
def unit : Biv R := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩

/-- The bivector `x ∧ y`. -/
def wedge (x y : Vec R) : Biv R :=
  ⟨x.x1 * y.x2 - x.x2 * y.x1, x.x1 * y.x3 - x.x3 * y.x1, x.x1 * y.x4 - x.x4 * y.x1,
    x.x1 * y.x5 - x.x5 * y.x1, x.x1 * y.x6 - x.x6 * y.x1, x.x2 * y.x3 - x.x3 * y.x2,
    x.x2 * y.x4 - x.x4 * y.x2, x.x2 * y.x5 - x.x5 * y.x2, x.x2 * y.x6 - x.x6 * y.x2,
    x.x3 * y.x4 - x.x4 * y.x3, x.x3 * y.x5 - x.x5 * y.x3, x.x3 * y.x6 - x.x6 * y.x3,
    x.x4 * y.x5 - x.x5 * y.x4, x.x4 * y.x6 - x.x6 * y.x4, x.x5 * y.x6 - x.x6 * y.x5⟩

/-- The action of a bivector on a vector: `x ∧ y` sends `z` to `ω(x,z) y - ω(y,z) x`. -/
def act (A : Biv R) (z : Vec R) : Vec R :=
  ⟨A.a12 * z.x1 - A.a13 * z.x4 + A.a14 * z.x3 - A.a15 * z.x6 + A.a16 * z.x5,
    A.a12 * z.x2 - A.a23 * z.x4 + A.a24 * z.x3 - A.a25 * z.x6 + A.a26 * z.x5,
    A.a13 * z.x2 - A.a23 * z.x1 + A.a34 * z.x3 - A.a35 * z.x6 + A.a36 * z.x5,
    A.a14 * z.x2 - A.a24 * z.x1 + A.a34 * z.x4 - A.a45 * z.x6 + A.a46 * z.x5,
    A.a15 * z.x2 - A.a25 * z.x1 + A.a35 * z.x4 - A.a45 * z.x3 + A.a56 * z.x5,
    A.a16 * z.x2 - A.a26 * z.x1 + A.a36 * z.x4 - A.a46 * z.x3 + A.a56 * z.x6⟩

/-- The half-size trace. -/
def tr (A : Biv R) : R := A.a12 + A.a34 + A.a56

/-- The adjoint of a bivector, the gradient of the Pfaffian. -/
def sharp (A : Biv R) : Biv R where
  a12 := A.a34 * A.a56 - A.a35 * A.a46 + A.a36 * A.a45
  a13 := -(A.a13 * A.a56 - A.a15 * A.a36 + A.a16 * A.a35)
  a14 := -(A.a14 * A.a56 - A.a15 * A.a46 + A.a16 * A.a45)
  a15 := -(A.a13 * A.a45 - A.a14 * A.a35 + A.a15 * A.a34)
  a16 := -(A.a13 * A.a46 - A.a14 * A.a36 + A.a16 * A.a34)
  a23 := -(A.a23 * A.a56 - A.a25 * A.a36 + A.a26 * A.a35)
  a24 := -(A.a24 * A.a56 - A.a25 * A.a46 + A.a26 * A.a45)
  a25 := -(A.a23 * A.a45 - A.a24 * A.a35 + A.a25 * A.a34)
  a26 := -(A.a23 * A.a46 - A.a24 * A.a36 + A.a26 * A.a34)
  a34 := A.a12 * A.a56 - A.a15 * A.a26 + A.a16 * A.a25
  a35 := -(A.a12 * A.a35 - A.a13 * A.a25 + A.a15 * A.a23)
  a36 := -(A.a12 * A.a36 - A.a13 * A.a26 + A.a16 * A.a23)
  a45 := -(A.a12 * A.a45 - A.a14 * A.a25 + A.a15 * A.a24)
  a46 := -(A.a12 * A.a46 - A.a14 * A.a26 + A.a16 * A.a24)
  a56 := A.a12 * A.a34 - A.a13 * A.a24 + A.a14 * A.a23

/-- The Pfaffian. -/
def pf (A : Biv R) : R :=
  A.a12 * (A.a34 * A.a56 - A.a35 * A.a46 + A.a36 * A.a45)
    - A.a13 * (A.a24 * A.a56 - A.a25 * A.a46 + A.a26 * A.a45)
    + A.a14 * (A.a23 * A.a56 - A.a25 * A.a36 + A.a26 * A.a35)
    - A.a15 * (A.a23 * A.a46 - A.a24 * A.a36 + A.a26 * A.a34)
    + A.a16 * (A.a23 * A.a45 - A.a24 * A.a35 + A.a25 * A.a34)

end Biv

open Biv (comb wedge act tr sharp pf unit)

/-! ## Polynomial identities -/

/-- The adjoint of the adjoint: `(A♯)♯ = Pf(A) A`. -/
lemma sharp_sharp (A : Biv R) : sharp (sharp A) = comb (pf A) A 0 A 0 A := by
  ext <;> simp only [comb, sharp, pf] <;> ring

/-- Cayley–Hamilton: `A (A♯ z) = Pf(A) z`. -/
lemma act_act_sharp (A : Biv R) (z : Vec R) : act A (act (sharp A) z) = smul (pf A) z := by
  ext <;> simp only [act, sharp, pf, smul] <;> ring

/-- The square of the action: `A (A z) = A♯ z + tr(A) A z - tr(A♯) z`. -/
lemma act_act (A : Biv R) (z : Vec R) :
    act A (act A z) = act (comb 1 (sharp A) (tr A) A (-tr (sharp A)) unit) z := by
  ext <;> simp only [act, comb, sharp, tr, unit] <;> ring

/-- The half-size trace of `n ∧ w` is `ω(n,w)`. -/
lemma tr_wedge (n w : Vec R) : tr (wedge n w) = form n w := by
  simp only [tr, wedge, form]; ring

/-- The half-size trace is linear. -/
lemma tr_comb (r s t : R) (A B C : Biv R) :
    tr (comb r A s B t C) = r * tr A + s * tr B + t * tr C := by
  simp only [tr, comb]; ring

/-- The half-size trace of the identity is three. -/
lemma tr_unit : tr (unit : Biv R) = 3 := by simp only [tr, unit]; ring

/-- A decomposable bivector has adjoint zero. -/
lemma sharp_wedge (n w : Vec R) : sharp (wedge n w) = Biv.zero := by
  ext <;> simp only [sharp, wedge, Biv.zero] <;> ring

/-- The action is linear in the bivector. -/
lemma act_comb (r s t : R) (A B C : Biv R) (z : Vec R) :
    act (comb r A s B t C) z = lin r (act A z) s (act B z) t (act C z) := by
  ext <;> simp only [act, comb, lin] <;> ring

/-- `n ∧ w` sends `z` to `ω(n,z) w - ω(w,z) n`. -/
lemma act_wedge (n w z : Vec R) :
    act (wedge n w) z = lin (form n z) w (-form w z) n 0 n := by
  ext <;> simp only [act, wedge, lin, form] <;> ring

/-- The identity acts as the identity. -/
lemma act_unit (z : Vec R) : act unit z = z := by
  ext <;> simp only [act, unit] <;> ring

/-- The action is linear in the vector. -/
lemma act_smul (A : Biv R) (c : R) (z : Vec R) : act A (smul c z) = smul c (act A z) := by
  ext <;> simp only [act, smul] <;> ring

/-- The adjoint of `r e + s + t (n ∧ w)`. -/
lemma sharp_comb_unit_wedge (e : Biv R) (n w : Vec R) (r s t : R) :
    sharp (comb r e s unit t (wedge n w)) =
      comb (r ^ 2) (sharp e) 1
        (comb (-(r * s) - r * t * form n w) e
          (s ^ 2 + r * s * tr e + s * t * form n w
            + r * t * (tr e * form n w - form (act e n) w)) unit
          (-(s * t) - r * t * tr e) (wedge n w)) (r * t)
        (comb 1 (wedge (act e n) w) 1 (wedge n (act e w)) 0 e) := by
  ext <;> simp only [sharp, comb, wedge, unit, act, tr, form] <;> ring

/-- The adjoint of `A♯ + c A + s`. -/
lemma sharp_sharp_comb (A : Biv R) (c s : R) :
    sharp (comb 1 (sharp A) c A s unit) =
      comb (pf A - c * tr (sharp A) - c * s) A (c ^ 2 - c * tr A - s) (sharp A)
        (s ^ 2 - c * pf A + c * tr A * tr (sharp A) + s * tr (sharp A) + c * s * tr A) unit := by
  ext <;> simp only [sharp, comb, unit, tr, pf] <;> ring

/-! ## The plane, and the projections to nondegenerate planes -/

/-- The equations of the plane: `tr A = 1`, `A♯ = n ∧ w`, `A n = 0`, `A w = 0`. -/
structure IsPlane (A : Biv R) (n w : Vec R) : Prop where
  /-- The trace is one. -/
  tr : tr A = 1
  /-- The adjoint is `n ∧ w`. -/
  sharp : sharp A = wedge n w
  /-- `A` kills `n`. -/
  act_n : act A n = Vec.zero
  /-- `A` kills `w`. -/
  act_w : act A w = Vec.zero

/-- The equations of the projections to nondegenerate planes: `tr e = 1` and `e♯ = 0`. -/
structure IsProj (e : Biv R) : Prop where
  /-- The trace is one. -/
  tr : tr e = 1
  /-- The adjoint is zero. -/
  sharp : sharp e = Biv.zero

/-- A projection is idempotent. -/
lemma IsProj.act_act {e : Biv R} (h : IsProj e) (z : Vec R) : act e (act e z) = act e z := by
  rw [Symplectic.act_act, h.sharp, h.tr]
  ext <;> simp only [act, comb, Biv.tr, unit, Biv.zero] <;> ring

/-- The Pfaffian vanishes on the plane. -/
lemma IsPlane.pf {A : Biv R} {n w : Vec R} (h : IsPlane A n w) : Biv.pf A = 0 := by
  have e := congrArg Biv.tr (sharp_sharp A)
  rw [h.sharp, sharp_wedge, tr_comb, h.tr] at e
  have z : Biv.tr (Biv.zero : Biv R) = 0 := by simp only [Biv.tr, Biv.zero]; ring
  rw [z] at e
  linear_combination -e

/-- On the plane, `tr (A♯) = ω(n,w)`. -/
lemma IsPlane.tr_sharp {A : Biv R} {n w : Vec R} (h : IsPlane A n w) :
    Biv.tr (Biv.sharp A) = form n w := by rw [h.sharp, tr_wedge]

/-! ## The neighbourhood of the locus `n = 0` -/

/-- The point of the plane with eigenvalue `c` on the plane of `e` and `1 - c` next to it. -/
def ofProj (e : Biv R) (n w' : Vec R) (c : R) : Biv R :=
  comb (2 * c - 1) e (1 - c) unit (-1) (wedge n w')

/-- *From the bundle to the plane.* -/
theorem IsProj.isPlane {e : Biv R} (h : IsProj e) {n w' : Vec R} (hn : act e n = Vec.zero)
    (hw : act e w' = Vec.zero) {c : R} (hc : form n w' = 1 - c) :
    IsPlane (ofProj e n w' c) n (smul c w') where
  tr := by
    rw [ofProj, tr_comb, h.tr, tr_unit, tr_wedge, hc]; ring
  sharp := by
    rw [ofProj, sharp_comb_unit_wedge, h.sharp, h.tr, hn, hw, hc]
    ext <;> simp only [comb, wedge, unit, form, smul, Biv.zero, Vec.zero] <;> ring
  act_n := by
    rw [ofProj, act_comb, hn, act_unit, act_wedge]
    have e₁ : form w' n = -(1 - c) := by rw [← hc]; simp only [form]; ring
    have e₂ : form n n = 0 := by simp only [form]; ring
    rw [e₁, e₂]
    ext <;> simp only [lin, Vec.zero] <;> ring
  act_w := by
    rw [act_smul, ofProj, act_comb, hw, act_unit, act_wedge, hc]
    have e₂ : form w' w' = 0 := by simp only [form]; ring
    rw [e₂]
    ext <;> simp only [lin, smul, Vec.zero] <;> ring

/-- The projection to the eigenspace of the eigenvalue `c`; `d` stands for `1 / (c (2c-1))`. -/
def proj (A : Biv R) (n w : Vec R) (c d : R) : Biv R :=
  comb d (comb 1 (Biv.sharp A) c A (-form n w) unit) 0 A 0 A

/-- *From the plane, with an eigenvalue, to the bundle.* -/
theorem IsPlane.isProj_proj {A : Biv R} {n w : Vec R} (h : IsPlane A n w) {c d : R}
    (hc : c * (1 - c) = form n w) (hd : d * (c * (2 * c - 1)) = 1) : IsProj (proj A n w c d) where
  tr := by
    rw [proj, tr_comb, tr_comb, h.tr_sharp, h.tr, tr_unit, ← hc]
    linear_combination hd
  sharp := by
    have hom (B : Biv R) : Biv.sharp (comb d B 0 A 0 A) = comb (d ^ 2) (Biv.sharp B) 0 A 0 A := by
      ext <;> simp only [Biv.sharp, comb] <;> ring
    rw [proj, hom, sharp_sharp_comb, h.pf, h.tr_sharp, h.tr, ← hc]
    ext <;> simp only [comb, unit, Biv.zero] <;> ring

/-- The projection kills `n`. -/
lemma IsPlane.act_proj_n {A : Biv R} {n w : Vec R} (h : IsPlane A n w) (c d : R) :
    act (proj A n w c d) n = Vec.zero := by
  rw [proj, act_comb, act_comb, h.sharp, h.act_n, act_unit, act_wedge]
  have e₁ : form w n = -form n w := by simp only [form]; ring
  have e₂ : form n n = 0 := by simp only [form]; ring
  rw [e₁, e₂]
  ext <;> simp only [lin, Vec.zero] <;> ring

/-- The projection kills `w`. -/
lemma IsPlane.act_proj_w {A : Biv R} {n w : Vec R} (h : IsPlane A n w) (c d : R) :
    act (proj A n w c d) w = Vec.zero := by
  rw [proj, act_comb, act_comb, h.sharp, h.act_w, act_unit, act_wedge]
  have e₂ : form w w = 0 := by simp only [form]; ring
  rw [e₂]
  ext <;> simp only [lin, Vec.zero] <;> ring

/-- The first composite: the plane is recovered from the projection. -/
theorem IsPlane.ofProj_proj {A : Biv R} {n w : Vec R} (h : IsPlane A n w) {c d : R}
    (hc : c * (1 - c) = form n w) (hd : d * (c * (2 * c - 1)) = 1) :
    ofProj (proj A n w c d) n (smul (d * (2 * c - 1)) w) c = A := by
  have hw : wedge n (smul (d * (2 * c - 1)) w) =
      comb (d * (2 * c - 1)) (Biv.sharp A) 0 A 0 A := by
    rw [h.sharp]; ext <;> simp only [wedge, smul, comb] <;> ring
  rw [ofProj, hw, proj, ← hc]
  ext <;> simp only [comb, unit]
  all_goals first
    | linear_combination (A.a12 - (1 - c)) * hd
    | linear_combination (A.a34 - (1 - c)) * hd
    | linear_combination (A.a56 - (1 - c)) * hd
    | linear_combination A.a13 * hd
    | linear_combination A.a14 * hd
    | linear_combination A.a15 * hd
    | linear_combination A.a16 * hd
    | linear_combination A.a23 * hd
    | linear_combination A.a24 * hd
    | linear_combination A.a25 * hd
    | linear_combination A.a26 * hd
    | linear_combination A.a35 * hd
    | linear_combination A.a36 * hd
    | linear_combination A.a45 * hd
    | linear_combination A.a46 * hd

/-- The second composite: the projection is recovered from the point of the plane. -/
theorem IsProj.proj_ofProj {e : Biv R} (h : IsProj e) {n w' : Vec R} (hn : act e n = Vec.zero)
    (hw : act e w' = Vec.zero) {c d : R} (hc : form n w' = 1 - c)
    (hd : d * (c * (2 * c - 1)) = 1) :
    proj (ofProj e n w' c) n (smul c w') c d = e := by
  have hf : form n (smul c w') = c * (1 - c) := by
    rw [← hc]; simp only [form, smul]; ring
  have hs : wedge n (smul c w') = comb c (wedge n w') 0 e 0 e := by
    ext <;> simp only [wedge, smul, comb] <;> ring
  rw [proj, (h.isPlane hn hw hc).sharp, hf, hs, ofProj]
  ext <;> simp only [comb, unit]
  · linear_combination e.a12 * hd
  · linear_combination e.a13 * hd
  · linear_combination e.a14 * hd
  · linear_combination e.a15 * hd
  · linear_combination e.a16 * hd
  · linear_combination e.a23 * hd
  · linear_combination e.a24 * hd
  · linear_combination e.a25 * hd
  · linear_combination e.a26 * hd
  · linear_combination e.a34 * hd
  · linear_combination e.a35 * hd
  · linear_combination e.a36 * hd
  · linear_combination e.a45 * hd
  · linear_combination e.a46 * hd
  · linear_combination e.a56 * hd

end AtlasOfSpheres.OP2.Symplectic
