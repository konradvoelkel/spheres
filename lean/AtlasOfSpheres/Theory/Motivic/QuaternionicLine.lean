import AtlasOfSpheres.Theory.Motivic.QuaternionicLineFibre
import AtlasOfSpheres.Theory.Motivic.QuaternionicLineNbhd

/-!
# From the quaternionic plane to the quaternionic line

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Where `g ≠ 0` and `ē ≠ 0`, the quadruples `(e', g, x, n')` and the pairs `(e, n)` lie over `K ∖ 0`,
and `κ_0` is a map over `K ∖ 0`. Over the part where a coordinate is invertible both retract to the
same presheaf, by explicit A¹-homotopies. So `κ_0` is an A¹-equivalence there, and by the homotopy
of squares it is one everywhere.

Main result: `isA1Equiv_lineToY`, from the hypothesis `NisnevichLocal S`. The inclusion of the pairs
`(e, n)` with the plane of `e` inside `K` into all pairs with `e ℓ ≠ ℓ` is an A¹-equivalence, for
arbitrary `n` and for `n ≠ 0`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

variable {S : Scheme.{u}}

/-! ## The base -/

variable (S) in
/-- `K ∖ 0`, as the triples `(0, g, 0)`. -/
def baseK : Pts S := triPts (fun _ y ↦ y.2.1.x1 = 0 ∧ y.2.1.x2 = 0 ∧ y.2.1.Nonzero)
  fun g y h ↦ ⟨by
    change pull g y.2.1.x1 = 0
    rw [h.1, map_zero], by
    change pull g y.2.1.x2 = 0
    rw [h.2.1, map_zero], h.2.2.map g⟩

/-- The map `(e, n) ↦ ē`. -/
def barMap (C : VecCond S) : yN C ⟶ baseK S where
  app _ := TypeCat.ofHom fun y ↦ ⟨(Biv.zero, bar y.1.1, Vec.zero), by
    change (bar y.1.1).x1 = 0
    simp only [bar, Vec.lin, Biv.act, e₁]
    ring, by
    change (bar y.1.1).x2 = 0
    simp only [bar, Vec.lin, Biv.act, e₁]
    ring, y.2.2⟩
  naturality _ _ g := typ_ext fun y ↦ Subtype.ext (Prod.ext (map_bzero (pull g.unop)).symm
    (Prod.ext (map_bar (pull g.unop) y.1.1).symm (map_vzero (pull g.unop)).symm))

variable (S) in
/-- The coordinates of `K`, as functions on `K ∖ 0`. -/
def crdK (i : Fin 4) : PtsFun (baseK S) :=
  ⟨fun _ y ↦ y.1.2.1.crdK i, fun g _ ↦ crd_map (pull g) _ _⟩

/-- The common retract: triples `(0, g, z)`, with `z` a vector whose first two coordinates in `K`
vanish. -/
def zP (C : VecCond S) : Pts S := triPts (fun V y ↦ (y.1 = Biv.zero ∧ y.2.1.x1 = 0 ∧ y.2.1.x2 = 0 ∧
    y.2.1.Nonzero) ∧ (y.2.2.x3 = 0 ∧ y.2.2.x4 = 0) ∧ C.mem V y.2.2)
  fun g y h ↦ by
    refine ⟨⟨?_, ?_, ?_, h.1.2.2.2.map g⟩, ⟨?_, ?_⟩, C.map g _ h.2.2⟩
    · change y.1.map (pull g) = _
      rw [h.1.1, map_bzero]
    · change pull g y.2.1.x1 = 0
      rw [h.1.2.1, map_zero]
    · change pull g y.2.1.x2 = 0
      rw [h.1.2.2.1, map_zero]
    · change pull g y.2.2.x3 = 0
      rw [h.2.1.1, map_zero]
    · change pull g y.2.2.x4 = 0
      rw [h.2.1.2, map_zero]

/-- The map `(0, g, z) ↦ g`. -/
def zMap (C : VecCond S) : zP C ⟶ baseK S where
  app _ := TypeCat.ofHom fun y ↦ ⟨(Biv.zero, y.1.2.1, Vec.zero), y.2.1.2⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext (Prod.ext (map_bzero (pull g.unop)).symm
    (Prod.ext rfl (map_vzero (pull g.unop)).symm))

/-- The map `κ_0` where `g ≠ 0`. -/
abbrev kappa₀ (C : VecCond S) : wN C ⟶ yN C := atInt (wN C) 0 ≫ kappaHN C

lemma smul_int_zero {R : Type u} [CommRing R] (x : Vec R) :
    Vec.smul ((0 : ℤ) : R) x = Vec.zero := by
  rw [Int.cast_zero, smul_zero_left]

lemma Quad.kap_zero {R : Type u} [CommRing R] (y : Quad R) : y.kap ((0 : ℤ) : R) =
    (Symplectic.kap y.1.1 y.1.2.1 Vec.zero, (iso y.1.2.1 Vec.zero).vec y.2, Vec.zero) := by
  rw [Quad.kap, smul_int_zero]

lemma map_mk3 {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (a : Biv R) (b c : Vec R) :
    Tri.map f (a, b, c) = (a.map f, b.map f, c.map f) := rfl

section Fibre

variable {R T : Type u} [CommRing R] [CommRing T]

/-- The isometry to the vector `g`, with the inverse of its coordinate. -/
def tauI (i : Fin 4) (g : Vec R) : Tvs R := tau i g (Ring.inverse (g.crdK i))

lemma map_tauI (f : R →+* T) {i : Fin 4} {g : Vec R} (h : IsUnit (g.crdK i)) :
    (tauI i g).map f = tauI i (g.map f) := by
  rw [tauI, map_tau, map_ringInverse f h]
  have e : f (g.crdK i) = (g.map f).crdK i := (crd_map f g _).symm
  rw [e]
  rfl

/-- What we use of the isometry `tauI i g`. -/
structure IsTau (L : Tvs R) (g : Vec R) : Prop where
  /-- It carries `k₁` to `g`. -/
  k : L.vec k₁ = g
  /-- It fixes the first basis vector. -/
  h₁ : L.vec e₁ = e₁
  /-- It fixes the second basis vector. -/
  h₂ : L.vec e₂ = e₂

lemma isTau {i : Fin 4} {g : Vec R} (h1 : g.x1 = 0) (h2 : g.x2 = 0) (h : IsUnit (g.crdK i)) :
    IsTau (tauI i g) g :=
  ⟨tau_k₁ (Ring.inverse_mul_cancel _ h), tau_e₁ i _ h2, tau_e₂ i _ h1⟩

namespace IsTau

variable {L : Tvs R} {g : Vec R}

lemma inv_k (h : IsTau L g) : L.inv.vec g = k₁ := by rw [← h.k, Tvs.inv_vec]

lemma inv₁ (h : IsTau L g) : L.inv.vec e₁ = e₁ := by
  have k := Tvs.inv_vec L e₁
  rwa [h.h₁] at k

lemma inv₂ (h : IsTau L g) : L.inv.vec e₂ = e₂ := by
  have k := Tvs.inv_vec L e₂
  rwa [h.h₂] at k

end IsTau

/-- An isometry that fixes `ℓ` and `m` preserves the data of a point of the line. -/
lemma IsLinePt.biv {L : Tvs R} (h₁ : L.vec e₁ = e₁) (h₂ : L.vec e₂ = e₂) {e : Biv R} {g x : Vec R}
    (h : IsLinePt e g x) : IsLinePt (L.biv e) (L.vec g) (L.vec x) where
  proj := L.isProj h.proj
  h₁ := by
    have k := Tvs.act_biv L e e₁
    rwa [h₁, h.h₁, Tvs.vec_zero] at k
  h₂ := by
    have k := Tvs.act_biv L e e₂
    rwa [h₂, h.h₂, Tvs.vec_zero] at k
  hg := by rw [Tvs.act_biv, h.hg]
  hx := by rw [Tvs.act_biv, h.hx]

/-- The contraction of the quadruples over `g`. -/
def conW (L : Tvs R) (g : Vec R) (t : R) (y : Quad R) : Quad R :=
  let c := ctrW t (L.inv.biv y.1.1, L.inv.vec y.1.2.2, L.inv.vec y.2)
  ((L.biv c.1, g, L.vec c.2.1), L.vec c.2.2)

/-- The contraction of the pairs over `g`. -/
def conY (L : Tvs R) (t : R) (y : Tri R) : Tri R :=
  let c := ctrY t (L.inv.biv y.1, L.inv.vec y.2.1)
  (L.biv c.1, L.vec c.2, Vec.zero)

lemma map_conW (f : R →+* T) (L : Tvs R) (g : Vec R) (t : R) (y : Quad R) :
    (conW L g t y).map f = conW (L.map f) (g.map f) (f t) (y.map f) := by
  have k := map_ctrW f t (L.inv.biv y.1.1, L.inv.vec y.1.2.2, L.inv.vec y.2)
  rw [Tvs.map_biv, Tvs.map_vec, Tvs.map_vec, Tvs.map_inv] at k
  refine Prod.ext (Prod.ext ?_ (Prod.ext rfl ?_)) ?_
  · change (L.biv _).map f = _
    rw [Tvs.map_biv]
    exact congrArg (fun z ↦ (L.map f).biv z.1) k
  · change (L.vec _).map f = _
    rw [Tvs.map_vec]
    exact congrArg (fun z ↦ (L.map f).vec z.2.1) k
  · change (L.vec _).map f = _
    rw [Tvs.map_vec]
    exact congrArg (fun z ↦ (L.map f).vec z.2.2) k

lemma map_conY (f : R →+* T) (L : Tvs R) (t : R) (y : Tri R) :
    (conY L t y).map f = conY (L.map f) (f t) (y.map f) := by
  have k := map_ctrY f t (L.inv.biv y.1, L.inv.vec y.2.1)
  rw [Tvs.map_biv, Tvs.map_vec, Tvs.map_inv] at k
  refine Prod.ext ?_ (Prod.ext ?_ (map_vzero f))
  · change (L.biv _).map f = _
    rw [Tvs.map_biv]
    exact congrArg (fun z ↦ (L.map f).biv z.1) k
  · change (L.vec _).map f = _
    rw [Tvs.map_vec]
    exact congrArg (fun z ↦ (L.map f).vec z.2) k

/-- The vector `z` of a quadruple. -/
def zW (L : Tvs R) (n : Vec R) : Vec R :=
  let m := L.inv.vec n
  ⟨m.x1, m.x2, 0, 0, m.x5, m.x6⟩

/-- The vector `z` of a pair. -/
def zY (L : Tvs R) (n : Vec R) : Vec R :=
  let m := L.inv.vec n
  ⟨-m.x3, m.x2, 0, 0, m.x5, m.x6⟩

lemma map_zW (f : R →+* T) (L : Tvs R) (n : Vec R) : (zW L n).map f = zW (L.map f) (n.map f) := by
  have k := Tvs.map_vec f L.inv n
  rw [Tvs.map_inv] at k
  rw [zW, zW, ← k]
  ext <;> simp only [Vec.map, map_zero]

lemma map_zY (f : R →+* T) (L : Tvs R) (n : Vec R) : (zY L n).map f = zY (L.map f) (n.map f) := by
  have k := Tvs.map_vec f L.inv n
  rw [Tvs.map_inv] at k
  rw [zY, zY, ← k]
  ext <;> simp only [Vec.map, map_zero, map_neg]

/-- The quadruple of a point of the common retract. -/
def secW (L : Tvs R) (g z : Vec R) : Quad R := ((L.biv (stdB 0 0), g, Vec.zero), L.vec z)

lemma map_secW (f : R →+* T) (L : Tvs R) (g z : Vec R) :
    (secW L g z).map f = secW (L.map f) (g.map f) (z.map f) := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext rfl (map_vzero f))) (Tvs.map_vec f L z)
  change (L.biv _).map f = _
  rw [Tvs.map_biv, map_stdB, map_zero]
  rfl

lemma stdX_zero (y5 y6 : R) : stdX y5 y6 0 0 = Vec.zero := by
  ext <;> simp only [stdX, Vec.zero, zero_mul]

lemma IsLinePt.std {L : Tvs R} {g x : Vec R} {e : Biv R} (hL : IsTau L g) (h : IsLinePt e g x) :
    IsLinePt (L.inv.biv e) k₁ (L.inv.vec x) := by
  have k := h.biv hL.inv₁ hL.inv₂
  rwa [hL.inv_k] at k

lemma conW_one {L : Tvs R} {g : Vec R} {y : Quad R} (hL : IsTau L g)
    (h : IsLinePt y.1.1 g y.1.2.2) (hg : y.1.2.1 = g) (hn : Biv.act y.1.1 y.2 = Vec.zero) :
    conW L g 1 y = y := by
  have k := ctrW_one (h.std hL) (n := L.inv.vec y.2) (by rw [Tvs.act_biv, hn, Tvs.vec_zero])
  rw [conW, k]
  refine Prod.ext (Prod.ext (Tvs.biv_inv _ _) (Prod.ext hg.symm (Tvs.vec_inv _ _)))
    (Tvs.vec_inv _ _)

lemma conW_zero (L : Tvs R) (g : Vec R) (y : Quad R) : conW L g 0 y = secW L g (zW L y.2) := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext rfl ?_)) ?_
  · change L.biv (stdB (0 * _) (0 * _)) = _
    rw [zero_mul, zero_mul]
    rfl
  · change L.vec (stdX (0 * _) (0 * _) (0 * _) (0 * _)) = _
    simp only [zero_mul, stdX_zero, Tvs.vec_zero]
    rfl
  · change L.vec (stdM (0 * _) (0 * _) _ _ _ _) = _
    refine congrArg L.vec ?_
    ext <;> simp only [stdM, zW, zero_mul, sub_zero]

lemma conW_isLinePt {L : Tvs R} {g : Vec R} (hL : IsTau L g) (t : R) (y : Quad R) :
    IsLinePt (conW L g t y).1.1 (conW L g t y).1.2.1 (conW L g t y).1.2.2 ∧
      Biv.act (conW L g t y).1.1 (conW L g t y).2 = Vec.zero := by
  refine ⟨?_, ?_⟩
  · have k := (stdB_isLinePt (t * (L.inv.biv y.1.1).a35) (t * (L.inv.biv y.1.1).a36)
      (t * (L.inv.vec y.1.2.2).x3) (t * (L.inv.vec y.1.2.2).x4)).biv hL.h₁ hL.h₂
    rwa [hL.k] at k
  · change Biv.act (L.biv (stdB _ _)) (L.vec (stdM _ _ _ _ _ _)) = _
    rw [Tvs.act_biv, act_stdB_stdM, Tvs.vec_zero]

/-- The coordinates of `n'` that are kept determine it. -/
lemma conW_inj {L : Tvs R} {g : Vec R} {y : Quad R} (hL : IsTau L g)
    (h : IsLinePt y.1.1 g y.1.2.2) (hn : Biv.act y.1.1 y.2 = Vec.zero)
    (hz : zW L y.2 = Vec.zero) : y.2 = Vec.zero := by
  have k := congrArg (fun p ↦ p.2.2)
    (ctrW_one (h.std hL) (n := L.inv.vec y.2) (by rw [Tvs.act_biv, hn, Tvs.vec_zero]))
  refine Tvs.vec_eq_zero L.inv (k.symm.trans ?_)
  simp only [zW, Vec.zero, Vec.ext_iff] at hz
  obtain ⟨z1, z2, -, -, z5, z6⟩ := hz
  change stdM _ _ (L.inv.vec y.2).x1 (L.inv.vec y.2).x2 (L.inv.vec y.2).x5 (L.inv.vec y.2).x6 = _
  rw [z1, z2, z5, z6]
  ext <;> simp only [stdM, Vec.zero]
  ring

lemma act_std {L : Tvs R} {g : Vec R} {e : Biv R} (hL : IsTau L g) (hb : bar e = g) :
    Biv.act (L.inv.biv e) e₁ = Vec.lin 1 k₁ (L.inv.biv e).a12 e₁ 0 e₁ := by
  have k : Biv.act e e₁ = Vec.lin 1 g e.a12 e₁ 0 e₁ := by
    rw [← hb]
    ext <;> simp only [bar, Vec.lin] <;> ring
  have k' := Tvs.act_biv L.inv e e₁
  rwa [hL.inv₁, k, Tvs.vec_lin, hL.inv_k, hL.inv₁, ← biv_a12 hL.inv₁ hL.inv₂ e] at k'

lemma conY_one {L : Tvs R} {g : Vec R} {y : Tri R} (hL : IsTau L g) (h : IsProj y.1)
    (hb : bar y.1 = g) (hn : Biv.act y.1 y.2.1 = Vec.zero) (hw : y.2.2 = Vec.zero) :
    conY L 1 y = y := by
  have k := ctrY_one (L.inv.isProj h) (act_std hL hb) (n := L.inv.vec y.2.1)
    (by rw [Tvs.act_biv, hn, Tvs.vec_zero])
  rw [conY, k]
  exact Prod.ext (Tvs.biv_inv _ _) (Prod.ext (Tvs.vec_inv _ _) hw.symm)

/-- The pair of a point of the common retract. -/
lemma kap_secW {L : Tvs R} {g : Vec R} (hL : IsTau L g) (z1 z2 z5 z6 : R) :
    (secW L g ⟨z1, z2, 0, 0, z5, z6⟩).kap ((0 : ℤ) : R) =
      (L.biv (stdA 0 0 0 0), L.vec (stdN 0 0 0 0 z2 (-z1) z5 z6), Vec.zero) := by
  have a := kap_biv hL.h₁ hL.h₂ (stdB 0 0) k₁ Vec.zero
  have b := iso_vec hL.h₁ hL.h₂ k₁ Vec.zero ⟨z1, z2, 0, 0, z5, z6⟩
  rw [hL.k, Tvs.vec_zero, kap_std] at a
  rw [hL.k, Tvs.vec_zero, iso_std] at b
  rw [Quad.kap_zero]
  exact Prod.ext a (Prod.ext b rfl)

lemma conY_zero {L : Tvs R} {g : Vec R} (hL : IsTau L g) (y : Tri R) :
    conY L 0 y = (secW L g (zY L y.2.1)).kap ((0 : ℤ) : R) := by
  rw [zY, kap_secW hL]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change L.biv (stdA (-(0 * _)) (0 * _) (0 * _) (0 * _)) = _
    simp only [zero_mul, neg_zero]
  · change L.vec (stdN (-(0 * _)) (0 * _) (0 * _) (0 * _) _ _ _ _) = _
    simp only [zero_mul, neg_zero, neg_neg]

lemma bar_biv {L : Tvs R} {g : Vec R} (hL : IsTau L g) (r s y5 y6 : R) :
    bar (L.biv (stdA r s y5 y6)) = g := by
  have k := Tvs.act_biv L (stdA r s y5 y6) e₁
  have e : (stdA r s y5 y6).a12 = s := by simp only [stdA, Biv.wedge]; ring
  rw [hL.h₁, act_stdA_e₁, Tvs.vec_lin, hL.k, hL.h₁] at k
  rw [bar, k, biv_a12 hL.h₁ hL.h₂, e]
  ext <;> simp only [Vec.lin] <;> ring

/-- The coordinates of `n` that are kept determine it. -/
lemma conY_inj {L : Tvs R} {g : Vec R} {y : Tri R} (hL : IsTau L g) (h : IsProj y.1)
    (hb : bar y.1 = g) (hn : Biv.act y.1 y.2.1 = Vec.zero) (hz : zY L y.2.1 = Vec.zero) :
    y.2.1 = Vec.zero := by
  have k := congrArg Prod.snd (ctrY_one (L.inv.isProj h) (act_std hL hb) (n := L.inv.vec y.2.1)
    (by rw [Tvs.act_biv, hn, Tvs.vec_zero]))
  refine Tvs.vec_eq_zero L.inv (k.symm.trans ?_)
  simp only [zY, Vec.zero, Vec.ext_iff] at hz
  obtain ⟨z3, z2, -, -, z5, z6⟩ := hz
  change stdN _ _ _ _ (L.inv.vec y.2.1).x2 (L.inv.vec y.2.1).x3 (L.inv.vec y.2.1).x5
    (L.inv.vec y.2.1).x6 = _
  rw [neg_eq_zero.1 z3, z2, z5, z6]
  ext <;> simp only [stdN, Vec.zero] <;> ring

/-- The image of the contraction avoids the pole. -/
lemma off_ne {L : Tvs R} [Nontrivial R] {g : Vec R} (hL : IsTau L g) (r s y5 y6 : R) :
    off (L.biv (stdA r s y5 y6)) ≠ Vec.zero := fun k ↦ by
  have a := Tvs.act_biv L (stdA r s y5 y6) e₁
  rw [hL.h₁] at a
  have b : L.vec (off (stdA r s y5 y6)) = Vec.zero := by
    rw [← k, off, off, Tvs.vec_lin, a, hL.h₁]
  have c := congrArg Vec.x3 (Tvs.vec_eq_zero L b)
  rw [off, act_stdA_e₁] at c
  simp only [Vec.lin, e₁, k₁, Vec.zero] at c
  refine one_ne_zero (α := R) ?_
  linear_combination -c

lemma IsTau.map (f : R →+* T) {L : Tvs R} {g : Vec R} (h : IsTau L g) :
    IsTau (L.map f) (g.map f) where
  k := by rw [← map_k₁ f, ← Tvs.map_vec, h.k]
  h₁ := by rw [← map_e₁ f, ← Tvs.map_vec, h.h₁]
  h₂ := by rw [← map_e₂ f, ← Tvs.map_vec, h.h₂]

lemma zW_eq_zero {L : Tvs R} {g : Vec R} {t : R} {y : Quad R}
    (h : (conW L g t y).2 = Vec.zero) : zW L y.2 = Vec.zero := by
  have k := Tvs.vec_eq_zero L h
  simp only [ctrW, stdM, Vec.zero, Vec.ext_iff] at k
  exact Vec.ext k.1 k.2.1 rfl rfl k.2.2.2.2.1 k.2.2.2.2.2

lemma zY_eq_zero {L : Tvs R} {t : R} {y : Tri R} (h : (conY L t y).2.1 = Vec.zero) :
    zY L y.2.1 = Vec.zero := by
  have k := Tvs.vec_eq_zero L h
  simp only [ctrY, stdN, Vec.zero, Vec.ext_iff] at k
  exact Vec.ext (neg_eq_zero.2 k.2.2.1) k.2.1 rfl rfl k.2.2.2.2.1 k.2.2.2.2.2

/-- The quadruple of a point of the common retract is a point. -/
lemma secW_isLinePt {L : Tvs R} {g z : Vec R} (hL : IsTau L g) (h3 : z.x3 = 0) (h4 : z.x4 = 0) :
    IsLinePt (L.biv (stdB 0 0)) g Vec.zero ∧ Biv.act (L.biv (stdB 0 0)) (L.vec z) = Vec.zero := by
  have a := (stdB_isLinePt (0 : R) 0 0 0).biv hL.h₁ hL.h₂
  rw [stdX_zero, Tvs.vec_zero, hL.k] at a
  have b : z = stdM 0 0 z.x1 z.x2 z.x5 z.x6 := by
    ext <;> simp only [stdM, h3, h4]
    ring
  exact ⟨a, by rw [Tvs.act_biv, b, act_stdB_stdM, Tvs.vec_zero]⟩

lemma zW_secW (L : Tvs R) {g z : Vec R} (h3 : z.x3 = 0) (h4 : z.x4 = 0) :
    zW L (secW L g z).2 = z := by
  change (let m := L.inv.vec (L.vec z); (⟨m.x1, m.x2, 0, 0, m.x5, m.x6⟩ : Vec R)) = z
  rw [Tvs.inv_vec]
  exact Vec.ext rfl rfl h3.symm h4.symm rfl rfl

lemma zY_secW {L : Tvs R} {g z : Vec R} (hL : IsTau L g) (h3 : z.x3 = 0) (h4 : z.x4 = 0) :
    zY L ((secW L g z).kap ((0 : ℤ) : R)).2.1 = z := by
  have e : z = ⟨z.x1, z.x2, 0, 0, z.x5, z.x6⟩ := Vec.ext rfl rfl h3 h4 rfl rfl
  rw [e, kap_secW hL]
  change (let m := L.inv.vec (L.vec _); (⟨-m.x3, m.x2, 0, 0, m.x5, m.x6⟩ : Vec R)) = _
  rw [Tvs.inv_vec]
  exact Vec.ext (neg_neg _) rfl rfl rfl rfl rfl

end Fibre

/-! ## The equivalence over a part of the base -/

section Part

variable {C : VecCond S} {i : Fin 4} {P : Part (baseK S)}

/-- The part of the common retract. -/
abbrev zPart (C : VecCond S) (P : Part (baseK S)) : Pts S := (P.comap (zMap C)).pts

/-- The isometry of a point of the base with an invertible coordinate. -/
lemma isTau_of (hP : ∀ V x, P.mem V x → (crdK S i).unitPart.mem V x) {V} {x : (baseK S).obj V}
    (h : P.mem V x) : IsTau (tauI i x.1.2.1) x.1.2.1 := isTau x.2.1 x.2.2.1 (hP V x h)

lemma map_tauI_of (hP : ∀ V x, P.mem V x → (crdK S i).unitPart.mem V x) {V W : SmFtSite S}
    (g : W ⟶ V) {x : (baseK S).obj (op V)} (h : P.mem _ x) :
    (tauI i x.1.2.1).map (pull g) = tauI i (x.1.2.1.map (pull g)) := map_tauI _ (hP _ x h)

lemma IsW.of_con {V : SmFtSite S} {y : Quad (Fun V)} {L : Tvs (Fun V)} (h : IsW C V y)
    (hL : IsTau L y.1.2.1) (t : Fun V) : IsW C V (conW L y.1.2.1 t y) := by
  have k := conW_isLinePt hL t y
  refine ⟨k.1, k.2, C.inj (fun x hx ↦ ?_) h.2.2⟩
  let f := valAt x
  have e : (conW (L.map f) (y.1.2.1.map f) (f t) (y.map f)).2 = Vec.zero := by
    rw [← map_conW]
    exact hx
  have hn : Biv.act (y.1.1.map f) (y.2.map f) = Vec.zero := by rw [← map_act, h.2.1, map_vzero]
  exact conW_inj (y := y.map f) (hL.map f) (h.1.map f) hn (zW_eq_zero e)

lemma IsW.zW_mem {V : SmFtSite S} {y : Quad (Fun V)} {L : Tvs (Fun V)} (h : IsW C V y)
    (hL : IsTau L y.1.2.1) : C.mem V (zW L y.2) := by
  refine C.inj (fun x hx ↦ ?_) h.2.2
  let f := valAt x
  have hn : Biv.act (y.1.1.map f) (y.2.map f) = Vec.zero := by rw [← map_act, h.2.1, map_vzero]
  refine conW_inj (y := y.map f) (hL.map f) (h.1.map f) hn ?_
  exact (map_zW f L y.2).symm.trans hx

lemma IsY.zY_mem {V : SmFtSite S} {y : Tri (Fun V)} {L : Tvs (Fun V)} (h : IsY C V y)
    (hL : IsTau L (bar y.1)) : C.mem V (zY L y.2.1) := by
  refine C.inj (fun x hx ↦ ?_) h.2.1
  let f := valAt x
  have hn : Biv.act (y.1.map f) (y.2.1.map f) = Vec.zero := by rw [← map_act, h.1.2.2, map_vzero]
  refine conY_inj (y := y.map f) (hL.map f) (h.1.1.map f) (map_bar f y.1).symm hn ?_
  exact (map_zY f L y.2.1).symm.trans hx

lemma IsY.of_con {V : SmFtSite S} {y : Tri (Fun V)} {L : Tvs (Fun V)} (h : IsY C V y)
    (hL : IsTau L (bar y.1)) (t : Fun V) : IsY C V (conY L t y) := by
  refine ⟨⟨L.isProj (stdA_isProj _ _ _ _), (nonzero_iff _).2 fun x hx ↦ ?_, ?_⟩,
    C.inj (fun x hx ↦ ?_) h.2.1, rfl⟩
  · have k : (off (conY L t y).1).map (valAt x) = Vec.zero := hx
    rw [map_off] at k
    have e := congrArg Prod.fst (map_conY (valAt x) L t y)
    change (conY L t y).1.map (valAt x) = _ at e
    rw [e] at k
    exact off_ne (hL.map (valAt x)) _ _ _ _ k
  · change Biv.act (L.biv (stdA _ _ _ _)) (L.vec (stdN _ _ _ _ _ _ _ _)) = _
    rw [Tvs.act_biv, act_stdA_stdN, Tvs.vec_zero]
  · let f := valAt x
    have e : (conY (L.map f) (f t) (y.map f)).2.1 = Vec.zero := by
      rw [← map_conY]
      exact hx
    have hn : Biv.act (y.1.map f) (y.2.1.map f) = Vec.zero := by
      rw [← map_act, h.1.2.2, map_vzero]
    exact conY_inj (y := y.map f) (hL.map f) (h.1.1.map f) (map_bar f y.1).symm hn (zY_eq_zero e)

/-- The point of the base of a quadruple. -/
lemma barMap_kappa₀ {V} (w : (wN C).obj V) : (barMap C).app V ((kappa₀ C).app V w) =
    ⟨(Biv.zero, w.1.1.2.1, Vec.zero), w.2.1.1.x1_g, by
      change w.1.1.2.1.x2 = 0
      rw [eq_ofK_vec w.2.1.1.h₁ w.2.1.1.h₂ w.2.1.1.hg]
      rfl, w.2.2⟩ :=
  Subtype.ext (Prod.ext rfl (Prod.ext (w.2.1.bar_kap _) rfl))

/-- The part of the quadruples over `P`. -/
abbrev wPart (C : VecCond S) (P : Part (baseK S)) : Part (wN C) :=
  (P.comap (barMap C)).comap (kappa₀ C)

lemma wPart_iff {V} (w : (wN C).obj V) {b : (baseK S).obj V} (h : b.1.2.1 = w.1.1.2.1)
    (h₁ : b.1.1 = Biv.zero) (h₂ : b.1.2.2 = Vec.zero) :
    (wPart C P).mem V w ↔ P.mem V b := by
  change P.mem V ((barMap C).app V ((kappa₀ C).app V w)) ↔ _
  rw [barMap_kappa₀]
  have e : b = ⟨(Biv.zero, w.1.1.2.1, Vec.zero), w.2.1.1.x1_g, by
      change w.1.1.2.1.x2 = 0
      rw [eq_ofK_vec w.2.1.1.h₁ w.2.1.1.h₂ w.2.1.1.hg]
      rfl, w.2.2⟩ := Subtype.ext (Prod.ext h₁ (Prod.ext h h₂))
  rw [e]

variable (C) in
/-- The section into the quadruples. -/
def sW (hP : ∀ V x, P.mem V x → (crdK S i).unitPart.mem V x) : zPart C P ⟶ (wPart C P).pts where
  app _ := TypeCat.ofHom fun x ↦
    have hL := isTau_of hP x.2
    have k := secW_isLinePt hL x.1.2.2.1.1 x.1.2.2.1.2
    ⟨⟨secW (tauI i x.1.1.2.1) x.1.1.2.1 x.1.1.2.2, ⟨k.1, k.2, C.vec _ x.1.2.2.2⟩,
      x.1.2.1.2.2.2⟩, (wPart_iff _ (b := (zMap C).app _ x.1) rfl rfl rfl).2 x.2⟩
  naturality _ _ g := typ_ext fun x ↦ Subtype.ext (Subtype.ext (by
    have k := map_secW (pull g.unop) (tauI i x.1.1.2.1) x.1.1.2.1 x.1.1.2.2
    have e := map_tauI_of hP g.unop x.2
    change (tauI i x.1.1.2.1).map _ = _ at e
    rw [e] at k
    exact k.symm))

/-- The point of the base of a quadruple over `P`. -/
lemma wBase_mem {V} (x : (wPart C P).pts.obj V) : P.mem V ⟨(Biv.zero, x.1.1.1.2.1, Vec.zero),
    x.1.2.1.1.x1_g, by
      change x.1.1.1.2.1.x2 = 0
      rw [eq_ofK_vec x.1.2.1.1.h₁ x.1.2.1.1.h₂ x.1.2.1.1.hg]
      rfl, x.1.2.2⟩ := (wPart_iff x.1 rfl rfl rfl).1 x.2

variable (C) in
/-- The retraction from the quadruples. -/
def rW (hP : ∀ V x, P.mem V x → (crdK S i).unitPart.mem V x) : (wPart C P).pts ⟶ zPart C P where
  app _ := TypeCat.ofHom fun x ↦
    have hb := wBase_mem x
    ⟨⟨(Biv.zero, x.1.1.1.2.1, zW (tauI i x.1.1.1.2.1) x.1.1.2),
      ⟨rfl, x.1.2.1.1.x1_g, (show x.1.1.1.2.1.x2 = 0 by
        rw [eq_ofK_vec x.1.2.1.1.h₁ x.1.2.1.1.h₂ x.1.2.1.1.hg]
        rfl), x.1.2.2⟩, ⟨rfl, rfl⟩, x.1.2.1.zW_mem (isTau_of hP hb)⟩, hb⟩
  naturality _ _ g := typ_ext fun x ↦ Subtype.ext (Subtype.ext (by
    have k := map_zW (pull g.unop) (tauI i x.1.1.1.2.1) x.1.1.2
    have e := map_tauI_of hP g.unop (wBase_mem x)
    change (tauI i x.1.1.1.2.1).map _ = _ at e
    rw [e] at k
    exact Prod.ext (map_bzero _).symm (Prod.ext rfl k.symm)))

variable (C) in
/-- The contraction of the quadruples. -/
def hW (hP : ∀ V x, P.mem V x → (crdK S i).unitPart.mem V x) :
    timesLine (wPart C P).pts ⟶ (wPart C P).pts where
  app _ := TypeCat.ofHom fun x ↦
    have hb := wBase_mem x.1
    ⟨⟨conW (tauI i x.1.1.1.1.2.1) x.1.1.1.1.2.1 x.2 x.1.1.1, x.1.1.2.1.of_con (isTau_of hP hb) x.2,
      x.1.1.2.2⟩, (wPart_iff _ rfl rfl rfl).2 hb⟩
  naturality _ _ g := typ_ext fun x ↦ Subtype.ext (Subtype.ext (by
    have k := map_conW (pull g.unop) (tauI i x.1.1.1.1.2.1) x.1.1.1.1.2.1 x.2 x.1.1.1
    have e := map_tauI_of hP g.unop (wBase_mem x.1)
    change (tauI i x.1.1.1.1.2.1).map _ = _ at e
    rw [e] at k
    exact k.symm))

/-- The section into the quadruples is an A¹-equivalence. -/
lemma isA1Equiv_sW (hP : ∀ V x, P.mem V x → (crdK S i).unitPart.mem V x) :
    IsA1Equiv (dis.map (sW C hP)) := by
  refine (isA1Equiv_of_lineRetract (sW C hP) (rW C hP) ?_ (hW C hP) ?_ ?_).1
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext ?_))
    exact Prod.ext x.1.2.1.1.symm (Prod.ext rfl (zW_secW _ x.1.2.2.1.1 x.1.2.2.1.2))
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext ?_))
    change conW _ _ ((0 : ℤ) : Fun V.unop) _ = _
    rw [Int.cast_zero, conW_zero]
    rfl
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext ?_))
    change conW _ _ ((1 : ℤ) : Fun V.unop) _ = _
    rw [Int.cast_one]
    exact conW_one (isTau_of hP (wBase_mem x)) x.1.2.1.1 rfl x.1.2.1.2.1

variable (C) in
/-- The retraction from the pairs. -/
def rY (hP : ∀ V x, P.mem V x → (crdK S i).unitPart.mem V x) :
    (P.comap (barMap C)).pts ⟶ zPart C P where
  app _ := TypeCat.ofHom fun x ↦
    ⟨⟨(Biv.zero, bar x.1.1.1, zY (tauI i (bar x.1.1.1)) x.1.1.2.1),
      ⟨rfl, ((barMap C).app _ x.1).2⟩, ⟨rfl, rfl⟩, x.1.2.1.zY_mem (isTau_of hP x.2)⟩, x.2⟩
  naturality _ _ g := typ_ext fun x ↦ Subtype.ext (Subtype.ext (by
    have k := map_zY (pull g.unop) (tauI i (bar x.1.1.1)) x.1.1.2.1
    have e := map_tauI_of hP g.unop x.2
    change (tauI i (bar x.1.1.1)).map _ = tauI i ((bar x.1.1.1).map _) at e
    rw [e, map_bar] at k
    exact Prod.ext (map_bzero _).symm (Prod.ext (map_bar _ _).symm k.symm)))

lemma bar_conY {V : SmFtSite S} {y : Tri (Fun V)} {L : Tvs (Fun V)} (hL : IsTau L (bar y.1))
    (t : Fun V) : bar (conY L t y).1 = bar y.1 := bar_biv hL _ _ _ _

variable (C) in
/-- The contraction of the pairs. -/
def hY (hP : ∀ V x, P.mem V x → (crdK S i).unitPart.mem V x) :
    timesLine (P.comap (barMap C)).pts ⟶ (P.comap (barMap C)).pts where
  app V := TypeCat.ofHom fun x ↦
    have hL := isTau_of hP x.1.2
    have e : bar (conY (tauI i (bar x.1.1.1.1)) x.2 x.1.1.1).1 = bar x.1.1.1.1 := bar_conY hL x.2
    ⟨⟨conY (tauI i (bar x.1.1.1.1)) x.2 x.1.1.1, x.1.1.2.1.of_con hL x.2, by
      rw [e]
      exact x.1.1.2.2⟩, by
      have k : (barMap C).app V ⟨conY (tauI i (bar x.1.1.1.1)) x.2 x.1.1.1,
          x.1.1.2.1.of_con hL x.2, by rw [e]; exact x.1.1.2.2⟩ = (barMap C).app V x.1.1 :=
        Subtype.ext (Prod.ext rfl (Prod.ext e rfl))
      change P.mem V _
      rw [k]
      exact x.1.2⟩
  naturality _ _ g := typ_ext fun x ↦ Subtype.ext (Subtype.ext (by
    have k := map_conY (pull g.unop) (tauI i (bar x.1.1.1.1)) x.2 x.1.1.1
    have e := map_tauI_of hP g.unop x.1.2
    change (tauI i (bar x.1.1.1.1)).map _ = tauI i ((bar x.1.1.1.1).map _) at e
    rw [e, map_bar] at k
    exact k.symm))

/-- The section into the pairs is an A¹-equivalence. -/
lemma isA1Equiv_sY (hP : ∀ V x, P.mem V x → (crdK S i).unitPart.mem V x) :
    IsA1Equiv (dis.map (sW C hP ≫ Part.restr (kappa₀ C) (P.comap (barMap C)))) := by
  refine (isA1Equiv_of_lineRetract _ (rY C hP) ?_ (hY C hP) ?_ ?_).1
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext ?_))
    have hL := isTau_of hP x.2
    have k := secW_isLinePt hL x.1.2.2.1.1 x.1.2.2.1.2
    have e : bar ((secW (tauI i x.1.1.2.1) x.1.1.2.1 x.1.1.2.2).kap ((0 : ℤ) : Fun V.unop)).1 =
        x.1.1.2.1 := bar_kap (k.1.smul _)
    refine Prod.ext x.1.2.1.1.symm (Prod.ext e ?_)
    change zY (tauI i (bar ((secW (tauI i x.1.1.2.1) x.1.1.2.1 x.1.1.2.2).kap
      ((0 : ℤ) : Fun V.unop)).1)) _ = _
    rw [e]
    exact zY_secW hL x.1.2.2.1.1 x.1.2.2.1.2
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext ?_))
    change conY _ ((0 : ℤ) : Fun V.unop) _ = _
    rw [Int.cast_zero]
    exact conY_zero (isTau_of hP x.2) _
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext ?_))
    change conY _ ((1 : ℤ) : Fun V.unop) _ = _
    rw [Int.cast_one]
    exact conY_one (isTau_of hP x.2) x.1.2.1.1.1 rfl x.1.2.1.1.2.2 x.1.2.1.2.2

end Part

/-- *`κ_0` is an A¹-equivalence where `g ≠ 0`.* -/
theorem isA1Equiv_kappa₀ (H : NisnevichLocal S) (C : VecCond S) :
    IsA1Equiv (dis.map (kappa₀ C)) := by
  refine isA1Equiv_of_local_over H (kappa₀ C) (barMap C) (List.ofFn (crdK S)) (fun V x p ↦ ?_)
    fun a ha P hP ↦ ?_
  · obtain ⟨j, hj⟩ := x.2.2.2 p
    have h1 : (x.1.2.1).x1 = 0 := x.2.1
    have h2 : (x.1.2.1).x2 = 0 := x.2.2.1
    have no {f : Fun V.unop} (hf : f = 0) (hp : p ∈ V.unop.scheme.basicOpen f) : False :=
      (mem_basicOpen_iff_valAt f p).1 hp (by rw [hf, map_zero])
    have key (i : Fin 4) (hi : p ∈ V.unop.scheme.basicOpen (x.1.2.1.crdK i)) :
        ∃ a ∈ List.ofFn (crdK S), p ∈ V.unop.scheme.basicOpen (a.val V.unop x) :=
      ⟨crdK S i, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, hi⟩
    fin_cases j
    · exact (no h1 hj).elim
    · exact (no h2 hj).elim
    · exact key 0 hj
    · exact key 1 hj
    · exact key 2 hj
    · exact key 3 hj
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    refine .of_precomp (isA1Equiv_sW (C := C) hP) ?_
    rw [← Functor.map_comp]
    exact isA1Equiv_sY hP

/-- *`κ_0` is an A¹-equivalence.* -/
theorem isA1Equiv_kappaZero (H : NisnevichLocal S) (C : VecCond S) :
    IsA1Equiv (dis.map (atInt (wP C) 0 ≫ kappaH C)) :=
  isA1Equiv_of_homotopy_square H (locSquare_w C) (K := kappaH C) (K' := kappaHN C) rfl
    (locSquare_kappa C) (isA1Equiv_kappa₀ H C)

/-! ## The line -/

/-- The pairs `(e, n)` with the plane of `e` inside `K`, as triples `(e, n, 0)`. -/
def lineP (C : VecCond S) : Pts S := triPts (fun V y ↦ IsW C V ((y.1, Vec.zero, Vec.zero), y.2.1) ∧
    y.2.2 = Vec.zero) fun g y h ↦ by
  have k := h.1.map g
  have z := map_vzero (pull g)
  refine ⟨?_, ?_⟩
  · change IsW C _ ((y.1.map (pull g), Vec.zero, Vec.zero), y.2.1.map (pull g))
    have e : Quad.map (pull g) ((y.1, Vec.zero, Vec.zero), y.2.1) =
        ((y.1.map (pull g), Vec.zero, Vec.zero), y.2.1.map (pull g)) :=
      Prod.ext (Prod.ext rfl (Prod.ext z z)) rfl
    rwa [e] at k
  · change y.2.2.map (pull g) = _
    rw [h.2, z]

/-- The zero section. -/
def lineToW (C : VecCond S) : lineP C ⟶ wP C where
  app _ := TypeCat.ofHom fun y ↦ ⟨((y.1.1, Vec.zero, Vec.zero), y.1.2.1), y.2.1⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext (Prod.ext (Prod.ext rfl
    (Prod.ext (map_vzero (pull g.unop)).symm (map_vzero (pull g.unop)).symm)) rfl)

lemma IsLinePt.smul₂ {R : Type u} [CommRing R] {e : Biv R} {g x : Vec R} (h : IsLinePt e g x)
    (t : R) : IsLinePt e (Vec.smul t g) (Vec.smul t x) := by
  have k (v : Vec R) : Biv.act e (Vec.smul t v) = Vec.smul t (Biv.act e v) := by
    ext <;> simp only [Biv.act, Vec.smul] <;> ring
  exact ⟨h.proj, h.h₁, h.h₂, by rw [k, h.hg], by rw [k, h.hx]⟩

/-- The zero section is an A¹-equivalence. No hypothesis. -/
theorem isA1Equiv_lineToW (C : VecCond S) : IsA1Equiv (dis.map (lineToW C)) := by
  let r : wP C ⟶ lineP C :=
    { app := fun _ ↦ TypeCat.ofHom fun y ↦ ⟨(y.1.1.1, y.1.2, Vec.zero), by
        refine ⟨⟨?_, y.2.2⟩, rfl⟩
        have k := y.2.1.smul₂ 0
        rwa [smul_zero_left, smul_zero_left] at k⟩
      naturality := fun _ _ g ↦ typ_ext fun _ ↦ Subtype.ext
        (Prod.ext rfl (Prod.ext rfl (map_vzero (pull g.unop)).symm)) }
  let H : timesLine (wP C) ⟶ wP C :=
    { app := fun _ ↦ TypeCat.ofHom fun y ↦
        ⟨((y.1.1.1.1, Vec.smul y.2 y.1.1.1.2.1, Vec.smul y.2 y.1.1.1.2.2), y.1.1.2),
          y.1.2.1.smul₂ y.2, y.1.2.2⟩
      naturality := fun _ _ g ↦ typ_ext fun y ↦ Subtype.ext (Prod.ext (Prod.ext rfl (Prod.ext
        (map_smul' (pull g.unop) y.2 y.1.1.1.2.1).symm
        (map_smul' (pull g.unop) y.2 y.1.1.1.2.2).symm)) rfl) }
  refine (isA1Equiv_of_lineRetract (lineToW C) r ?_ H ?_ ?_).1
  · exact NatTrans.ext (funext fun V ↦ typ_ext fun y ↦ Subtype.ext
      (Prod.ext rfl (Prod.ext rfl y.2.2.symm)))
  · exact NatTrans.ext (funext fun V ↦ typ_ext fun y ↦ Subtype.ext (Prod.ext (Prod.ext rfl
      (Prod.ext (smul_int_zero _) (smul_int_zero _))) rfl))
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun y ↦ Subtype.ext (Prod.ext (Prod.ext rfl
      (Prod.ext ?_ ?_)) rfl))
    · change Vec.smul ((1 : ℤ) : Fun V.unop) _ = _
      rw [Int.cast_one, smul_one']
      rfl
    · change Vec.smul ((1 : ℤ) : Fun V.unop) _ = _
      rw [Int.cast_one, smul_one']
      rfl

lemma vec_iso_zero {R : Type u} [CommRing R] (n : Vec R) :
    (iso Vec.zero Vec.zero).vec n = n := by
  have h₁ : Vec.form (e₂ : Vec R) Vec.zero = 0 := by simp only [Vec.form, Vec.zero]; ring
  have h₂ : Vec.form (e₁ : Vec R) Vec.zero = 0 := by simp only [Vec.form, Vec.zero]; ring
  rw [vec_iso _ h₁, vec_u h₂]
  ext <;> simp only [Vec.lin, Vec.form, Vec.zero] <;> ring

lemma kap_zero_zero {R : Type u} [CommRing R] {e : Biv R} (h : IsLinePt e Vec.zero Vec.zero) :
    kap e Vec.zero Vec.zero = e := by
  rw [kap_eq h]
  ext <;> simp only [Biv.comb, Biv.wedge, Vec.lin, Vec.form, Vec.zero] <;> ring

/-- The inclusion of the pairs over the line. -/
def lineToY (C : VecCond S) : lineP C ⟶ yP C := triIncl fun V y h ↦ by
  have k := h.1.isY (0 : Fun V)
  rw [Quad.kap, smul_zero_left] at k
  have e : ((kap y.1 Vec.zero Vec.zero, (iso Vec.zero Vec.zero).vec y.2.1, Vec.zero) :
      Tri (Fun V)) = y :=
    Prod.ext (kap_zero_zero h.1.1) (Prod.ext (vec_iso_zero _) h.2.symm)
  rwa [e] at k

/-- *From the plane to the line*: the inclusion of the pairs `(e, n)` with the plane of `e` inside
`K` into the pairs with `e ℓ ≠ ℓ` is an A¹-equivalence. -/
theorem isA1Equiv_lineToY (H : NisnevichLocal S) (C : VecCond S) :
    IsA1Equiv (dis.map (lineToY C)) := by
  have e : lineToY C = lineToW C ≫ atInt (wP C) 0 ≫ kappaH C := by
    refine NatTrans.ext (funext fun V ↦ typ_ext fun y ↦ Subtype.ext ?_)
    refine Eq.trans ?_ (Quad.kap_zero _).symm
    exact (Prod.ext (kap_zero_zero y.2.1.1) (Prod.ext (vec_iso_zero _) y.2.2.symm)).symm
  rw [e, Functor.map_comp]
  exact (isA1Equiv_lineToW C).comp (isA1Equiv_kappaZero H C)

end AtlasOfSpheres.OP2.Symplectic

end
