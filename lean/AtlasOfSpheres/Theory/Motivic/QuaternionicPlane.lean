import AtlasOfSpheres.Theory.Motivic.PoleCell
import AtlasOfSpheres.Theory.Motivic.OctonionicPlaneSpheres

/-!
# The quaternionic projective plane and its cells

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `U` be the free module of rank six with its symplectic form `ω`. The *quaternionic projective
plane* of I. Panin and C. Walter is the scheme of the planes in `U` on which `ω` is nondegenerate.
Such a plane is the image of a unique projection that is self-adjoint for `ω`, and these projections
are the bivectors `e` of `U` with `a₁₂ + a₃₄ + a₅₆ = 1`, half the trace, and adjoint zero
(`IsProj`). `hp2P S` is the presheaf of these `e`, for every scheme `S`. That it is the space of
planes is the content of:

* `isProj_wedge`, `act_wedge`: a pair `x`, `y` with `ω(x, y) = 1` gives the projection `x ∧ y` to
  its span, with kernel the orthogonal complement;
* `hp2_locally_wedge`: every point of `hp2P S` is of this form, locally on the source;
* `wedge_eq_iff`: two pairs give the same point if and only if they differ by a matrix of
  determinant one. So the plane is the quotient of the symplectic pairs by `SL₂`.

Main results, over every scheme `S`:

* `isA1Equiv_quadricToHPole`: the split quadric `Q₄` of dimension four is A¹-equivalent to the
  complement `hpPole S` of the pole, where the pole is the locus of the planes that contain the
  first basis vector;
* `isA1Equiv_hp2`: the plane (as the presheaf `hpT S` of triples `(e, 0, 0)`, `isIso_hpToTri`) is
  the pushout of `𝔸⁴ ⟵ 𝔸⁴ ∖ 0 ⟶ hpPole S`, up to an A¹-equivalence. The first map is
  injective, so this is the homotopy pushout.

`QuaternionicHopf.lean` identifies the attaching map.

Not proved here: that `hp2P S` is represented by a smooth scheme.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

open Punctured QuadricSphere

/-! ## Projections and symplectic pairs -/

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

/-- A symplectic pair gives a projection. -/
lemma isProj_wedge {x y : Vec R} (h : Vec.form x y = 1) : IsProj (Biv.wedge x y) :=
  ⟨(tr_wedge x y).trans h, sharp_wedge x y⟩

/-- The projection fixes the first vector of the pair. -/
lemma wedge_act_left {x y : Vec R} (h : Vec.form x y = 1) :
    Biv.act (Biv.wedge x y) x = x := by
  rw [act_wedge]
  simp only [Vec.form] at h
  ext <;> simp only [Vec.lin, Vec.form]
  · linear_combination x.x1 * h
  · linear_combination x.x2 * h
  · linear_combination x.x3 * h
  · linear_combination x.x4 * h
  · linear_combination x.x5 * h
  · linear_combination x.x6 * h

/-- The projection fixes the second vector of the pair. -/
lemma wedge_act_right {x y : Vec R} (h : Vec.form x y = 1) :
    Biv.act (Biv.wedge x y) y = y := by
  rw [act_wedge]
  simp only [Vec.form] at h
  ext <;> simp only [Vec.lin, Vec.form]
  · linear_combination y.x1 * h
  · linear_combination y.x2 * h
  · linear_combination y.x3 * h
  · linear_combination y.x4 * h
  · linear_combination y.x5 * h
  · linear_combination y.x6 * h

/-- *Two symplectic pairs give the same projection if and only if they differ by a matrix of
determinant one.* -/
theorem wedge_eq_iff {x y x' y' : Vec R} (h : Vec.form x y = 1) (h' : Vec.form x' y' = 1) :
    Biv.wedge x y = Biv.wedge x' y' ↔ ∃ a b c d : R, a * d - b * c = 1 ∧
      x' = Vec.lin a x b y 0 x ∧ y' = Vec.lin c x d y 0 x := by
  constructor
  · intro e
    have hx : x' = Vec.lin (-Vec.form y x') x (Vec.form x x') y 0 x := by
      refine (wedge_act_left h').symm.trans ?_
      rw [← e, act_wedge]
      ext <;> simp only [Vec.lin] <;> ring
    have hy : y' = Vec.lin (-Vec.form y y') x (Vec.form x y') y 0 x := by
      refine (wedge_act_right h').symm.trans ?_
      rw [← e, act_wedge]
      ext <;> simp only [Vec.lin] <;> ring
    refine ⟨_, _, _, _, ?_, hx, hy⟩
    have k (a b c d : R) : Vec.form (Vec.lin a x b y 0 x) (Vec.lin c x d y 0 x) =
        (a * d - b * c) * Vec.form x y := by
      simp only [Vec.form, Vec.lin]
      ring
    have l := k (-Vec.form y x') (Vec.form x x') (-Vec.form y y') (Vec.form x y')
    rw [← hx, ← hy, h', h, mul_one] at l
    exact l.symm
  · rintro ⟨a, b, c, d, hd, rfl, rfl⟩
    have k : Biv.wedge (Vec.lin a x b y 0 x) (Vec.lin c x d y 0 x) =
        Biv.comb (a * d - b * c) (Biv.wedge x y) 0 (Biv.wedge x y) 0 (Biv.wedge x y) := by
      ext <;> simp only [Biv.wedge, Biv.comb, Vec.lin] <;> ring
    rw [k, hd]
    ext <;> simp only [Biv.comb] <;> ring

/-- A projection with an invertible value `ω(e z, e z')` comes from a symplectic pair. -/
lemma IsProj.exists_wedge {e : Biv R} (h : IsProj e) (z z' : Vec R)
    (u : IsUnit (Vec.form (Biv.act e z) (Biv.act e z'))) :
    ∃ x y, Vec.form x y = 1 ∧ Biv.wedge x y = e := by
  obtain ⟨q, hq⟩ := u.exists_left_inv
  have k := h.wedge_eq (h.act_act z) (h.act_act z')
  refine ⟨Vec.smul q (Biv.act e z), Biv.act e z', ?_, ?_⟩
  · refine Eq.trans ?_ hq
    simp only [Vec.form, Vec.smul]
    ring
  · have l (x y : Vec R) : Biv.wedge (Vec.smul q x) y =
        Biv.comb q (Biv.wedge x y) 0 (Biv.wedge x y) 0 (Biv.wedge x y) := by
      ext <;> simp only [Biv.wedge, Biv.comb, Vec.smul] <;> ring
    rw [l, k]
    ext <;> simp only [Biv.comb]
    · linear_combination e.a12 * hq
    · linear_combination e.a13 * hq
    · linear_combination e.a14 * hq
    · linear_combination e.a15 * hq
    · linear_combination e.a16 * hq
    · linear_combination e.a23 * hq
    · linear_combination e.a24 * hq
    · linear_combination e.a25 * hq
    · linear_combination e.a26 * hq
    · linear_combination e.a34 * hq
    · linear_combination e.a35 * hq
    · linear_combination e.a36 * hq
    · linear_combination e.a45 * hq
    · linear_combination e.a46 * hq
    · linear_combination e.a56 * hq

/-- The projection is self-adjoint. -/
lemma IsProj.form_act_act {e : Biv R} (h : IsProj e) (z z' : Vec R) :
    Vec.form (Biv.act e z) (Biv.act e z') = Vec.form z (Biv.act e z') := by
  have k (a b : Vec R) : Vec.form (Biv.act e a) b = Vec.form a (Biv.act e b) := by
    simp only [Vec.form, Biv.act]
    ring
  rw [k, h.act_act]

/-- The diagonal coefficients of the trace. -/
def Biv.diag (e : Biv R) : Fin 3 → R := ![e.a12, e.a34, e.a56]

lemma IsProj.exists_wedge_of_diag {e : Biv R} (h : IsProj e) (i : Fin 3)
    (u : IsUnit (e.diag i)) : ∃ x y, Vec.form x y = 1 ∧ Biv.wedge x y = e := by
  fin_cases i
  · refine h.exists_wedge ⟨1, 0, 0, 0, 0, 0⟩ ⟨0, 1, 0, 0, 0, 0⟩ ?_
    rw [h.form_act_act]
    convert u using 1
    simp only [Vec.form, Biv.act, Biv.diag]
    simp
  · refine h.exists_wedge ⟨0, 0, 1, 0, 0, 0⟩ ⟨0, 0, 0, 1, 0, 0⟩ ?_
    rw [h.form_act_act]
    convert u using 1
    simp only [Vec.form, Biv.act, Biv.diag]
    simp
  · refine h.exists_wedge ⟨0, 0, 0, 0, 1, 0⟩ ⟨0, 0, 0, 0, 0, 1⟩ ?_
    rw [h.form_act_act]
    convert u using 1
    simp only [Vec.form, Biv.act, Biv.diag]
    simp

/-- The scaling of `n`. -/
def scaleN (y : Tri R) (t : R) : Tri R := (y.1, Vec.smul t y.2.1, y.2.2)

lemma scaleN_map (f : R →+* T) (y : Tri R) (t : R) :
    scaleN (y.map f) (f t) = (scaleN y t).map f :=
  Prod.ext rfl (Prod.ext (map_smul' f t y.2.1).symm rfl)

lemma scaleN_one (y : Tri R) : scaleN y 1 = y := Prod.ext rfl (Prod.ext (smul_one' _) rfl)

lemma act_scaleN {e : Biv R} {n : Vec R} (h : Biv.act e n = Vec.zero) (t : R) :
    Biv.act e (Vec.smul t n) = Vec.zero := by rw [act_smul, h, smul_vzero]

/-- For `k = 0` the cell has `n = 0`. -/
lemma cellPt_n {y : Tri R} (h : y.2.2 = Vec.zero) : (cellPt y).2.1 = Vec.zero := by
  ext <;> simp only [cellPt, cellN, h, Vec.inK, Vec.form, Vec.zero] <;> ring

lemma cellInv_k {y : Tri R} (q : R) (h : y.2.1 = Vec.zero) :
    (cellInv q y).2.2 = Vec.zero := by
  ext <;> simp only [cellInv, h, Vec.zero] <;> ring

end Algebra

variable (S : Scheme.{u})

/-! ## The plane -/

/-- *The quaternionic projective plane*: the projections `e` to nondegenerate planes of the
symplectic module of rank six. -/
def hp2P : Pts S where
  obj V := {e : Biv (Fun V.unop) // IsProj e}
  map g := TypeCat.ofHom fun e ↦ ⟨e.1.map (pull g.unop), e.2.map _⟩
  map_id V := typ_ext fun e : {e : Biv (Fun V.unop) // IsProj e} ↦ Subtype.ext (by
    have h : pull (𝟙 V.unop) = RingHom.id _ := RingHom.ext pull_id
    change e.1.map (pull (𝟙 V.unop)) = e.1
    rw [h]
    rfl)
  map_comp {U _ _} g h := typ_ext fun e : {e : Biv (Fun U.unop) // IsProj e} ↦ Subtype.ext (by
    have k : pull (h.unop ≫ g.unop) = (pull h.unop).comp (pull g.unop) :=
      RingHom.ext (pull_comp _ _)
    change e.1.map (pull (h.unop ≫ g.unop)) = (e.1.map (pull g.unop)).map (pull h.unop)
    rw [k]
    rfl)

variable {S} in
/-- *Every point of the plane comes from a symplectic pair, locally.* -/
theorem hp2_locally_wedge (V : SmFtSite S) (e : (hp2P S).obj (op V)) :
    ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V), T g →
      ∃ x y, Vec.form x y = 1 ∧ Biv.wedge x y = ((hp2P S).map g.op e).1 := by
  have hd {W : SmFtSite S} (g : W ⟶ V) (i) : (e.1.map (pull g)).diag i = pull g (e.1.diag i) := by
    fin_cases i <;> rfl
  let T : Sieve V :=
    { arrows := fun W g ↦ ∃ i, IsUnit (pull g (e.1.diag i))
      downward_closed := fun ⟨i, hi⟩ g ↦ ⟨i, by rw [pull_comp]; exact hi.map _⟩ }
  refine ⟨T, nisCover_of_isUnit e.1.diag (fun b ↦ ?_) T fun W g i h ↦ ⟨i, h⟩,
    fun W g ⟨i, hi⟩ ↦ ?_⟩
  · by_contra hx
    push Not at hx
    have hx' (i) : valAt b (e.1.diag i) = 0 := by
      by_contra k
      exact hx i ((mem_basicOpen_iff_valAt _ _).2 k)
    have k := congrArg (valAt b) e.2.tr
    rw [Biv.tr, map_add, map_add, map_one] at k
    have h₀ : valAt b e.1.a12 = 0 := hx' 0
    have h₁ : valAt b e.1.a34 = 0 := hx' 1
    have h₂ : valAt b e.1.a56 = 0 := hx' 2
    rw [h₀, h₁, h₂, add_zero, add_zero] at k
    exact zero_ne_one k
  · exact (e.2.map (pull g)).exists_wedge_of_diag i (by rw [hd]; exact hi)

/-- The plane as a presheaf of triples `(e, 0, 0)`. -/
def hpT : Pts S := triPts (fun _ y ↦ IsCore y ∧ y.2.1 = Vec.zero)
  fun g _ h ↦ ⟨h.1.map (pull g), (congrArg (Vec.map (pull g)) h.2).trans (map_vzero _)⟩

/-- `e ↦ (e, 0, 0)`. -/
def hpToTri : hp2P S ⟶ hpT S where
  app _ := TypeCat.ofHom fun e ↦ ⟨(e.1, Vec.zero, Vec.zero), ⟨e.2, act_vzero _, rfl⟩, rfl⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext (Prod.ext rfl
    (Prod.ext (map_vzero (pull g.unop)).symm (map_vzero (pull g.unop)).symm))

theorem isIso_hpToTri : IsIso (hpToTri S) := by
  refine isIso_of_bijective _ fun V ↦ ⟨fun e e' h ↦ ?_, fun y ↦ ?_⟩
  · exact Subtype.ext (congrArg (fun t ↦ t.1.1) h)
  · exact ⟨⟨y.1.1, y.2.1.proj⟩, Subtype.ext (Prod.ext rfl (Prod.ext y.2.2.symm y.2.1.hw.symm))⟩

/-- *The complement of the pole*: the planes that do not contain the first basis vector `ℓ`, at any
point. -/
def hpPole : Part (hpT S) := ⟨fun _ y ↦ (off y.1.1).Nonzero, fun g y h ↦ by
  change (off (y.1.1.map (pull g.unop))).Nonzero
  rw [← map_off]
  exact h.map g.unop⟩

variable {S} in
lemma hpPole_mem_iff {V} (y : (hpT S).obj V) : (hpPole S).mem V y ↔
    ∀ x : V.unop.scheme, (off y.1.1).map (valAt x) ≠ Vec.zero := nonzero_iff _

variable {S} in
lemma hpPole_mem_of_isUnit {V} (y : (hpT S).obj V) (h : IsUnit (1 - y.1.1.a12)) :
    (hpPole S).mem V y := (hpPole_mem_iff y).2 fun x k ↦ by
  have e : (off y.1.1).x1 = 1 - y.1.1.a12 := by
    simp only [off, Vec.lin, Biv.act, e₁]
    ring
  have z : valAt x (off y.1.1).x1 = 0 := congrArg Vec.x1 k
  rw [e] at z
  exact (h.map (valAt x)).ne_zero z

/-! ## The line -/

/-- The quaternionic line: the planes inside the orthogonal complement `K` of the first two basis
vectors. -/
def hpLine : Pts S := triPts
  (fun V y ↦ (IsW (VecCond.all S) V ((y.1, Vec.zero, Vec.zero), y.2.1) ∧ y.2.2 = Vec.zero) ∧
    y.2.1 = Vec.zero)
  fun g y h ↦ ⟨((lineP (VecCond.all S)).map g.op ⟨y, h.1⟩).2,
    (congrArg (Vec.map (pull g)) h.2).trans (map_vzero _)⟩

/-- The line lies in the complement of the pole. -/
def hpLineToPole : hpLine S ⟶ (hpPole S).pts where
  app V := TypeCat.ofHom fun y ↦
    ⟨⟨y.1, ⟨y.2.1.1.1.proj, y.2.1.1.2.1, y.2.1.2⟩, y.2.2⟩,
      ((lineToY (VecCond.all S)).app V ⟨y.1, y.2.1⟩).2.1.2.1⟩
  naturality _ _ _ := rfl

/-- *The line is equivalent to the complement of the pole.* -/
theorem isA1Equiv_hpLineToPole : IsA1Equiv (dis.map (hpLineToPole S)) := by
  let i : hpLine S ⟶ lineP (VecCond.all S) := triIncl fun _ _ h ↦ h.1
  let c : ∀ V : SmFtSite S, Tri (Fun V) → Prop := fun V y ↦ IsY (VecCond.all S) V y ∧
    y.2.1 = Vec.zero
  have hc : ∀ {V W : SmFtSite S} (g : W ⟶ V) y, c V y → c W (y.map (pull g)) := fun g y h ↦
    ⟨h.1.map g, (congrArg (Vec.map (pull g)) h.2).trans (map_vzero _)⟩
  let j : triPts c hc ⟶ yP (VecCond.all S) := triIncl fun _ _ h ↦ h.1
  have fix {R : Type u} [CommRing R] {y : Tri R} (h : y.2.1 = Vec.zero) : scaleN y 0 = y :=
    Prod.ext rfl (Prod.ext ((smul_zero_left _).trans h.symm) rfl)
  have hi : IsA1Equiv (dis.map i) := isA1Equiv_triIncl_of_scale _ scaleN scaleN_map
    (fun V y t l ↦ ⟨⟨l.1.1, act_scaleN l.1.2.1 t, trivial⟩, l.2⟩) scaleN_one
    (fun V y l ↦ ⟨⟨⟨l.1.1, act_scaleN l.1.2.1 0, trivial⟩, l.2⟩, smul_zero_left _⟩)
    fun V y l ↦ fix l.2
  have hj : IsA1Equiv (dis.map j) := isA1Equiv_triIncl_of_scale _ scaleN scaleN_map
    (fun V y t l ↦ ⟨⟨l.1.1, l.1.2.1, act_scaleN l.1.2.2 t⟩, trivial, l.2.2⟩) scaleN_one
    (fun V y l ↦ ⟨⟨⟨l.1.1, l.1.2.1, act_scaleN l.1.2.2 0⟩, trivial, l.2.2⟩, smul_zero_left _⟩)
    fun V y l ↦ fix l.2
  let k : (hpPole S).pts ⟶ triPts c hc :=
    { app := fun V ↦ TypeCat.ofHom fun y ↦
        ⟨y.1.1, ⟨⟨y.1.2.1.proj, y.2, y.1.2.1.act_n⟩, trivial, y.1.2.1.hw⟩, y.1.2.2⟩
      naturality := fun _ _ _ ↦ rfl }
  have hk : IsIso k := isIso_of_bijective _ fun V ↦
    ⟨fun y y' h ↦ Subtype.ext (Subtype.ext (congrArg (fun t ↦ t.1) h)),
      fun y ↦ ⟨⟨⟨y.1, ⟨y.2.1.1.1, y.2.1.1.2.2, y.2.1.2.2⟩, y.2.2⟩, y.2.1.1.2.1⟩, rfl⟩⟩
  have h₁ : IsA1Equiv (dis.map (k ≫ j)) := by
    rw [Functor.map_comp]
    exact (isA1Equiv_of_isIso _).comp hj
  refine .of_postcomp h₁ ?_
  have e : hpLineToPole S ≫ k ≫ j = i ≫ lineToY (VecCond.all S) := rfl
  rw [← Functor.map_comp, e, Functor.map_comp]
  exact hi.comp (isA1Equiv_lineToY (nisnevichLocal S) _)

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

/-- The point of the quaternionic line with given coordinates. -/
def hlineOfQuadric (p : Quadric R 2) : Tri R :=
  (Biv.ofK (1 + p.1.2.2) (-p.1.1 1) (-p.1.2.1 0) (-p.1.1 0) (p.1.2.1 1) (-p.1.2.2),
    Vec.zero, Vec.zero)

lemma hlineOfQuadric_mem (p : Quadric R 2) : IsLinePt (hlineOfQuadric p).1 Vec.zero Vec.zero := by
  have h : p.1.1 ⬝ᵥ p.1.2.1 = p.1.2.2 * (1 + p.1.2.2) := p.2
  rw [dotProduct, Fin.sum_univ_two] at h
  refine ⟨IsLine.isProj ⟨by ring, by linear_combination h⟩, ?_, ?_, act_vzero _, act_vzero _⟩ <;>
    ext <;> simp only [hlineOfQuadric, Biv.act, Biv.ofK, e₁, e₂, Vec.zero] <;> ring

lemma map_hlineOfQuadric (f : R →+* T) (p : Quadric R 2) :
    hlineOfQuadric (quadricMap f p) = (hlineOfQuadric p).map f := by
  refine Prod.ext (Biv.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (Prod.ext (map_vzero f).symm (map_vzero f).symm) <;>
  simp [hlineOfQuadric, quadricMap, Tri.map, Biv.map, Biv.ofK]

end Algebra

/-- The quadric `Q₄` as the quaternionic line. -/
def quadricToHLine : Qp S 1 ⟶ hpLine S where
  app V := TypeCat.ofHom fun p ↦ ⟨hlineOfQuadric (R := Fun V.unop) p,
    ⟨⟨hlineOfQuadric_mem p, act_vzero _, trivial⟩, rfl⟩, rfl⟩
  naturality _ _ g := typ_ext fun p ↦ Subtype.ext (map_hlineOfQuadric (pull g.unop) p)

theorem isIso_quadricToHLine : IsIso (quadricToHLine S) := by
  refine isIso_of_bijective _ fun V ↦ ⟨fun p q h ↦ ?_, fun y ↦ ?_⟩
  · have h' : hlineOfQuadric (R := Fun V.unop) p = hlineOfQuadric q := congrArg (fun t ↦ t.1) h
    refine q_ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) ?_
    · fin_cases i
      · exact neg_injective (congrArg (fun t ↦ t.1.a45) h')
      · exact neg_injective (congrArg (fun t ↦ t.1.a35) h')
    · fin_cases i
      · exact neg_injective (congrArg (fun t ↦ t.1.a36) h')
      · exact congrArg (fun t ↦ t.1.a46) h'
    · exact neg_injective (congrArg (fun t ↦ t.1.a56) h')
  · let z : Tri (Fun V.unop) := y.1
    have hl : IsLinePt z.1 Vec.zero Vec.zero := y.2.1.1.1
    have hA := eq_ofK hl.h₁ hl.h₂
    have t := hl.proj.tr
    have s := congrArg Biv.a12 hl.proj.sharp
    rw [hA] at t s
    simp only [Biv.tr, Biv.sharp, Biv.ofK, Biv.zero] at t s
    refine ⟨mkQ ![-z.1.a45, -z.1.a35] ![-z.1.a36, z.1.a46] (-z.1.a56) ?_, Subtype.ext ?_⟩
    · rw [dotProduct, Fin.sum_univ_two]
      change -z.1.a45 * -z.1.a36 + -z.1.a35 * z.1.a46 = _
      linear_combination s - z.1.a56 * t
    · refine Prod.ext (Eq.trans ?_ hA.symm) (Prod.ext y.2.2.symm y.2.1.2.symm)
      change Biv.ofK (1 + -z.1.a56) (- -z.1.a35) (- -z.1.a36) (- -z.1.a45) z.1.a46
        (- -z.1.a56) = _
      rw [neg_neg, neg_neg, neg_neg, neg_neg,
        show 1 + -z.1.a56 = z.1.a34 by linear_combination -t]

/-- The quadric `Q₄` in the complement of the pole. -/
def quadricToHPole : Qp S 1 ⟶ (hpPole S).pts := quadricToHLine S ≫ hpLineToPole S

theorem isA1Equiv_quadricToHPole : IsA1Equiv (dis.map (quadricToHPole S)) := by
  have := isIso_quadricToHLine S
  rw [quadricToHPole, Functor.map_comp]
  exact (isA1Equiv_of_isIso _).comp (isA1Equiv_hpLineToPole S)

/-! ## The cell -/

/-- The parameters `(g, x)`, an affine space of dimension eight. -/
def hpCellP : Pts S := triPts (fun _ y ↦ IsCell y ∧ y.2.2 = Vec.zero) fun g _ h ↦
  ⟨h.1.map (pull g), (congrArg (Vec.map (pull g)) h.2).trans (map_vzero _)⟩

/-- The map to the plane that gives the neighbourhood of the pole. Where `a₁₂` is invertible it is
an isomorphism onto an open part of the plane that contains the pole (`locSquare_hpCellUnit`,
`locSquare_hpCell`). -/
def hpCell : hpCellP S ⟶ hpT S where
  app _ := TypeCat.ofHom fun y ↦ ⟨cellPt y.1, cellPt_isCore y.1, cellPt_n y.2.2⟩
  naturality _ _ g := typ_ext fun y ↦ Subtype.ext (map_cellPt (pull g.unop) y.1).symm

/-- The affine space of dimension four of the parameters `(0, x)`. -/
def hpSliceP : Pts S := triPts (fun _ y ↦ (IsCell y ∧ y.2.2 = Vec.zero) ∧ y.1 = Biv.zero)
  fun g _ h ↦ ⟨((hpCellP S).map g.op ⟨_, h.1⟩).2,
    (congrArg (Biv.map (pull g)) h.2).trans (map_bzero _)⟩

/-- Its inclusion. -/
def hpSliceIncl : hpSliceP S ⟶ hpCellP S := triIncl fun _ _ h ↦ h.1

/-- The part of the parameters where `a₁₂` is invertible. -/
def hpCellUnit : Part (hpCellP S) := ⟨fun _ y ↦ IsUnit (cellPt y.1).1.a12, fun g y h ↦ by
  have e : (cellPt (y.1.map (pull g.unop))).1.a12 = pull g.unop (cellPt y.1).1.a12 :=
    (congrArg (fun t ↦ t.1.a12) (map_cellPt (pull g.unop) y.1)).symm
  change IsUnit (cellPt (y.1.map (pull g.unop))).1.a12
  rw [e]
  exact h.map _⟩

variable {S}

theorem locSquare_hpCellUnit : LocSquare (((hpPole S).comap (hpCell S)).comap (hpCellUnit S).ι).ι
    (Part.restr (hpCellUnit S).ι ((hpPole S).comap (hpCell S)))
    (hpCellUnit S).ι ((hpPole S).comap (hpCell S)).ι where
  w := rfl
  inj_i := Part.ι_injective _
  inj_j := Part.ι_injective _
  pull V b c h := ⟨⟨b, by
    change ((hpPole S).comap (hpCell S)).mem V ((hpCellUnit S).ι.app V b)
    rw [h]
    exact c.2⟩, rfl⟩
  cover V y := by
    obtain ⟨T, hT, k⟩ := cover_isUnit V (cellPt y.1).1.a12
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    have e : (cellPt (y.1.map (pull g))).1.a12 = pull g (cellPt y.1).1.a12 :=
      (congrArg (fun t ↦ t.1.a12) (map_cellPt (pull g) y.1)).symm
    rcases k g hg with k | k
    · refine .inr ⟨⟨(hpCellP S).map g.op y, ?_⟩, rfl⟩
      change IsUnit (cellPt (y.1.map (pull g))).1.a12
      rwa [e]
    · refine .inl ⟨⟨(hpCellP S).map g.op y, hpPole_mem_of_isUnit _ ?_⟩, rfl⟩
      change IsUnit (1 - (cellPt (y.1.map (pull g))).1.a12)
      rwa [e]
  glue V b b' h := by
    have e : b = b' := (hpCellUnit S).ι_injective _ h
    exact ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [e])⟩

theorem locSquare_hpCell : LocSquare ((hpPole S).comap ((hpCellUnit S).ι ≫ hpCell S)).ι
    (Part.restr ((hpCellUnit S).ι ≫ hpCell S) (hpPole S))
    ((hpCellUnit S).ι ≫ hpCell S) (hpPole S).ι where
  w := rfl
  inj_i := Part.ι_injective _
  inj_j := Part.ι_injective _
  pull V b c h := ⟨⟨b, by
    change (hpPole S).mem V (((hpCellUnit S).ι ≫ hpCell S).app V b)
    rw [h]
    exact c.2⟩, rfl⟩
  cover V y := by
    obtain ⟨T, hT, k⟩ := cover_isUnit V y.1.1.a12
    refine ⟨T, hT, fun W g hg ↦ (k g hg).symm.imp (fun k ↦ ?_) fun k ↦ ?_⟩
    · exact ⟨⟨(hpT S).map g.op y, hpPole_mem_of_isUnit _ k⟩, rfl⟩
    · let z := (hpT S).map g.op y
      have hz : IsUnit z.1.1.a12 := k
      have e := cellPt_cellInv z.2.1 (Ring.inverse_mul_cancel _ hz)
      refine ⟨⟨⟨cellInv (Ring.inverse z.1.1.a12) z.1, cellInv_isCell _ _, cellInv_k _ z.2.2⟩, ?_⟩,
        Subtype.ext e⟩
      change IsUnit (cellPt (cellInv _ z.1)).1.a12
      rwa [e]
  glue V b b' h := by
    have e : cellPt b.1.1 = cellPt b'.1.1 := congrArg (fun t ↦ t.1) h
    have k := cellInv_cellPt b.1.2.1 (Ring.inverse_mul_cancel _ b.2)
    have k' := cellInv_cellPt b'.1.2.1 (Ring.inverse_mul_cancel _ b'.2)
    have t : b = b' := Subtype.ext (Subtype.ext (by rw [← k, ← k', e]))
    exact ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [t])⟩

lemma hpCellPole_mem_iff {V} (y : (hpCellP S).obj V) :
    ((hpPole S).comap (hpCell S)).mem V y ↔
      ∀ x : V.unop.scheme, y.1.2.1.map (valAt x) ≠ Vec.zero := by
  refine (hpPole_mem_iff _).trans (forall_congr' fun x ↦ not_congr ?_)
  have hk : (y.1.map (valAt x)).2.2 = Vec.zero :=
    (congrArg (Vec.map (valAt x)) y.2.2).trans (map_vzero _)
  have e : (cellPt y.1).1.map (valAt x) = (cellPt (y.1.map (valAt x))).1 :=
    congrArg Prod.fst (map_cellPt (valAt x) y.1)
  change (off (cellPt y.1).1).map (valAt x) = _ ↔ _
  rw [map_off, e]
  exact ⟨fun h ↦ ((cellPt_pole_iff (y.2.1.map (valAt x))).1 ⟨cellPt_n hk, h⟩).1,
    fun h ↦ ((cellPt_pole_iff (y.2.1.map (valAt x))).2 ⟨h, hk⟩).2⟩

theorem hoCart_hpSliceIncl : HoCart (hpSliceIncl S) ((hpPole S).comap (hpCell S)) := by
  have fix {R : Type u} [CommRing R] {y : Tri R} (h : y.1 = Biv.zero) : scaleG y 0 = y :=
    Prod.ext ((scaleG_zero y).trans h.symm) rfl
  refine .of_equiv ?_ ?_
  · exact isA1Equiv_triIncl_of_scale _ scaleG scaleG_map
      (fun V y t l ↦ ⟨scaleG_isCell l.1 t, l.2⟩)
      scaleG_one (fun V y l ↦ ⟨⟨scaleG_isCell l.1 0, l.2⟩, scaleG_zero y⟩) fun V y l ↦ fix l.2
  · exact isA1Equiv_restr_triIncl _ _ scaleG scaleG_map
      (fun V y t l r ↦ ⟨⟨scaleG_isCell l.1 t, l.2⟩, (hpCellPole_mem_iff _).2
        ((hpCellPole_mem_iff (⟨y, l⟩ : (hpCellP S).obj (op V))).1 r)⟩)
      scaleG_one (fun V y l ↦ ⟨⟨scaleG_isCell l.1 0, l.2⟩, scaleG_zero y⟩) fun V y l ↦ fix l.2

theorem hoCart_hpCell : HoCart (hpCell S) (hpPole S) :=
  (hoCart_comp_iff (.of_locSquare (nisnevichLocal S) locSquare_hpCellUnit)).1
    (.of_locSquare (nisnevichLocal S) locSquare_hpCell)

variable (S)

/-- The affine space `𝔸⁴`. -/
def aff4 : Pts S where
  obj V := Fin 4 → Fun V.unop
  map g := TypeCat.ofHom fun f i ↦ pull g.unop (f i)
  map_id V := typ_ext fun _ : Fin 4 → Fun V.unop ↦ funext fun _ ↦ pull_id (U := V.unop) _
  map_comp {U _ _} g h := typ_ext fun _ : Fin 4 → Fun U.unop ↦
    funext fun _ ↦ pull_comp h.unop g.unop _

/-- `𝔸⁴ ∖ 0` in `𝔸⁴`. -/
def puncturedIncl₄ : nz S 3 ⋙ CategoryTheory.forget Pointed.{u} ⟶ aff4 S where
  app _ := TypeCat.ofHom fun x ↦ crd x
  naturality _ _ _ := rfl

lemma puncturedIncl₄_injective (V) : Function.Injective ((puncturedIncl₄ S).app V) :=
  fun _ _ h ↦ Subtype.ext h

/-- `𝔸⁴` is contractible. -/
theorem a1Contr_aff4 : A1Contr (aff4 S) := by
  let s : ptP S ⟶ aff4 S :=
    { app := fun V ↦ TypeCat.ofHom fun _ ↦ (0 : Fin 4 → Fun V.unop)
      naturality := fun _ _ g ↦ typ_ext fun _ ↦ funext fun _ ↦ (map_zero (pull g.unop)).symm }
  let K : timesLine (aff4 S) ⟶ aff4 S :=
    { app := fun V ↦ TypeCat.ofHom fun a i ↦ a.2 * (a.1 i : Fun V.unop)
      naturality := fun _ _ g ↦ typ_ext fun _ ↦ funext fun _ ↦ (map_mul (pull g.unop) _ _).symm }
  refine (isA1Equiv_of_lineRetract s (toPtP (aff4 S)) rfl K ?_ ?_).2
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ funext fun i ↦ ?_)
    change ((0 : ℤ) : Fun V.unop) * _ = 0
    rw [Int.cast_zero, zero_mul]
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ funext fun i ↦ ?_)
    change ((1 : ℤ) : Fun V.unop) * _ = _
    rw [Int.cast_one, one_mul]
    rfl

/-- The coordinates of the cell: `f` goes to the plane spanned by `ℓ + x` and `m`, where `ℓ`, `m`
are the first two basis vectors and `x = (f₂, f₃, f₀, -f₁)` in the four others. -/
def affToSlice₄ : aff4 S ⟶ hpSliceP S where
  app V := TypeCat.ofHom fun f : Fin 4 → Fun V.unop ↦
    ⟨(Biv.zero, ⟨0, 0, f 2, f 3, f 0, -f 1⟩, Vec.zero), ⟨⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext (Prod.ext (map_bzero (pull g.unop)).symm
    (Prod.ext (Vec.ext (map_zero (pull g.unop)).symm (map_zero (pull g.unop)).symm rfl rfl rfl
      (map_neg (pull g.unop) _).symm) (map_vzero (pull g.unop)).symm))

theorem isIso_affToSlice₄ : IsIso (affToSlice₄ S) := by
  refine isIso_of_bijective _ fun V ↦ ⟨fun f f' h ↦ ?_, fun y ↦ ?_⟩
  · have h₁ := congrArg (fun t ↦ t.1.2.1) h
    refine funext fun i ↦ ?_
    fin_cases i
    · exact congrArg Vec.x5 h₁
    · exact neg_injective (congrArg Vec.x6 h₁)
    · exact congrArg Vec.x3 h₁
    · exact congrArg Vec.x4 h₁
  · let z : Tri (Fun V.unop) := y.1
    refine ⟨![z.2.1.x5, -z.2.1.x6, z.2.1.x3, z.2.1.x4], Subtype.ext (Prod.ext y.2.2.symm
      (Prod.ext (Eq.trans ?_ y.2.1.1.hx.symm) y.2.1.2.symm))⟩
    exact Vec.ext rfl rfl rfl rfl rfl (neg_neg _)

/-- The cell in the plane. -/
def cell4 : aff4 S ⟶ hpT S := affToSlice₄ S ≫ hpSliceIncl S ≫ hpCell S

variable {S} in
/-- The cell meets the complement of the pole in `𝔸⁴ ∖ 0`. -/
lemma cell4_mem_iff {V : (SmFtSite S)ᵒᵖ} (f : (aff4 S).obj V) :
    ((hpPole S).comap (cell4 S)).mem V f ↔ Nz (V := V.unop) (n := 3) f := by
  refine (hpCellPole_mem_iff ((affToSlice₄ S ≫ hpSliceIncl S).app V f)).trans
    (Iff.trans ?_ nz_iff.symm)
  refine forall_congr' fun x ↦ ?_
  have e : (∃ i, x ∈ V.unop.scheme.basicOpen (f i : Fun V.unop)) ↔
      ¬ ∀ i, valAt (V := V.unop) x (f i) = 0 := by
    simp only [mem_basicOpen_iff_valAt, ne_eq, not_forall]
  rw [e]
  have n (a : Fun V.unop) : valAt (V := V.unop) x (-a) = 0 ↔ valAt x a = 0 := by
    rw [map_neg, neg_eq_zero]
  refine not_congr ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · fin_cases i
    · exact congrArg Vec.x5 h
    · exact (n _).1 (congrArg Vec.x6 h)
    · exact congrArg Vec.x3 h
    · exact congrArg Vec.x4 h
  · exact Vec.ext (map_zero _) (map_zero _) (h 2) (h 3) (h 0) ((n _).2 (h 1))

/-- *The attaching map* `𝔸⁴ ∖ 0 ⟶ hpPole S`: the cell, away from the origin. -/
def attach₄ : nz S 3 ⋙ CategoryTheory.forget Pointed.{u} ⟶ (hpPole S).pts :=
  Part.lift (puncturedIncl₄ S ≫ cell4 S) (hpPole S) fun _ x ↦ (cell4_mem_iff _).2 x.2

lemma attach₄_w : puncturedIncl₄ S ≫ cell4 S = attach₄ S ≫ (hpPole S).ι := rfl

/-- `𝔸⁴ ∖ 0` as the part of the cell over the complement of the pole. -/
def puncturedToPart₄ : nz S 3 ⋙ CategoryTheory.forget Pointed.{u} ⟶
    ((hpPole S).comap (hpSliceIncl S ≫ hpCell S)).pts :=
  Part.lift (puncturedIncl₄ S ≫ affToSlice₄ S) _ fun _ x ↦ (cell4_mem_iff _).2 x.2

theorem isIso_puncturedToPart₄ : IsIso (puncturedToPart₄ S) := by
  have hi := isIso_affToSlice₄ S
  have hb (V) : Function.Bijective ((affToSlice₄ S).app V) :=
    (isIso_iff_bijective _).1 inferInstance
  refine isIso_of_bijective _ fun V ↦ ⟨fun x y h ↦ ?_, fun y ↦ ?_⟩
  · exact Subtype.ext ((hb V).1 (congrArg (fun t ↦ t.1) h))
  · obtain ⟨f, hf⟩ := (hb V).2 y.1
    refine ⟨⟨f, (cell4_mem_iff f).1 ?_⟩, Subtype.ext hf⟩
    change ((hpPole S).comap (hpSliceIncl S ≫ hpCell S)).mem V ((affToSlice₄ S).app V f)
    rw [hf]
    exact y.2

lemma puncturedToPart₄_ι : puncturedIncl₄ S ≫ affToSlice₄ S =
    puncturedToPart₄ S ≫ ((hpPole S).comap (hpSliceIncl S ≫ hpCell S)).ι := rfl

lemma puncturedToPart₄_restr : attach₄ S ≫ 𝟙 _ =
    puncturedToPart₄ S ≫ Part.restr (hpSliceIncl S ≫ hpCell S) (hpPole S) := rfl

/-- *The quaternionic plane is the pushout of `𝔸⁴ ⟵ 𝔸⁴ ∖ 0 ⟶ hpPole S`.* -/
theorem isA1Equiv_hp2 :
    IsA1Equiv (dis.map (pushout.desc (cell4 S) (hpPole S).ι (attach₄_w S))) := by
  have hi := isIso_affToSlice₄ S
  have ha := isIso_puncturedToPart₄ S
  have m := isA1Equiv_pushoutMap (puncturedIncl₄_injective S)
    ((hpPole S).comap (hpSliceIncl S ≫ hpCell S)).ι_injective
    (isA1Equiv_of_isIso (dis.map (puncturedToPart₄ S)))
    (isA1Equiv_of_isIso (dis.map (affToSlice₄ S)))
    (isA1Equiv_of_isIso (dis.map (𝟙 (hpPole S).pts)))
    (puncturedToPart₄_ι S) (puncturedToPart₄_restr S)
  exact (isA1Equiv_desc_iff (e₁ := puncturedToPart₄_ι S) (e₂ := puncturedToPart₄_restr S) m
    (attach₄_w S) (Part.restr_w (hpSliceIncl S ≫ hpCell S) (hpPole S)) rfl
    (Category.id_comp _).symm).2 ((hoCart_comp_iff hoCart_hpSliceIncl).2 hoCart_hpCell)

end AtlasOfSpheres.OP2.Symplectic

end
