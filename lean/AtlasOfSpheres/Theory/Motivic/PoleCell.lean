import AtlasOfSpheres.Theory.Motivic.HomotopyExcision

/-!
# The cell that is transversal to the pole

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Near the pole, the bundle over the quaternionic plane has the coordinates `(g, x, k)` in `K³`: the
plane of `e` is spanned by `(1 - ω(x, g)) ℓ + x` and `m + g`, and `n` is
`k + ω(k, x) (m + g) - ω(k, g) ℓ`. These are coordinates where `a₁₂` is invertible, a Zariski
neighbourhood of the pole. For `g = 0` they give the cell `topCell S`, a map from an affine space of
dimension eight.

Main result: `hoCart_topCell`, from the hypothesis `NisnevichLocal S`: the plane is the homotopy
pushout of this cell and of the complement of the pole. By `topCell_mem_iff` the cell meets that
complement in the complement of the origin.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

/-- The first basis vector of the plane with the parameters `g`, `x`. -/
def cellV₁ (g x : Vec R) : Vec R := ⟨1 - Vec.form x.inK g.inK, 0, x.x3, x.x4, x.x5, x.x6⟩

/-- The second basis vector. -/
def cellV₂ (g : Vec R) : Vec R := ⟨0, 1, g.x3, g.x4, g.x5, g.x6⟩

/-- The vector orthogonal to the plane, with the parameter `k`. -/
def cellN (g x k : Vec R) : Vec R :=
  ⟨-Vec.form k.inK g.inK, Vec.form k.inK x.inK, k.x3 + Vec.form k.inK x.inK * g.x3,
    k.x4 + Vec.form k.inK x.inK * g.x4, k.x5 + Vec.form k.inK x.inK * g.x5,
    k.x6 + Vec.form k.inK x.inK * g.x6⟩

/-- A vector of `K` as a bivector. -/
def rowB (g : Vec R) : Biv R := ⟨0, g.x3, g.x4, g.x5, g.x6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The vector of `K` in the first row of a bivector. -/
def Biv.row (A : Biv R) : Vec R := ⟨0, 0, A.a13, A.a14, A.a15, A.a16⟩

/-- The parameters `(g, x, k)` of the neighbourhood of the pole, with `g` as a bivector. -/
structure IsCell (y : Tri R) : Prop where
  /-- The first entry is the vector `g` of `K`. -/
  hg : y.1 = rowB y.1.row
  /-- `x` lies in `K`. -/
  hx : y.2.1 = y.2.1.inK
  /-- `k` lies in `K`. -/
  hk : y.2.2 = y.2.2.inK

/-- The point of the bundle with the given parameters. -/
def cellPt (y : Tri R) : Tri R :=
  (Biv.wedge (cellV₁ y.1.row y.2.1) (cellV₂ y.1.row), cellN y.1.row y.2.1 y.2.2, Vec.zero)

/-- The points of the bundle with `w' = 0`. -/
structure IsCore (y : Tri R) : Prop where
  /-- `e` is a projection. -/
  proj : IsProj y.1
  /-- `n` is orthogonal to its plane. -/
  act_n : Biv.act y.1 y.2.1 = Vec.zero
  /-- `w'` is zero. -/
  hw : y.2.2 = Vec.zero

lemma map_form_inK (f : R →+* T) (a b : Vec R) :
    f (Vec.form a.inK b.inK) = Vec.form (a.map f).inK (b.map f).inK := by
  rw [map_form, map_inK, map_inK]

lemma map_cellPt (f : R →+* T) (y : Tri R) : (cellPt y).map f = cellPt (y.map f) := by
  refine Prod.ext ?_ (Prod.ext ?_ (map_vzero f))
  · change Biv.map f (Biv.wedge _ _) = Biv.wedge _ _
    rw [map_wedge]
    congr 1
    · ext <;> simp only [cellV₁, Vec.map, map_sub, map_one, map_zero, map_form_inK] <;> rfl
    · ext <;> simp only [cellV₂, Vec.map, map_one, map_zero] <;> rfl
  · change Vec.map f (cellN _ _ _) = cellN _ _ _
    ext <;> simp only [cellN, Vec.map, map_add, map_neg, map_mul, map_form_inK] <;> rfl

lemma cellPt_isCore (y : Tri R) : IsCore (cellPt y) := by
  refine ⟨⟨?_, ?_⟩, ?_, rfl⟩
  · simp only [cellPt, Biv.tr, Biv.wedge, cellV₁, cellV₂, Vec.form, Vec.inK]
    ring
  · ext <;> simp only [cellPt, Biv.sharp, Biv.wedge, Biv.zero] <;> ring
  · ext <;> simp only [cellPt, Biv.act, Biv.wedge, cellV₁, cellV₂, cellN, Vec.form, Vec.inK,
      Vec.zero] <;> ring

/-- The parameters of a point of the bundle where `a₁₂` has the inverse `q`. -/
def cellInv (q : R) (y : Tri R) : Tri R :=
  (rowB (Vec.smul q y.1.row), ⟨0, 0, -y.1.a23, -y.1.a24, -y.1.a25, -y.1.a26⟩,
    ⟨0, 0, y.2.1.x3 - y.2.1.x2 * (q * y.1.a13), y.2.1.x4 - y.2.1.x2 * (q * y.1.a14),
      y.2.1.x5 - y.2.1.x2 * (q * y.1.a15), y.2.1.x6 - y.2.1.x2 * (q * y.1.a16)⟩)

lemma cellInv_isCell (q : R) (y : Tri R) : IsCell (cellInv q y) := ⟨rfl, rfl, rfl⟩

lemma cellInv_cellPt {q : R} {y : Tri R} (h : IsCell y) (hq : q * (cellPt y).1.a12 = 1) :
    cellInv q (cellPt y) = y := by
  change q * ((1 - Vec.form y.2.1.inK y.1.row.inK) * 1 - 0 * 0) = 1 at hq
  simp only [Vec.form, Vec.inK, Biv.row] at hq
  refine Prod.ext (Eq.trans ?_ h.hg.symm) (Prod.ext (Eq.trans ?_ h.hx.symm)
    (Eq.trans ?_ h.hk.symm))
  · ext <;> simp only [cellInv, cellPt, rowB, Biv.row, Vec.smul, Biv.wedge, cellV₁, cellV₂,
      Vec.form, Vec.inK]
    · linear_combination y.1.a13 * hq
    · linear_combination y.1.a14 * hq
    · linear_combination y.1.a15 * hq
    · linear_combination y.1.a16 * hq
  · ext <;> simp only [cellInv, cellPt, Vec.inK, Biv.wedge, cellV₁, cellV₂] <;> ring
  · have l : (cellPt y).2.1.x2 = Vec.form y.2.2.inK y.2.1.inK := rfl
    simp only [cellInv, l]
    generalize hl : Vec.form y.2.2.inK y.2.1.inK = l
    simp only [Vec.form, Vec.inK] at hl
    ext <;> simp only [cellPt, Vec.inK, Biv.wedge, cellV₁, cellV₂, cellN, Biv.row, Vec.form]
    · linear_combination (-l * y.1.a13) * hq + y.1.a13 * hl
    · linear_combination (-l * y.1.a14) * hq + y.1.a14 * hl
    · linear_combination (-l * y.1.a15) * hq + y.1.a15 * hl
    · linear_combination (-l * y.1.a16) * hq + y.1.a16 * hl

lemma cellPt_cellInv {q : R} {y : Tri R} (h : IsCore y) (hq : q * y.1.a12 = 1) :
    cellPt (cellInv q y) = y := by
  have t := h.proj.tr
  have s := h.proj.sharp
  have a := h.act_n
  simp only [Biv.sharp, Biv.zero, Biv.ext_iff] at s
  simp only [Biv.act, Vec.zero, Vec.ext_iff] at a
  simp only [Biv.tr] at t
  obtain ⟨-, -, -, -, -, -, -, -, -, s₃₄, s₃₅, s₃₆, s₄₅, s₄₆, s₅₆⟩ := s
  obtain ⟨a₁, a₂, -⟩ := a
  have e₃₄ : y.1.a34 = q * (y.1.a13 * y.1.a24 - y.1.a14 * y.1.a23) := by
    linear_combination q * s₅₆ - y.1.a34 * hq
  have e₃₅ : y.1.a35 = q * (y.1.a13 * y.1.a25 - y.1.a15 * y.1.a23) := by
    linear_combination -q * s₃₅ - y.1.a35 * hq
  have e₃₆ : y.1.a36 = q * (y.1.a13 * y.1.a26 - y.1.a16 * y.1.a23) := by
    linear_combination -q * s₃₆ - y.1.a36 * hq
  have e₄₅ : y.1.a45 = q * (y.1.a14 * y.1.a25 - y.1.a15 * y.1.a24) := by
    linear_combination -q * s₄₅ - y.1.a45 * hq
  have e₄₆ : y.1.a46 = q * (y.1.a14 * y.1.a26 - y.1.a16 * y.1.a24) := by
    linear_combination -q * s₄₆ - y.1.a46 * hq
  have e₅₆ : y.1.a56 = q * (y.1.a15 * y.1.a26 - y.1.a16 * y.1.a25) := by
    linear_combination q * s₃₄ - y.1.a56 * hq
  have hc : 1 - Vec.form (cellInv q y).2.1.inK (cellInv q y).1.row.inK = y.1.a12 := by
    simp only [cellInv, rowB, Biv.row, Vec.smul, Vec.inK, Vec.form]
    linear_combination -t + e₃₄ + e₅₆
  have hl : Vec.form (cellInv q y).2.2.inK (cellInv q y).2.1.inK = y.2.1.x2 := by
    simp only [cellInv, Vec.inK, Vec.form]
    linear_combination -a₂ - y.2.1.x2 * e₃₄ - y.2.1.x2 * e₅₆ + y.2.1.x2 * t
  refine Prod.ext ?_ (Prod.ext ?_ h.hw.symm)
  · ext <;> simp only [cellPt, Biv.wedge, cellV₁, cellV₂, hc]
    · ring
    all_goals simp only [cellInv, rowB, Biv.row, Vec.smul]
    · linear_combination y.1.a13 * hq
    · linear_combination y.1.a14 * hq
    · linear_combination y.1.a15 * hq
    · linear_combination y.1.a16 * hq
    · ring
    · ring
    · ring
    · ring
    · linear_combination -e₃₄
    · linear_combination -e₃₅
    · linear_combination -e₃₆
    · linear_combination -e₄₅
    · linear_combination -e₄₆
    · linear_combination -e₅₆
  · ext <;> simp only [cellPt, cellN, hl]
    · simp only [cellInv, rowB, Biv.row, Vec.smul, Vec.inK, Vec.form]
      linear_combination y.2.1.x1 * hq - q * a₁
    all_goals simp only [cellInv, rowB, Biv.row, Vec.smul]
    all_goals ring

/-- Where `n` and `off e` vanish, the parameters `x` and `k` vanish. -/
lemma cellPt_pole_iff {y : Tri R} (h : IsCell y) :
    (cellPt y).2.1 = Vec.zero ∧ off (cellPt y).1 = Vec.zero ↔
      y.2.1 = Vec.zero ∧ y.2.2 = Vec.zero := by
  constructor
  · rintro ⟨h₁, h₂⟩
    have hx : y.2.1 = Vec.zero := by
      rw [h.hx]
      simp only [off, cellPt, Vec.lin, Biv.act, Biv.wedge, cellV₁, cellV₂, e₁, Vec.zero,
        Vec.ext_iff] at h₂
      ext <;> simp only [Vec.inK, Vec.zero]
      · linear_combination -h₂.2.2.1
      · linear_combination -h₂.2.2.2.1
      · linear_combination -h₂.2.2.2.2.1
      · linear_combination -h₂.2.2.2.2.2
    refine ⟨hx, ?_⟩
    rw [h.hk]
    simp only [cellPt, cellN, Vec.zero, Vec.ext_iff] at h₁
    obtain ⟨-, l, k₃, k₄, k₅, k₆⟩ := h₁
    rw [l] at k₃ k₄ k₅ k₆
    ext <;> simp only [Vec.inK, Vec.zero]
    · linear_combination k₃
    · linear_combination k₄
    · linear_combination k₅
    · linear_combination k₆
  · rintro ⟨hx, hk⟩
    constructor
    · ext <;> simp only [cellPt, cellN, hx, hk, Vec.zero, Vec.inK, Vec.form] <;> ring
    · ext <;> simp only [cellPt, off, Vec.lin, Biv.act, Biv.wedge, cellV₁, cellV₂, e₁, hx,
        Vec.zero, Vec.inK, Vec.form] <;> ring

lemma IsCell.map (f : R →+* T) {y : Tri R} (h : IsCell y) : IsCell (y.map f) where
  hg := by
    have k := congrArg (Biv.map f) h.hg
    refine k.trans ?_
    ext <;> simp only [Biv.map, rowB, Biv.row, Tri.map, map_zero]
  hx := (congrArg (Vec.map f) h.hx).trans (map_inK f _)
  hk := (congrArg (Vec.map f) h.hk).trans (map_inK f _)

lemma IsCore.isBundle {y : Tri R} (h : IsCore y) : IsBundle y :=
  ⟨h.proj, h.act_n, by rw [h.hw]; exact act_vzero _⟩

lemma IsCore.map (f : R →+* T) {y : Tri R} (h : IsCore y) : IsCore (y.map f) :=
  ⟨(h.isBundle.map f).proj, (h.isBundle.map f).act_n, (congrArg (Vec.map f) h.hw).trans
    (map_vzero f)⟩

/-- The scaling of the parameter `g`. -/
def scaleG (y : Tri R) (t : R) : Tri R := (Biv.comb t y.1 0 y.1 0 y.1, y.2.1, y.2.2)

lemma scaleG_map (f : R →+* T) (y : Tri R) (t : R) :
    scaleG (y.map f) (f t) = (scaleG y t).map f := by
  refine Prod.ext ?_ rfl
  ext <;> simp only [scaleG, Tri.map, Biv.map, Biv.comb, map_add, map_mul, map_zero]

lemma scaleG_one (y : Tri R) : scaleG y 1 = y := by
  refine Prod.ext ?_ rfl
  ext <;> simp only [scaleG, Biv.comb] <;> ring

lemma scaleG_isCell {y : Tri R} (h : IsCell y) (t : R) : IsCell (scaleG y t) := by
  refine ⟨?_, h.hx, h.hk⟩
  change Biv.comb t y.1 0 y.1 0 y.1 = rowB (Biv.comb t y.1 0 y.1 0 y.1).row
  rw [h.hg]
  ext <;> simp only [Biv.comb, rowB, Biv.row] <;> ring

lemma scaleG_zero (y : Tri R) : (scaleG y 0).1 = Biv.zero := by
  ext <;> simp only [scaleG, Biv.comb, Biv.zero] <;> ring

end Algebra

variable {S : Scheme.{u}}

/-! ## Parts of presheaves of triples and scaling -/

/-- *Scaling on a part*: if a scaling contracts the triples with the condition `c` to those with
`d`, and preserves a part `R`, then the inclusion is an A¹-equivalence over `R` as well. -/
theorem isA1Equiv_restr_triIncl {c d : ∀ V : SmFtSite S, Tri (Fun V) → Prop} {hc hd}
    (h : ∀ V y, d V y → c V y) (R : Part (triPts c hc))
    (σ : ∀ {R : Type u} [CommRing R], Tri R → R → Tri R)
    (σ_map : ∀ {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (y : Tri R) (t : R),
      σ (y.map f) (f t) = (σ y t).map f)
    (σ_mem : ∀ V y t (k : c V y), R.mem (op V) ⟨y, k⟩ → ∃ k, R.mem (op V) ⟨σ y t, k⟩)
    (σ_one : ∀ {R : Type u} [CommRing R] (y : Tri R), σ y 1 = y)
    (σ_zero : ∀ V y, c V y → d V (σ y 0)) (σ_fix : ∀ V y, d V y → σ y 0 = y) :
    IsA1Equiv (dis.map (Part.restr (triIncl h : triPts d hd ⟶ triPts c hc) R)) := by
  let i : triPts d hd ⟶ triPts c hc := triIncl h
  let e : ∀ V : SmFtSite S, Tri (Fun V) → Prop := fun V y ↦ ∃ k : c V y, R.mem (op V) ⟨y, k⟩
  have he : ∀ {V W : SmFtSite S} (g : W ⟶ V) y, e V y → e W (y.map (pull g)) :=
    fun g y ⟨k, l⟩ ↦ ⟨hc g y k, R.map g.op ⟨y, k⟩ l⟩
  let e' : ∀ V : SmFtSite S, Tri (Fun V) → Prop :=
    fun V y ↦ ∃ k : d V y, R.mem (op V) ⟨y, h V y k⟩
  have he' : ∀ {V W : SmFtSite S} (g : W ⟶ V) y, e' V y → e' W (y.map (pull g)) :=
    fun g y ⟨k, l⟩ ↦ ⟨hd g y k, R.map g.op ⟨y, h _ _ k⟩ l⟩
  have k₁ : IsA1Equiv (dis.map (triIncl (fun V y l ↦ ⟨h V y l.1, l.2⟩) :
      triPts e' he' ⟶ triPts e he)) :=
    isA1Equiv_triIncl_of_scale _ σ σ_map (fun V y t l ↦ σ_mem V y t l.1 l.2) σ_one
      (fun V y l ↦ ⟨σ_zero V y l.1, (σ_mem V y 0 l.1 l.2).2⟩) fun V y l ↦ σ_fix V y l.1
  have k₂ : IsA1Equiv (dis.map (triPart (hd := he) R fun _ _ l ↦ l)) :=
    isA1Equiv_triPart R _ fun _ _ k l ↦ ⟨k, l⟩
  have k₃ : IsA1Equiv (dis.map (triPart (hd := he') (R.comap i) fun _ _ l ↦ l)) :=
    isA1Equiv_triPart (R.comap i) _ fun _ _ k l ↦ ⟨k, l⟩
  refine .of_precomp k₃ ?_
  have k := k₁.comp k₂
  rw [← Functor.map_comp] at k ⊢
  exact k

/-! ## The complement of the pole, in the bundle -/

lemma polePart_mem_iff {V} (y : (planeP S).obj V) : (polePart S).mem V y ↔
    ∀ x : V.unop.scheme, ¬(y.1.2.1.map (valAt x) = Vec.zero ∧
      (off y.1.1).map (valAt x) = Vec.zero) := by
  have k {n : Vec (Fun V.unop)} {x : V.unop.scheme} (h : n.map (valAt x) = Vec.zero) (i) :
      x ∉ V.unop.scheme.basicOpen (n.crd i) := fun hi ↦
    (mem_basicOpen_iff_valAt _ x).1 hi (by
      rw [← crd_map, h]
      fin_cases i <;> rfl)
  constructor
  · rintro h x ⟨h₁, h₂⟩
    rcases h x with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact k h₁ i hi
    · exact k h₂ i hi
  · intro h x
    by_contra hx
    rw [not_or, not_exists, not_exists] at hx
    exact h x ⟨valAt_vec_eq_zero _ x hx.1, valAt_vec_eq_zero _ x hx.2⟩

variable (S)

/-- *The map from the bundle to the plane* that extends the chart. -/
def bundleToPlane : bundleP S ⟶ planeP S where
  app _ := TypeCat.ofHom fun y ↦
    ⟨y.1.toPlane, y.2.proj.isPlane y.2.act_n y.2.act_w (by rw [Tri.c]; ring)⟩
  naturality _ _ g := typ_ext fun y ↦ Subtype.ext (Tri.toPlane_map (pull g.unop) y.1)

/-- The preimage of the complement of the pole in the bundle. -/
abbrev bundlePole : Part (bundleP S) := (polePart S).comap (bundleToPlane S)

variable {S}

lemma bundlePole_mem_iff {V} (y : (bundleP S).obj V) : (bundlePole S).mem V y ↔
    ∀ x : V.unop.scheme, ¬(y.1.2.1.map (valAt x) = Vec.zero ∧
      (off y.1.1).map (valAt x) = Vec.zero) := by
  refine (polePart_mem_iff _).trans (forall_congr' fun x ↦ not_congr (and_congr_right fun hn ↦ ?_))
  have e : y.1.toPlane.1.map (valAt x) = y.1.1.map (valAt x) :=
    (congrArg Prod.fst (Tri.toPlane_map (valAt x) y.1)).symm.trans (toPlane_of_zero hn)
  change (off y.1.toPlane.1).map (valAt x) = _ ↔ _
  rw [map_off, map_off, e]

lemma bundlePole_mem_of_isUnit {V} (y : (bundleP S).obj V) (h : IsUnit (1 - y.1.1.a12)) :
    (bundlePole S).mem V y := (bundlePole_mem_iff y).2 fun x ⟨_, k⟩ ↦ by
  have e : (off y.1.1).x1 = 1 - y.1.1.a12 := by
    simp only [off, Vec.lin, Biv.act, e₁]
    ring
  have z : valAt x (off y.1.1).x1 = 0 := congrArg Vec.x1 k
  rw [e] at z
  exact (h.map (valAt x)).ne_zero z

/-- A function or its difference from one is locally invertible. -/
lemma cover_isUnit (V : SmFtSite S) (f : Fun V) : ∃ T : Sieve V, NisCover T ∧
    ∀ ⦃W⦄ (g : W ⟶ V), T g → IsUnit (pull g f) ∨ IsUnit (1 - pull g f) := by
  let T : Sieve V :=
    { arrows := fun W g ↦ IsUnit (pull g f) ∨ IsUnit (1 - pull g f)
      downward_closed := by
        intro W Z g hg k
        rw [pull_comp]
        refine hg.imp (fun h ↦ h.map _) fun h ↦ ?_
        have e := h.map (pull k)
        rwa [map_sub, map_one] at e }
  refine ⟨T, nisCover_of_isUnit (fun b : Bool ↦ if b then f else 1 - f) (fun x ↦ ?_) T
    (fun W g b hb ↦ ?_), fun W g hg ↦ hg⟩
  · by_cases h : valAt x f = 0
    · refine ⟨false, (mem_basicOpen_iff_valAt _ x).2 ?_⟩
      change valAt x (1 - f) ≠ 0
      rw [map_sub, h, map_one, sub_zero]
      exact one_ne_zero
    · exact ⟨true, (mem_basicOpen_iff_valAt _ x).2 h⟩
  · cases b
    · refine .inr ?_
      have e : pull g (1 - f) = 1 - pull g f := by rw [map_sub, map_one]
      rw [← e]
      exact hb
    · exact .inl hb

variable (S)

/-- The part `w' = 0` of the bundle. -/
def coreP : Pts S := triPts (fun _ y ↦ IsCore y) fun g _ h ↦ h.map (pull g)

/-- Its inclusion. -/
def coreIncl : coreP S ⟶ bundleP S := triIncl fun _ _ h ↦ h.isBundle

/-- The parameters `(g, x, k)`, an affine space of dimension twelve. -/
def cellP : Pts S := triPts (fun _ y ↦ IsCell y) fun g _ h ↦ h.map (pull g)

/-- The neighbourhood of the pole. -/
def cellToCore : cellP S ⟶ coreP S where
  app _ := TypeCat.ofHom fun y ↦ ⟨cellPt y.1, cellPt_isCore y.1⟩
  naturality _ _ g := typ_ext fun y ↦ Subtype.ext (map_cellPt (pull g.unop) y.1).symm

/-- *The affine space of dimension eight* of the parameters `(0, x, k)`. -/
def sliceP : Pts S := triPts (fun _ y ↦ IsCell y ∧ y.1 = Biv.zero) fun g _ h ↦
  ⟨h.1.map (pull g), (congrArg (Biv.map (pull g)) h.2).trans (map_bzero _)⟩

/-- Its inclusion. -/
def sliceIncl : sliceP S ⟶ cellP S := triIncl fun _ _ h ↦ h.1

/-- *The cell transversal to the pole*, `(x, k) ↦ ((ℓ + x) ∧ m, k + ω(k, x) m, 0)`. -/
def topCell : sliceP S ⟶ planeP S := sliceIncl S ≫ cellToCore S ≫ coreIncl S ≫ bundleToPlane S

variable {S}

theorem hoCart_bundleToPlane (H : NisnevichLocal S) : HoCart (bundleToPlane S) (polePart S) := by
  have n₁ (V) (c : (planeNP S).obj V) : (polePart S).mem V ((planeIncl S).app V c) :=
    fun x ↦ .inl (c.2.2 x)
  have n₂ (V) (c : (bundleNP S).obj V) : (bundlePole S).mem V ((bundleIncl S).app V c) :=
    fun x ↦ .inl (c.2.2 x)
  have h₁ : HoCart (chartToBundle S ≫ bundleToPlane S) (polePart S) :=
    .of_locSquare H ((locSquare_plane S).enlarge (polePart S) n₁)
  have h₂ : HoCart (chartToBundle S) (bundlePole S) :=
    .of_locSquare H ((locSquare_bundle S).enlarge (bundlePole S) n₂)
  exact (hoCart_comp_iff h₂).1 h₁

theorem hoCart_coreIncl : HoCart (coreIncl S) (bundlePole S) := by
  refine .of_equiv ?_ ?_
  · exact isA1Equiv_triIncl_of_scale _ scaleW scaleW_map
      (fun V y t l ↦ ⟨l.proj, l.act_n, act_scaleW l.act_w t⟩) scaleW_one
      (fun _ _ l ↦ ⟨l.proj, l.act_n, smul_zero_left _⟩)
      fun V y l ↦ Prod.ext rfl (Prod.ext rfl ((smul_zero_left _).trans l.hw.symm))
  · exact isA1Equiv_restr_triIncl _ _ scaleW scaleW_map
      (fun V y t l r ↦ ⟨⟨l.proj, l.act_n, act_scaleW l.act_w t⟩, (bundlePole_mem_iff _).2
        ((bundlePole_mem_iff (⟨y, l⟩ : (bundleP S).obj (op V))).1 r)⟩) scaleW_one
      (fun _ _ l ↦ ⟨l.proj, l.act_n, smul_zero_left _⟩)
      fun V y l ↦ Prod.ext rfl (Prod.ext rfl ((smul_zero_left _).trans l.hw.symm))

/-- The part of the parameters where `a₁₂` is invertible. -/
def cellUnit (S : Scheme.{u}) : Part (cellP S) := ⟨fun _ y ↦ IsUnit (cellPt y.1).1.a12,
    fun g y h ↦ by
  have e : (cellPt (y.1.map (pull g.unop))).1.a12 = pull g.unop (cellPt y.1).1.a12 :=
    (congrArg (fun t ↦ t.1.a12) (map_cellPt (pull g.unop) y.1)).symm
  change IsUnit (cellPt (y.1.map (pull g.unop))).1.a12
  rw [e]
  exact h.map _⟩

theorem locSquare_cellUnit : LocSquare
    ((((bundlePole S).comap (coreIncl S)).comap (cellToCore S)).comap (cellUnit S).ι).ι
    (Part.restr (cellUnit S).ι (((bundlePole S).comap (coreIncl S)).comap (cellToCore S)))
    (cellUnit S).ι (((bundlePole S).comap (coreIncl S)).comap (cellToCore S)).ι where
  w := rfl
  inj_i := Part.ι_injective _
  inj_j := Part.ι_injective _
  pull V b c h := ⟨⟨b, by
    change (((bundlePole S).comap (coreIncl S)).comap (cellToCore S)).mem V ((cellUnit S).ι.app V b)
    rw [h]
    exact c.2⟩, rfl⟩
  cover V y := by
    obtain ⟨T, hT, k⟩ := cover_isUnit V (cellPt y.1).1.a12
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    have e : (cellPt (y.1.map (pull g))).1.a12 = pull g (cellPt y.1).1.a12 :=
      (congrArg (fun t ↦ t.1.a12) (map_cellPt (pull g) y.1)).symm
    rcases k g hg with k | k
    · refine .inr ⟨⟨(cellP S).map g.op y, ?_⟩, rfl⟩
      change IsUnit (cellPt (y.1.map (pull g))).1.a12
      rwa [e]
    · refine .inl ⟨⟨(cellP S).map g.op y, bundlePole_mem_of_isUnit _ ?_⟩, rfl⟩
      change IsUnit (1 - (cellPt (y.1.map (pull g))).1.a12)
      rwa [e]
  glue V b b' h := by
    have e : b = b' := (cellUnit S).ι_injective _ h
    exact ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [e])⟩

theorem locSquare_cellToCore : LocSquare
    (((bundlePole S).comap (coreIncl S)).comap ((cellUnit S).ι ≫ cellToCore S)).ι
    (Part.restr ((cellUnit S).ι ≫ cellToCore S) ((bundlePole S).comap (coreIncl S)))
    ((cellUnit S).ι ≫ cellToCore S) ((bundlePole S).comap (coreIncl S)).ι where
  w := rfl
  inj_i := Part.ι_injective _
  inj_j := Part.ι_injective _
  pull V b c h := ⟨⟨b, by
    change ((bundlePole S).comap (coreIncl S)).mem V (((cellUnit S).ι ≫ cellToCore S).app V b)
    rw [h]
    exact c.2⟩, rfl⟩
  cover V y := by
    obtain ⟨T, hT, k⟩ := cover_isUnit V y.1.1.a12
    refine ⟨T, hT, fun W g hg ↦ (k g hg).symm.imp (fun k ↦ ?_) fun k ↦ ?_⟩
    · exact ⟨⟨(coreP S).map g.op y, bundlePole_mem_of_isUnit _ k⟩, rfl⟩
    · let z := (coreP S).map g.op y
      have hz : IsUnit z.1.1.a12 := k
      have e := cellPt_cellInv z.2 (Ring.inverse_mul_cancel _ hz)
      refine ⟨⟨⟨cellInv (Ring.inverse z.1.1.a12) z.1, cellInv_isCell _ _⟩, ?_⟩, Subtype.ext e⟩
      change IsUnit (cellPt (cellInv _ z.1)).1.a12
      rwa [e]
  glue V b b' h := by
    have e : cellPt b.1.1 = cellPt b'.1.1 := congrArg (fun t ↦ t.1) h
    have k := cellInv_cellPt b.1.2 (Ring.inverse_mul_cancel _ b.2)
    have k' := cellInv_cellPt b'.1.2 (Ring.inverse_mul_cancel _ b'.2)
    have t : b = b' := Subtype.ext (Subtype.ext (by rw [← k, ← k', e]))
    exact ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [t])⟩

theorem hoCart_cellToCore (H : NisnevichLocal S) :
    HoCart (cellToCore S) ((bundlePole S).comap (coreIncl S)) :=
  (hoCart_comp_iff (.of_locSquare H locSquare_cellUnit)).1 (.of_locSquare H locSquare_cellToCore)

lemma cellPole_mem_iff {V} (y : (cellP S).obj V) :
    (((bundlePole S).comap (coreIncl S)).comap (cellToCore S)).mem V y ↔
      ∀ x : V.unop.scheme, ¬(y.1.2.1.map (valAt x) = Vec.zero ∧
        y.1.2.2.map (valAt x) = Vec.zero) := by
  refine (bundlePole_mem_iff _).trans (forall_congr' fun x ↦ not_congr ?_)
  change (cellPt y.1).2.1.map (valAt x) = _ ∧ (off (cellPt y.1).1).map (valAt x) = _ ↔ _
  have e := map_cellPt (valAt x) y.1
  have e₁ : (cellPt y.1).2.1.map (valAt x) = (cellPt (y.1.map (valAt x))).2.1 :=
    congrArg (fun t ↦ t.2.1) e
  have e₂ : (cellPt y.1).1.map (valAt x) = (cellPt (y.1.map (valAt x))).1 := congrArg Prod.fst e
  rw [map_off, e₁, e₂]
  exact cellPt_pole_iff (y.2.map (valAt x))

theorem hoCart_sliceIncl :
    HoCart (sliceIncl S) (((bundlePole S).comap (coreIncl S)).comap (cellToCore S)) := by
  have fix {R : Type u} [CommRing R] {y : Tri R} (h : y.1 = Biv.zero) : scaleG y 0 = y :=
    Prod.ext ((scaleG_zero y).trans h.symm) rfl
  refine .of_equiv ?_ ?_
  · exact isA1Equiv_triIncl_of_scale _ scaleG scaleG_map (fun V y t l ↦ scaleG_isCell l t)
      scaleG_one (fun V y l ↦ ⟨scaleG_isCell l 0, scaleG_zero y⟩) fun V y l ↦ fix l.2
  · exact isA1Equiv_restr_triIncl _ _ scaleG scaleG_map
      (fun V y t l r ↦ ⟨scaleG_isCell l t, (cellPole_mem_iff _).2
        ((cellPole_mem_iff (⟨y, l⟩ : (cellP S).obj (op V))).1 r)⟩)
      scaleG_one (fun V y l ↦ ⟨scaleG_isCell l 0, scaleG_zero y⟩) fun V y l ↦ fix l.2

/-- *The top cell.* The split octonionic plane is the homotopy pushout of the affine space
`sliceP S` of dimension eight and of the complement of the pole, along the preimage of that
complement in `sliceP S`. -/
theorem hoCart_topCell (H : NisnevichLocal S) : HoCart (topCell S) (polePart S) :=
  hoCart_comp₄ (hoCart_bundleToPlane H) hoCart_coreIncl (hoCart_cellToCore H) hoCart_sliceIncl

/-- The preimage of the complement of the pole in the cell is the complement of the origin. -/
lemma topCell_mem_iff {V} (y : (sliceP S).obj V) :
    ((polePart S).comap (topCell S)).mem V y ↔
      ∀ x : V.unop.scheme, ¬(y.1.2.1.map (valAt x) = Vec.zero ∧
        y.1.2.2.map (valAt x) = Vec.zero) := cellPole_mem_iff ((sliceIncl S).app V y)

end AtlasOfSpheres.OP2.Symplectic

end
