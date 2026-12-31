import AtlasOfSpheres.Theory.Motivic.SuspensionCover
import AtlasOfSpheres.Theory.Motivic.OctonionicLine

/-!
# The split quadric `Q₂ₙ` is the motivic sphere `S^{2n,n}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Main result: `ptA1Iso_quadric`. Over every scheme `S` and for `n ≥ 1`, the quadric
`Q₂ₙ = {∑ xᵢ yᵢ = z (1 + z)}` (`OP2.quadricSpace`), pointed at `(0, 0, -1)`, is joined to
`S^{2n,n} = S^n ∧ 𝔾ₘ^{∧n}` by a zigzag of pointed A¹-equivalences. The statement is
Theorem 2.2.5 of A. Asok, B. Doran and J. Fasel (arXiv:1408.0413); the proof here was written
without theirs.

The quadric is covered by the parts `(x, z) ≠ 0` and `(x, 1 + z) ≠ 0`, which are exchanged by
`z ↦ -1 - z`. They meet in the part `x ≠ 0`, a bundle of affine spaces over `𝔸ⁿ ∖ 0`. Each part is
contractible: `(x, 1 + z) ≠ 0` is glued from `x ≠ 0` and from `1 + z` invertible, where
`y = (1 + z) y'` gives the coordinates `(x, y')` with `1 + x · y'` invertible; the space `𝔸ⁿ × 𝔸ⁿ`
of all `(x, y')` is glued in the same way. So the quadric is the suspension of `𝔸ⁿ ∖ 0`
(`SuspensionCover.lean`).
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti
open AlgebraicGeometry SSet

noncomputable section

namespace AtlasOfSpheres

open SPsh MotSpaceFtOn Join JoinCover Steinberg OP2 Punctured
open OP2.Symplectic (mem_basicOpen_iff_valAt)

namespace QuadricSphere

variable {S : Scheme.{u}} {n : ℕ}

/-! ## The points -/

section Algebra

variable {R T : Type*} [CommRing R] [CommRing T] {m : ℕ}

/-- The contraction of the fibre over `x` to `y = 0`, `z = 0`, where `q` is the inverse of `x i`. -/
def contrY (i : Fin m) (q t z : R) (y : Fin m → R) : Fin m → R :=
  t • y + (Pi.single i (-(t * (1 - t) * z ^ 2 * q)) : Fin m → R)

lemma map_contrY (f : R →+* T) (i : Fin m) (q t z : R) (y : Fin m → R) :
    (fun j ↦ f (contrY i q t z y j)) = contrY i (f q) (f t) (f z) fun j ↦ f (y j) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [contrY]
  · simp [contrY, h]

lemma dot_contrY {i : Fin m} {q z : R} {x y : Fin m → R} (hq : q * x i = 1)
    (h : x ⬝ᵥ y = z * (1 + z)) (t : R) : (x ⬝ᵥ contrY i q t z y : R) = t * z * (1 + t * z) := by
  rw [contrY, dotProduct_add, dotProduct_smul, dotProduct_single, h, smul_eq_mul]
  linear_combination -(t * (1 - t) * z ^ 2) * hq

lemma contrY_one (i : Fin m) (q z : R) (y : Fin m → R) : contrY i q 1 z y = y := by
  funext j
  simp [contrY]

lemma contrY_zero (i : Fin m) (q z : R) (y : Fin m → R) : contrY i q 0 z y = 0 := by
  funext j
  simp [contrY]

end Algebra

variable (S n) in
/-- The points of the quadric. -/
abbrev Qp : Pts S := quadricPre S (n + 1) ⋙ CategoryTheory.forget Pointed.{u}

/-- The coordinates `x`. -/
abbrev qx {V : (SmFtSite S)ᵒᵖ} (p : (Qp S n).obj V) : Fin (n + 1) → Fun V.unop := p.1.1

/-- The coordinates `y`. -/
abbrev qy {V : (SmFtSite S)ᵒᵖ} (p : (Qp S n).obj V) : Fin (n + 1) → Fun V.unop := p.1.2.1

/-- The coordinate `z`. -/
abbrev qz {V : (SmFtSite S)ᵒᵖ} (p : (Qp S n).obj V) : Fun V.unop := p.1.2.2

/-- A point with given coordinates. -/
abbrev mkQ {V : (SmFtSite S)ᵒᵖ} (x y : Fin (n + 1) → Fun V.unop) (z : Fun V.unop)
    (h : x ⬝ᵥ y = z * (1 + z)) : (Qp S n).obj V := ⟨(x, y, z), h⟩

lemma q_ext {V : (SmFtSite S)ᵒᵖ} {p q : (Qp S n).obj V} (hx : qx p = qx q) (hy : qy p = qy q)
    (hz : qz p = qz q) : p = q := Subtype.ext (Prod.ext hx (Prod.ext hy hz))

variable (S n)

/-- The part `x ≠ 0`. -/
def partX : Part (Qp S n) := ⟨fun _ p ↦ Nz (qx p), fun g _ h ↦ nz_map g.unop h⟩

/-- The part `(x, z) ≠ 0`. -/
def partZ : Part (Qp S n) := ⟨fun _ p ↦ Nz (sn (qx p) (qz p)), fun g _ h ↦ by
  have k := nz_map g.unop h
  rwa [pull_sn] at k⟩

/-- The part `(x, 1 + z) ≠ 0`. -/
def partZ' : Part (Qp S n) := ⟨fun _ p ↦ Nz (sn (qx p) (1 + qz p)), fun g p h ↦ by
  have k := nz_map g.unop h
  rwa [pull_sn, map_add, map_one] at k⟩

variable {S n}

/-- The two parts meet in the part `x ≠ 0`. -/
lemma partX_iff {V : (SmFtSite S)ᵒᵖ} (p : (Qp S n).obj V) :
    (partX S n).mem V p ↔ ((partZ S n).inter (partZ' S n)).mem V p := by
  refine ⟨fun h ↦ ⟨nz_sn h _, nz_sn h _⟩, fun ⟨h, h'⟩ ↦ nz_iff.2 fun a ↦ ?_⟩
  by_contra hx
  push Not at hx
  have hx' (i) : valAt a (qx p i) = 0 := by
    by_contra k
    exact hx i ((mem_basicOpen_iff_valAt _ _).2 k)
  have hz : valAt a (qz p) * (1 + valAt a (qz p)) = 0 := by
    have e := congrArg (valAt a) p.2
    rw [map_mul, map_add, map_one] at e
    rw [← e]
    refine (map_sum (valAt a) _ _).trans (Finset.sum_eq_zero fun i _ ↦ ?_)
    rw [map_mul, hx' i, zero_mul]
  have key {t : Fun V.unop} (h : Nz (sn (qx p) t)) : valAt a t ≠ 0 := by
    obtain ⟨i, hi⟩ := nz_iff.1 h a
    revert hi
    refine Fin.lastCases (fun hi ↦ ?_) (fun i hi ↦ ?_) i
    · rw [sn_last] at hi
      exact (mem_basicOpen_iff_valAt _ _).1 hi
    · rw [sn, Fin.snoc_castSucc] at hi
      exact (hx i hi).elim
  have k' := key h'
  rw [map_add, map_one] at k'
  exact mul_ne_zero (key h) k' hz

/-- The two parts cover the quadric. -/
lemma cover_quadric (V : SmFtSite S) (p : (Qp S n).obj (op V)) :
    ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V), T g →
      (partZ S n).mem _ ((Qp S n).map g.op p) ∨ (partZ' S n).mem _ ((Qp S n).map g.op p) := by
  let T : Sieve V :=
    { arrows := fun W g ↦ IsUnit (pull g (qz p)) ∨ IsUnit (pull g (1 + qz p))
      downward_closed := fun h g ↦ by
        rw [pull_comp, pull_comp]
        exact h.imp (·.map _) (·.map _) }
  refine ⟨T, nisCover_of_isUnit (fun b : Bool ↦ if b then qz p else 1 + qz p) (fun a ↦ ?_) T
    fun W g b hb ↦ ?_, fun W g hg ↦ hg.imp (fun h ↦ ?_) fun h ↦ ?_⟩
  · by_cases h : valAt a (qz p) = 0
    · refine ⟨false, (mem_basicOpen_iff_valAt _ _).2 ?_⟩
      change valAt a (1 + qz p) ≠ 0
      rw [map_add, map_one, h, add_zero]
      exact one_ne_zero
    · exact ⟨true, (mem_basicOpen_iff_valAt _ _).2 h⟩
  · rcases b with _ | _
    · exact .inr hb
    · exact .inl hb
  · refine nz_of_isUnit (Fin.last _) ?_
    rw [sn_last]
    exact h
  · refine nz_of_isUnit (Fin.last _) ?_
    rw [sn_last]
    rwa [map_add, map_one] at h

/-! ## The part `x ≠ 0` -/

variable (S n) in
/-- The projection of the part `x ≠ 0` to `𝔸ⁿ ∖ 0`. -/
def xMap : (partX S n).pts ⟶ nz S n ⋙ CategoryTheory.forget Pointed.{u} where
  app _ := TypeCat.ofHom fun p ↦ ⟨qx p.1, p.2⟩
  naturality _ _ _ := rfl

variable (S n) in
/-- A coordinate, as a function on `𝔸ⁿ ∖ 0`. -/
def crdFun (i : Fin (n + 1)) : PtsFun (nz S n ⋙ CategoryTheory.forget Pointed.{u}) :=
  ⟨fun V x ↦ crd (V := op V) x i, fun _ _ ↦ rfl⟩

theorem isA1Equiv_xMap : IsA1Equiv (dis.map (xMap S n)) := by
  refine isA1Equiv_of_local (nisnevichLocal S) (xMap S n) ((List.finRange (n + 1)).map (crdFun S n))
    (fun V x a ↦ ?_) fun a ha P hP ↦ ?_
  · obtain ⟨i, hi⟩ := nz_iff.1 x.2 a
    exact ⟨_, List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, hi⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    have h0 {V : (SmFtSite S)ᵒᵖ} (x : Fin (n + 1) → Fun V.unop) :
        x ⬝ᵥ 0 = (0 : Fun V.unop) * (1 + 0) := by simp
    let s : P.pts ⟶ (P.comap (xMap S n)).pts :=
      { app := fun V ↦ TypeCat.ofHom fun x ↦ ⟨⟨mkQ (crd x.1) 0 0 (h0 _), x.1.2⟩, x.2⟩
        naturality := fun V W g ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext (q_ext rfl
          (funext fun _ ↦ (map_zero (pull g.unop)).symm) (map_zero (pull g.unop)).symm)) }
    have hu {V : (SmFtSite S)ᵒᵖ} (p : (P.comap (xMap S n)).pts.obj V) : IsUnit (qx p.1.1 i) :=
      hP V _ p.2
    let K : timesLine (P.comap (xMap S n)).pts ⟶ (P.comap (xMap S n)).pts :=
      { app := fun V ↦ TypeCat.ofHom fun a ↦
          ⟨⟨mkQ (qx a.1.1.1) (contrY i (Ring.inverse (qx a.1.1.1 i)) a.2 (qz a.1.1.1) (qy a.1.1.1))
            (a.2 * qz a.1.1.1) (dot_contrY (Ring.inverse_mul_cancel _ (hu a.1)) a.1.1.1.2 a.2),
            a.1.1.2⟩, a.1.2⟩
        naturality := fun V W g ↦ typ_ext fun a ↦ Subtype.ext (Subtype.ext (q_ext rfl (by
          refine Eq.symm ((map_contrY (pull g.unop) i _ a.2 _ _).trans ?_)
          exact congrArg (fun q ↦ contrY i q _ _ _)
            (OP2.Symplectic.map_ringInverse (pull g.unop) (hu a.1)))
          (map_mul (pull g.unop) _ _).symm)) }
    refine (isA1Equiv_of_lineRetract s (Part.restr (xMap S n) P) rfl K ?_ ?_).2
    · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ Subtype.ext (Subtype.ext
        (q_ext rfl ?_ ?_)))
      · change contrY i _ ((0 : ℤ) : Fun V.unop) _ _ = 0
        rw [Int.cast_zero, contrY_zero]
      · change ((0 : ℤ) : Fun V.unop) * _ = 0
        rw [Int.cast_zero, zero_mul]
    · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ Subtype.ext (Subtype.ext
        (q_ext rfl ?_ ?_)))
      · change contrY i _ ((1 : ℤ) : Fun V.unop) _ _ = _
        rw [Int.cast_one, contrY_one]
        rfl
      · change ((1 : ℤ) : Fun V.unop) * _ = _
        rw [Int.cast_one, one_mul]
        rfl

/-! ## The other part is contractible -/

variable (S n) in
/-- The space `𝔸ⁿ × 𝔸ⁿ` of the pairs `(x, y')`. -/
def pairP : Pts S where
  obj V := (Fin (n + 1) → Fun V.unop) × (Fin (n + 1) → Fun V.unop)
  map g := TypeCat.ofHom fun a ↦ (fun i ↦ pull g.unop (a.1 i), fun i ↦ pull g.unop (a.2 i))
  map_id V := typ_ext fun _ : (Fin (n + 1) → Fun V.unop) × (Fin (n + 1) → Fun V.unop) ↦
    Prod.ext (funext fun _ ↦ pull_id (U := V.unop) _) (funext fun _ ↦ pull_id (U := V.unop) _)
  map_comp {U _ _} g h :=
    typ_ext fun _ : (Fin (n + 1) → Fun U.unop) × (Fin (n + 1) → Fun U.unop) ↦
      Prod.ext (funext fun _ ↦ pull_comp h.unop g.unop _) (funext fun _ ↦ pull_comp h.unop g.unop _)

/-- The first vector of a pair. -/
abbrev px {V : (SmFtSite S)ᵒᵖ} (a : (pairP S n).obj V) : Fin (n + 1) → Fun V.unop := a.1

/-- The second vector of a pair. -/
abbrev py {V : (SmFtSite S)ᵒᵖ} (a : (pairP S n).obj V) : Fin (n + 1) → Fun V.unop := a.2

lemma pull_dot {V W : SmFtSite S} (g : W ⟶ V) (x y : Fin (n + 1) → Fun V) :
    pull g (x ⬝ᵥ y) = (fun i ↦ pull g (x i)) ⬝ᵥ fun i ↦ pull g (y i) :=
  RingHom.map_dotProduct (pull g) x y

variable (S n) in
/-- The part `x ≠ 0` of `𝔸ⁿ × 𝔸ⁿ`. -/
def pairX : Part (pairP S n) := ⟨fun _ a ↦ Nz (px a), fun g _ h ↦ nz_map g.unop h⟩

variable (S n) in
/-- The part of `𝔸ⁿ × 𝔸ⁿ` where `1 + x · y'` is invertible. -/
def pairU : Part (pairP S n) := ⟨fun _ a ↦ IsUnit (1 + px a ⬝ᵥ py a), fun g _ h ↦ by
  have k := h.map (pull g.unop)
  rwa [map_add, map_one, pull_dot] at k⟩

/-- `𝔸ⁿ × 𝔸ⁿ` is contractible. -/
theorem a1Contr_pairP : A1Contr (pairP S n) := by
  let s : ptP S ⟶ pairP S n :=
    { app := fun V ↦ TypeCat.ofHom fun _ ↦ ((0 : Fin (n + 1) → Fun V.unop),
        (0 : Fin (n + 1) → Fun V.unop))
      naturality := fun V W g ↦ typ_ext fun _ ↦
        Prod.ext (funext fun _ ↦ (map_zero (pull g.unop)).symm)
          (funext fun _ ↦ (map_zero (pull g.unop)).symm) }
  let K : timesLine (pairP S n) ⟶ pairP S n :=
    { app := fun V ↦ TypeCat.ofHom fun a ↦ (fun i ↦ a.2 * px a.1 i, fun i ↦ a.2 * py a.1 i)
      naturality := fun V W g ↦ typ_ext fun a ↦
        Prod.ext (funext fun _ ↦ (map_mul (pull g.unop) _ _).symm)
          (funext fun _ ↦ (map_mul (pull g.unop) _ _).symm) }
  refine (isA1Equiv_of_lineRetract s (toPtP (pairP S n)) rfl K ?_ ?_).2
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ Prod.ext (funext fun i ↦ ?_)
      (funext fun i ↦ ?_))
    · change ((0 : ℤ) : Fun V.unop) * _ = 0
      rw [Int.cast_zero, zero_mul]
    · change ((0 : ℤ) : Fun V.unop) * _ = 0
      rw [Int.cast_zero, zero_mul]
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ Prod.ext (funext fun i ↦ ?_)
      (funext fun i ↦ ?_))
    · change ((1 : ℤ) : Fun V.unop) * _ = _
      rw [Int.cast_one, one_mul]
      rfl
    · change ((1 : ℤ) : Fun V.unop) * _ = _
      rw [Int.cast_one, one_mul]
      rfl

variable (S n) in
/-- The projection of the pairs with `x ≠ 0` to `𝔸ⁿ ∖ 0`. -/
def pairMap : (pairX S n).pts ⟶ nz S n ⋙ CategoryTheory.forget Pointed.{u} where
  app _ := TypeCat.ofHom fun a ↦ ⟨px a.1, a.2⟩
  naturality _ _ _ := rfl

theorem isA1Equiv_pairMap : IsA1Equiv (dis.map (pairMap S n)) := by
  let s : nz S n ⋙ CategoryTheory.forget Pointed.{u} ⟶ (pairX S n).pts :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦ ⟨(crd x, (0 : Fin (n + 1) → Fun V.unop)), x.2⟩
      naturality := fun V W g ↦ typ_ext fun _ ↦ Subtype.ext
        (Prod.ext rfl (funext fun _ ↦ (map_zero (pull g.unop)).symm)) }
  let K : timesLine (pairX S n).pts ⟶ (pairX S n).pts :=
    { app := fun V ↦ TypeCat.ofHom fun a ↦ ⟨(px a.1.1, fun i ↦ a.2 * py a.1.1 i), a.1.2⟩
      naturality := fun V W g ↦ typ_ext fun a ↦ Subtype.ext
        (Prod.ext rfl (funext fun _ ↦ (map_mul (pull g.unop) _ _).symm)) }
  refine (isA1Equiv_of_lineRetract s (pairMap S n) rfl K ?_ ?_).2
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ Subtype.ext (Prod.ext rfl
      (funext fun i ↦ ?_)))
    change ((0 : ℤ) : Fun V.unop) * _ = 0
    rw [Int.cast_zero, zero_mul]
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun a ↦ Subtype.ext (Prod.ext rfl
      (funext fun i ↦ ?_)))
    change ((1 : ℤ) : Fun V.unop) * _ = _
    rw [Int.cast_one, one_mul]
    rfl

/-- The two parts cover `𝔸ⁿ × 𝔸ⁿ`. -/
lemma cover_pairP (V : SmFtSite S) (a : (pairP S n).obj (op V)) :
    ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V), T g →
      (pairU S n).mem _ ((pairP S n).map g.op a) ∨ (pairX S n).mem _ ((pairP S n).map g.op a) := by
  let f : Fin (n + 2) → Fun V := sn (px a) (1 + px a ⬝ᵥ py a)
  let T : Sieve V :=
    { arrows := fun W g ↦ ∃ i, IsUnit (pull g (f i))
      downward_closed := fun ⟨i, hi⟩ g ↦ ⟨i, by rw [pull_comp]; exact hi.map _⟩ }
  refine ⟨T, nisCover_of_isUnit f (fun b ↦ ?_) T fun W g i h ↦ ⟨i, h⟩, fun W g ⟨i, hi⟩ ↦ ?_⟩
  · by_contra hx
    push Not at hx
    have hx' (i) : valAt b (f i) = 0 := by
      by_contra k
      exact hx i ((mem_basicOpen_iff_valAt _ _).2 k)
    have h₁ := hx' (Fin.last _)
    have h₂ (i : Fin (n + 1)) : valAt b (px a i) = 0 := by
      have k := hx' i.castSucc
      rwa [show f i.castSucc = px a i from Fin.snoc_castSucc (α := fun _ ↦ Fun V) _ _ _] at k
    rw [show f (Fin.last _) = 1 + px a ⬝ᵥ py a from sn_last _ _, map_add, map_one,
      RingHom.map_dotProduct] at h₁
    have h₃ : (valAt b ∘ px a) ⬝ᵥ (valAt b ∘ py a) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [Function.comp_apply, h₂ i, zero_mul]
    rw [h₃, add_zero] at h₁
    exact one_ne_zero h₁
  · revert hi
    refine Fin.lastCases (fun h ↦ .inl ?_) (fun i h ↦ .inr ?_) i
    · rw [show f (Fin.last _) = 1 + px a ⬝ᵥ py a from sn_last _ _, map_add, map_one,
        pull_dot] at h
      exact h
    · rw [show f i.castSucc = px a i from Fin.snoc_castSucc (α := fun _ ↦ Fun V) _ _ _] at h
      exact nz_of_isUnit i h

variable (S n) in
/-- The chart `(x, y') ↦ (x, (1 + x · y') y', x · y')` of the quadric. -/
def chart : (pairU S n).pts ⟶ (partZ' S n).pts where
  app V := TypeCat.ofHom fun a ↦ ⟨mkQ (px a.1) ((1 + px a.1 ⬝ᵥ py a.1) • py a.1)
    (px a.1 ⬝ᵥ py a.1) (by rw [dotProduct_smul, smul_eq_mul, mul_comm]),
      nz_of_isUnit (Fin.last _) (by rw [sn_last]; exact a.2)⟩
  naturality _ _ g := typ_ext fun a ↦ Subtype.ext (q_ext rfl (funext fun i ↦ by
    have e := pull_dot g.unop (px a.1) (py a.1)
    refine Eq.trans ?_ (map_mul (pull g.unop) _ _).symm
    refine congrArg (· * pull g.unop (py a.1 i)) ?_
    rw [map_add, map_one, e]
    rfl) (pull_dot g.unop (px a.1) (py a.1)).symm)

variable (S n) in
/-- The chart on the pairs with `x ≠ 0`. -/
def chartX : ((pairU S n).inter (pairX S n)).pts ⟶ (partX S n).pts where
  app V := TypeCat.ofHom fun a ↦ ⟨((chart S n).app V ⟨a.1, a.2.1⟩).1, a.2.2⟩
  naturality _ _ g := typ_ext fun a ↦ Subtype.ext (congrArg (fun t ↦ t.1)
    (NatTrans.naturality_apply (chart S n) g ⟨a.1, a.2.1⟩))

lemma chart_injective (V) : Function.Injective ((chart S n).app V) := fun a b h ↦ by
  have hx : px a.1 = px b.1 := congrArg (fun t ↦ qx t.1) h
  have hz : px a.1 ⬝ᵥ py a.1 = px b.1 ⬝ᵥ py b.1 := congrArg (fun t ↦ qz t.1) h
  have hy : (1 + px a.1 ⬝ᵥ py a.1) • py a.1 = (1 + px b.1 ⬝ᵥ py b.1) • py b.1 :=
    congrArg (fun t ↦ qy t.1) h
  rw [← hz] at hy
  exact Subtype.ext (Prod.ext hx (funext fun i ↦ a.2.mul_left_cancel (congrFun hy i)))

/-- The part `(x, 1 + z) ≠ 0` is glued from the chart and the part `x ≠ 0`. -/
theorem locSquare_chart : LocSquare
    (Part.incl fun _ _ h ↦ h.1 : ((pairU S n).inter (pairX S n)).pts ⟶ (pairU S n).pts)
    (chartX S n) (chart S n)
    (Part.incl fun _ _ h ↦ nz_sn h _ : (partX S n).pts ⟶ (partZ' S n).pts) where
  w := rfl
  inj_i _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  inj_j _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  pull V b c h := by
    have hx : px b.1 = qx c.1 := congrArg (fun t ↦ qx t.1) h
    exact ⟨⟨b.1, b.2, by change Nz (px b.1); rw [hx]; exact c.2⟩, rfl⟩
  cover V p := by
    let f : Fin (n + 2) → Fun V := sn (qx p.1) (1 + qz p.1)
    let T : Sieve V :=
      { arrows := fun W g ↦ ∃ i, IsUnit (pull g (f i))
        downward_closed := fun ⟨i, hi⟩ g ↦ ⟨i, by rw [pull_comp]; exact hi.map _⟩ }
    refine ⟨T, nisCover_of_isUnit f (nz_iff.1 p.2) T fun W g i h ↦ ⟨i, h⟩, fun W g ⟨i, hi⟩ ↦ ?_⟩
    revert hi
    refine Fin.lastCases (fun h ↦ .inr ?_) (fun i h ↦ .inl ?_) i
    · let p' := (partZ' S n).pts.map g.op p
      have hu : IsUnit (1 + qz p'.1) := by
        rw [show f (Fin.last _) = 1 + qz p.1 from sn_last _ _, map_add, map_one] at h
        exact h
      let v := Ring.inverse (1 + qz p'.1)
      have hv : v * (1 + qz p'.1) = 1 := Ring.inverse_mul_cancel _ hu
      have e : qx p'.1 ⬝ᵥ (v • qy p'.1) = qz p'.1 := by
        rw [dotProduct_smul, p'.1.2, smul_eq_mul]
        linear_combination qz p'.1 * hv
      refine ⟨⟨(qx p'.1, v • qy p'.1), ?_⟩, Subtype.ext (q_ext rfl ?_ e)⟩
      · change IsUnit (1 + qx p'.1 ⬝ᵥ (v • qy p'.1))
        rwa [e]
      · change (1 + qx p'.1 ⬝ᵥ (v • qy p'.1)) • (v • qy p'.1) = qy p'.1
        rw [e, smul_smul, mul_comm, hv, one_smul]
    · rw [show f i.castSucc = qx p.1 i from Fin.snoc_castSucc (α := fun _ ↦ Fun V) _ _ _] at h
      exact ⟨⟨_, nz_of_isUnit i h⟩, rfl⟩
  glue V b b' h := ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [chart_injective _ h])⟩

/-- *The part `(x, 1 + z) ≠ 0` is contractible.* -/
theorem a1Contr_partZ' : A1Contr (partZ' S n).pts := by
  let H := nisnevichLocal S
  have sq := locSquare_chart (S := S) (n := n)
  have sq' := Part.locSquare_ι (cover_pairP (S := S) (n := n))
  have r := isA1Equiv_row H sq sq' (n := xMap S n) (n' := pairMap S n) rfl isA1Equiv_xMap
  -- the plane is the pushout along the projection
  let j' := (pairX S n).ι
  have hj' : ∀ V, Function.Injective (j'.app V) := (pairX S n).ι_injective
  have m := isA1Equiv_pushoutMap (i := j') (q := 𝟙 _) (i' := j') (q' := pairMap S n) hj' hj'
    (a := 𝟙 _) (b := 𝟙 _) (c := pairMap S n) (isA1Equiv_of_isIso (dis.map (𝟙 _)))
    (isA1Equiv_of_isIso (dis.map (𝟙 _))) isA1Equiv_pairMap
    ((Category.comp_id _).trans (Category.id_comp _).symm) rfl
  have c₁ : A1Contr (pushout j' (𝟙 _)) :=
    .of_source (pushout.inl j' (𝟙 _)) (isA1Equiv_of_isIso _) a1Contr_pairP
  exact .of_source _ (H _ sq.isLocBij) (.of_target _ r (.of_source _ m c₁))

lemma nz_sn_neg {V : SmFtSite S} {x : Fin (n + 1) → Fun V} {t : Fun V} (h : Nz (sn x t)) :
    Nz (sn x (-t)) := nz_iff.2 fun a ↦ by
  obtain ⟨i, hi⟩ := nz_iff.1 h a
  refine ⟨i, ?_⟩
  revert hi
  refine Fin.lastCases (fun hi ↦ ?_) (fun i hi ↦ ?_) i
  · rw [sn_last, mem_basicOpen_iff_valAt] at hi ⊢
    rwa [map_neg, neg_ne_zero]
  · rw [sn, Fin.snoc_castSucc] at hi ⊢
    exact hi

variable (S n) in
/-- The reflection `z ↦ -1 - z`. -/
def reflect : (partZ S n).pts ⟶ (partZ' S n).pts where
  app V := TypeCat.ofHom fun p ↦ ⟨mkQ (qx p.1) (qy p.1) (-1 - qz p.1) (by
    rw [p.1.2]
    ring), by
    change Nz (sn (qx p.1) (1 + (-1 - qz p.1)))
    rw [show 1 + (-1 - qz p.1) = -qz p.1 by ring]
    exact nz_sn_neg p.2⟩
  naturality _ _ g := typ_ext fun p ↦ Subtype.ext (q_ext rfl rfl (by
    change -1 - pull g.unop _ = pull g.unop (-1 - _)
    rw [map_sub, map_neg, map_one]))

/-- *The part `(x, z) ≠ 0` is contractible.* -/
theorem a1Contr_partZ : A1Contr (partZ S n).pts := by
  let r : (partZ' S n).pts ⟶ (partZ S n).pts :=
    { app := fun V ↦ TypeCat.ofHom fun p ↦ ⟨mkQ (qx p.1) (qy p.1) (-1 - qz p.1) (by
        rw [p.1.2]
        ring), by
        change Nz (sn (qx p.1) (-1 - qz p.1))
        rw [show -1 - qz p.1 = -(1 + qz p.1) by ring]
        exact nz_sn_neg p.2⟩
      naturality := fun V W g ↦ typ_ext fun p ↦ Subtype.ext (q_ext rfl rfl (by
        change -1 - pull g.unop _ = pull g.unop (-1 - _)
        rw [map_sub, map_neg, map_one])) }
  have : IsIso (reflect S n) := ⟨r,
    NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext (q_ext rfl rfl
      (sub_sub_cancel (-1) (qz p.1)))),
    NatTrans.ext (funext fun V ↦ typ_ext fun p ↦ Subtype.ext (q_ext rfl rfl
      (sub_sub_cancel (-1) (qz p.1))))⟩
  exact .of_target (reflect S n) (isA1Equiv_of_isIso _) a1Contr_partZ'

/-! ## The theorem -/

variable (S n)

/-- The point `(e₀, 0, 0)` of the part `x ≠ 0`. -/
def basePt (V : (SmFtSite S)ᵒᵖ) : ((partZ S n).inter (partZ' S n)).pts.obj V :=
  ⟨mkQ (Pi.single 0 1) 0 0 (by simp), (partX_iff _).1 (((nz S n).obj V).point).2⟩

/-- The map of the intersection to `𝔸ⁿ ∖ 0`. -/
def interMap : ((partZ S n).inter (partZ' S n)).pts ⟶ nz S n ⋙ CategoryTheory.forget Pointed.{u}
    where
  app _ := TypeCat.ofHom fun p ↦ ⟨qx p.1, (partX_iff _).2 p.2⟩
  naturality _ _ _ := rfl

lemma isA1Equiv_interMap : IsA1Equiv (dis.map (interMap S n)) := by
  let e : ((partZ S n).inter (partZ' S n)).pts ⟶ (partX S n).pts :=
    Part.incl fun _ p h ↦ (partX_iff p).2 h
  have : IsIso e := ⟨Part.incl fun _ p h ↦ (partX_iff p).1 h, rfl, rfl⟩
  have h := (isA1Equiv_of_isIso (dis.map e)).comp (isA1Equiv_xMap (S := S) (n := n))
  rw [← Functor.map_comp] at h
  exact h

/-- *The quadric `Q₂ₙ` is the motivic sphere `S^{2n,n}`*, for `n ≥ 1` and over every base
scheme. -/
theorem ptA1Iso_quadric : PtA1Iso (OP2.quadricSpace S (n + 1)) (motSphereFt S (n + 1) (n + 1)) := by
  have hw {V W : (SmFtSite S)ᵒᵖ} (g : V ⟶ W) :
      ((partZ S n).inter (partZ' S n)).pts.map g (basePt S n V) = basePt S n W :=
    Subtype.ext (q_ext (congrArg (fun t ↦ t.1) ((nz S n).map g).map_point)
      (funext fun _ ↦ map_zero (pull g.unop)) (map_zero (pull g.unop)))
  have k := ptA1Iso_susp (nisnevichLocal S) (Y := quadricPre S (n + 1)) (P := partZ S n)
    (Q := partZ' S n) a1Contr_partZ a1Contr_partZ' cover_quadric (fun V ↦ ?_) (basePt S n) hw
  · let f : ptd _ (basePt S n) hw ⟶ nz S n :=
      { app := fun V ↦ ⟨(interMap S n).app V, rfl⟩
        naturality := fun _ _ _ ↦ rfl }
    have h : PtA1Iso (ptSpace (ptd _ (basePt S n) hw)) (ptSpace (nz S n)) :=
      .of_equiv (Functor.whiskerRight f discretePointedSSet) (isA1Equiv_interMap S n)
    have i := isIso_sphereCircleMap S n (n + 1)
    exact k.trans ((PtA1Iso.smash_const PtSSet.circle (h.trans (ptA1Iso_punctured S n))).trans
      (PtA1Iso.of_iso (@asIso _ _ _ _ (sphereCircleMap S n (n + 1)) i)))
  · refine nz_of_isUnit (Fin.last _) ?_
    rw [sn_last]
    exact isUnit_one.neg

end QuadricSphere

end AtlasOfSpheres

end
