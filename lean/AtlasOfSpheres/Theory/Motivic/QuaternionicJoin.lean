import AtlasOfSpheres.Theory.Motivic.QuaternionicLine

/-!
# Pairs over the quaternionic line, and `𝔸⁶ ∖ 0`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

We compare the pairs `(e, n)`, with the plane of `e` inside `K` and `n` orthogonal to it, with the
vectors `n`, under a condition on `n`.

Main results: `isA1Equiv_toVec`, from the hypothesis `NisnevichLocal S`: where the component of `n`
in `K` is nonzero, the pairs are equivalent to the vectors. `isA1Equiv_pairs_inH` and
`isA1Equiv_vecs_inH`: the component in `K` can be scaled to zero. `locSquare_tri` and `cover_nz`:
the nonzero vectors are covered by those with a nonzero component in `K`, respectively in `H`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

/-! ## The complementary plane in `K` -/

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

/-- The component of a vector in `K`. -/
def Vec.inK (n : Vec R) : Vec R := ⟨0, 0, n.x3, n.x4, n.x5, n.x6⟩

/-- The component of a vector in `H`. -/
def Vec.inH (n : Vec R) : Vec R := ⟨n.x1, n.x2, 0, 0, 0, 0⟩

lemma map_inK (f : R →+* T) (n : Vec R) : n.inK.map f = (n.map f).inK := by
  ext <;> simp only [Vec.inK, Vec.map, map_zero]

lemma map_inH (f : R →+* T) (n : Vec R) : n.inH.map f = (n.map f).inH := by
  ext <;> simp only [Vec.inH, Vec.map, map_zero]

/-- The projection to the complementary plane in `K`. -/
def flip (e : Biv R) : Biv R := Biv.comb 1 (Biv.ofK 1 0 0 0 0 1) (-1) e 0 e

lemma map_flip (f : R →+* T) (e : Biv R) : (flip e).map f = flip (e.map f) := by
  ext <;> simp only [flip, Biv.map, Biv.comb, Biv.ofK, map_add, map_mul, map_neg, map_one, map_zero]

lemma flip_flip (e : Biv R) : flip (flip e) = e := by
  ext <;> simp only [flip, Biv.comb, Biv.ofK] <;> ring

lemma IsLinePt.zero {e : Biv R} {g x : Vec R} (h : IsLinePt e g x) :
    IsLinePt e Vec.zero Vec.zero := by
  have k := h.smul₂ 0
  rwa [smul_zero_left, smul_zero_left] at k

lemma isLinePt_flip {e : Biv R} (h : IsLinePt e Vec.zero Vec.zero) :
    IsLinePt (flip e) Vec.zero Vec.zero := by
  have he := eq_ofK h.h₁ h.h₂
  have ht := h.proj.tr
  have hs := congrArg Biv.a12 h.proj.sharp
  simp only [Biv.tr] at ht
  simp only [Biv.sharp, Biv.zero] at hs
  have h12 : e.a12 = 0 := congrArg Biv.a12 he
  have z : (Biv.act (flip e) Vec.zero) = Vec.zero := by
    ext <;> simp only [Biv.act, Vec.zero] <;> ring
  refine ⟨⟨?_, ?_⟩, ?_, ?_, z, z⟩
  · simp only [Biv.tr, flip, Biv.comb, Biv.ofK]
    linear_combination -ht
  · rw [he]
    ext <;> simp only [Biv.sharp, flip, Biv.comb, Biv.ofK, Biv.zero]
    · linear_combination hs - ht + h12
    all_goals ring
  · rw [he]
    ext <;> simp only [Biv.act, flip, Biv.comb, Biv.ofK, e₁, Vec.zero] <;> ring
  · rw [he]
    ext <;> simp only [Biv.act, flip, Biv.comb, Biv.ofK, e₂, Vec.zero] <;> ring

/-- A vector is orthogonal to the plane of `e` if its component in `K` lies in the complement. -/
lemma act_flip {e : Biv R} (h : IsLinePt e Vec.zero Vec.zero) (n : Vec R) :
    Biv.act (flip e) n.inK = Vec.lin 1 n.inK (-1) (Biv.act e n) 0 n := by
  rw [eq_ofK h.h₁ h.h₂]
  ext <;> simp only [Biv.act, flip, Biv.comb, Biv.ofK, Vec.inK, Vec.lin] <;> ring

/-- The complementary plane contains the component of `n` in `K`. -/
lemma flip_mem {e : Biv R} (h : IsLinePt e Vec.zero Vec.zero) {n : Vec R}
    (hn : Biv.act e n = Vec.zero) : IsLinePt (flip e) n.inK Vec.zero := by
  have k := isLinePt_flip h
  refine ⟨k.proj, k.h₁, k.h₂, ?_, k.hx⟩
  rw [act_flip h, hn]
  ext <;> simp only [Vec.lin, Vec.inK, Vec.zero] <;> ring

lemma act_of_flip {e : Biv R} {n : Vec R} (h : IsLinePt e n.inK Vec.zero) :
    Biv.act (flip e) n = Vec.zero := by
  have k := act_flip (isLinePt_flip h.zero) n
  rw [flip_flip, h.hg] at k
  simp only [Vec.lin, Vec.ext_iff] at k
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := k
  exact Vec.ext (by simp only [Vec.zero]; linear_combination k1)
    (by simp only [Vec.zero]; linear_combination k2)
    (by simp only [Vec.zero]; linear_combination k3)
    (by simp only [Vec.zero]; linear_combination k4)
    (by simp only [Vec.zero]; linear_combination k5)
    (by simp only [Vec.zero]; linear_combination k6)

/-- The quadruple of a plane in `K`. -/
def flipQ (e : Biv R) (n : Vec R) : Quad R := ((flip e, n.inK, Vec.zero), Vec.zero)

/-- The contraction of the planes orthogonal to `n`. -/
def conE (L : Tvs R) (n : Vec R) (t : R) (e : Biv R) : Biv R :=
  flip (conW L n.inK t (flipQ e n)).1.1

lemma map_conE (f : R →+* T) (L : Tvs R) (n : Vec R) (t : R) (e : Biv R) :
    (conE L n t e).map f = conE (L.map f) (n.map f) (f t) (e.map f) := by
  have k := congrArg (fun q ↦ q.1.1) (map_conW f L n.inK t (flipQ e n))
  have z := map_vzero f
  have q : (flipQ e n).map f = flipQ (e.map f) (n.map f) :=
    Prod.ext (Prod.ext (map_flip f e) (Prod.ext (map_inK f n) z)) z
  rw [q, map_inK] at k
  rw [conE, map_flip]
  exact congrArg flip k

lemma conE_isLinePt {L : Tvs R} {n : Vec R} (hL : IsTau L n.inK) (t : R) (e : Biv R) :
    IsLinePt (conE L n t e) Vec.zero Vec.zero ∧ Biv.act (conE L n t e) n = Vec.zero := by
  have k := (conW_isLinePt hL t (flipQ e n)).1
  have k' : IsLinePt (conW L n.inK t (flipQ e n)).1.1 n.inK Vec.zero :=
    ⟨k.proj, k.h₁, k.h₂, k.hg, k.zero.hx⟩
  exact ⟨isLinePt_flip k.zero, act_of_flip k'⟩

lemma act_vzero (A : Biv R) : Biv.act A Vec.zero = Vec.zero := by
  ext <;> simp only [Biv.act, Vec.zero] <;> ring

lemma conE_one {L : Tvs R} {n : Vec R} (hL : IsTau L n.inK) {e : Biv R}
    (h : IsLinePt e Vec.zero Vec.zero) (hn : Biv.act e n = Vec.zero) : conE L n 1 e = e := by
  have k := conW_one (y := flipQ e n) hL (flip_mem h hn) rfl (act_vzero _)
  rw [conE, k]
  exact flip_flip e

lemma conE_zero (L : Tvs R) (n : Vec R) (e e' : Biv R) : conE L n 0 e = conE L n 0 e' := by
  rw [conE, conE, conW_zero, conW_zero]
  rfl

end Algebra

variable {S : Scheme.{u}}

/-! ## Pairs and vectors with a condition on the vector -/

variable (S) in
/-- A condition on vectors that is stable under base change. -/
structure VCond where
  /-- The condition. -/
  mem : ∀ V : SmFtSite S, Vec (Fun V) → Prop
  /-- It is stable under base change. -/
  map : ∀ {V W : SmFtSite S} (g : W ⟶ V) n, mem V n → mem W (n.map (pull g))

namespace VCond

variable (S)

/-- No condition. -/
def all : VCond S := ⟨fun _ _ ↦ True, fun _ _ _ ↦ trivial⟩

/-- The vector is nonzero at every point. -/
def nz : VCond S := ⟨fun _ n ↦ n.Nonzero, fun g _ h ↦ h.map g⟩

/-- The component in `K` is nonzero at every point. -/
def nzK : VCond S := ⟨fun _ n ↦ n.inK.Nonzero, fun g n h ↦ by
  rw [← map_inK]
  exact h.map g⟩

/-- The component in `H` is nonzero at every point. -/
def nzH : VCond S := ⟨fun _ n ↦ n.inH.Nonzero, fun g n h ↦ by
  rw [← map_inH]
  exact h.map g⟩

variable {S}

/-- Both conditions. -/
def and (E F : VCond S) : VCond S := ⟨fun V n ↦ E.mem V n ∧ F.mem V n,
  fun g _ h ↦ ⟨E.map g _ h.1, F.map g _ h.2⟩⟩

/-- The condition, and the vector lies in `H`. -/
def inH (E : VCond S) : VCond S := ⟨fun V n ↦ E.mem V n ∧ n.inK = Vec.zero,
  fun g n h ↦ ⟨E.map g _ h.1, by rw [← map_inK, h.2, map_vzero]⟩⟩

end VCond

/-- The pairs `(e, n)` with the plane of `e` inside `K`, as triples `(e, n, 0)`. -/
def pairsP (E : VCond S) : Pts S := triPts (fun V y ↦ (IsLinePt y.1 Vec.zero Vec.zero ∧
    Biv.act y.1 y.2.1 = Vec.zero ∧ E.mem V y.2.1) ∧ y.2.2 = Vec.zero) fun g y h ↦ by
  have z := map_vzero (pull g)
  have k := h.1.1.map (pull g)
  rw [z] at k
  refine ⟨⟨k, ?_, E.map g _ h.1.2.2⟩, ?_⟩
  · change Biv.act (y.1.map (pull g)) (y.2.1.map (pull g)) = _
    rw [← map_act, h.1.2.1, z]
  · change y.2.2.map (pull g) = _
    rw [h.2, z]

/-- The vectors `n`, as triples `(0, n, 0)`. -/
def vecsP (E : VCond S) : Pts S := triPts
  (fun V y ↦ E.mem V y.2.1 ∧ y.1 = Biv.zero ∧ y.2.2 = Vec.zero) fun g y h ↦ ⟨E.map g _ h.1, by
    change y.1.map (pull g) = _ ∧ y.2.2.map (pull g) = _
    rw [h.2.1, h.2.2, map_vzero, map_bzero]
    exact ⟨rfl, rfl⟩⟩

/-- The map `(e, n) ↦ n`. -/
def toVec (E : VCond S) : pairsP E ⟶ vecsP E where
  app _ := TypeCat.ofHom fun y ↦ ⟨(Biv.zero, y.1.2.1, Vec.zero), y.2.1.2.2, rfl, rfl⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext
    (Prod.ext (map_bzero (pull g.unop)).symm (Prod.ext rfl (map_vzero (pull g.unop)).symm))

/-- The inclusion of pairs with a stronger condition. -/
def pairsIncl {E F : VCond S} (h : ∀ V n, E.mem V n → F.mem V n) : pairsP E ⟶ pairsP F :=
  triIncl fun _ _ k ↦ ⟨⟨k.1.1, k.1.2.1, h _ _ k.1.2.2⟩, k.2⟩

/-- The inclusion of vectors with a stronger condition. -/
def vecsIncl {E F : VCond S} (h : ∀ V n, E.mem V n → F.mem V n) : vecsP E ⟶ vecsP F :=
  triIncl fun _ _ k ↦ ⟨h _ _ k.1, k.2⟩

/-- The coordinates in `K`, as functions on the vectors. -/
def vecCrd (E : VCond S) (i : Fin 4) : PtsFun (vecsP E) :=
  ⟨fun _ y ↦ y.1.2.1.crdK i, fun g _ ↦ crd_map (pull g) _ _⟩

lemma crdK_inK {R : Type u} [CommRing R] (n : Vec R) (i : Fin 4) : n.inK.crdK i = n.crdK i := by
  fin_cases i <;> rfl

lemma isA1Equiv_toVec_part {E : VCond S} (i : Fin 4) (P : Part (vecsP E))
    (hP : ∀ V x, P.mem V x → (vecCrd E i).unitPart.mem V x) :
    IsA1Equiv (dis.map (Part.restr (toVec E) P)) := by
  let L {V : SmFtSite S} (n : Vec (Fun V)) : Tvs (Fun V) := tauI i n.inK
  have unit {V} {x : (vecsP E).obj V} (h : P.mem V x) : IsUnit (x.1.2.1.inK.crdK i) := by
    rw [crdK_inK]
    exact hP V x h
  have tau {V} {x : (vecsP E).obj V} (h : P.mem V x) : IsTau (L x.1.2.1) x.1.2.1.inK :=
    isTau rfl rfl (unit h)
  have mapL {V W : SmFtSite S} (g : W ⟶ V) {x : (vecsP E).obj (op V)} (h : P.mem _ x) :
      (L x.1.2.1).map (pull g) = L (x.1.2.1.map (pull g)) := by
    change (tauI i _).map _ = tauI i _
    rw [map_tauI _ (unit h), map_inK]
  -- the section
  let s : P.pts ⟶ (P.comap (toVec E)).pts :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦
        have k := conE_isLinePt (tau x.2) 0 Biv.zero
        ⟨⟨(conE (L x.1.1.2.1) x.1.1.2.1 0 Biv.zero, x.1.1.2.1, Vec.zero), ⟨k.1, k.2, x.1.2.1⟩, rfl⟩,
          by
          have e : (toVec E).app V ⟨(conE (L x.1.1.2.1) x.1.1.2.1 0 Biv.zero, x.1.1.2.1, Vec.zero),
              ⟨k.1, k.2, x.1.2.1⟩, rfl⟩ = x.1 :=
            Subtype.ext (Prod.ext x.1.2.2.1.symm (Prod.ext rfl x.1.2.2.2.symm))
          change P.mem V _
          rw [e]
          exact x.2⟩
      naturality := fun V W g ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext (by
        have k := map_conE (pull g.unop) (L x.1.1.2.1) x.1.1.2.1 0 Biv.zero
        rw [map_zero, map_bzero, mapL g.unop x.2] at k
        exact Prod.ext k.symm (Prod.ext rfl (map_vzero _).symm))) }
  -- the contraction
  let H : timesLine (P.comap (toVec E)).pts ⟶ (P.comap (toVec E)).pts :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦
        have k := conE_isLinePt (tau x.1.2) x.2 x.1.1.1.1
        ⟨⟨(conE (L x.1.1.1.2.1) x.1.1.1.2.1 x.2 x.1.1.1.1, x.1.1.1.2.1, Vec.zero),
          ⟨k.1, k.2, x.1.1.2.1.2.2⟩, rfl⟩, x.1.2⟩
      naturality := fun V W g ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext (by
        have k := map_conE (pull g.unop) (L x.1.1.1.2.1) x.1.1.1.2.1 x.2 x.1.1.1.1
        have e := mapL g.unop x.1.2
        change (L x.1.1.1.2.1).map _ = _ at e
        rw [e] at k
        exact Prod.ext k.symm (Prod.ext rfl (map_vzero _).symm))) }
  refine (isA1Equiv_of_lineRetract s (Part.restr (toVec E) P) ?_ H ?_ ?_).2
  · exact NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext
      (Prod.ext x.1.2.2.1.symm (Prod.ext rfl x.1.2.2.2.symm))))
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext ?_))
    refine Prod.ext ?_ rfl
    change conE (L x.1.1.2.1) x.1.1.2.1 ((0 : ℤ) : Fun V.unop) x.1.1.1 = _
    rw [Int.cast_zero]
    exact conE_zero _ _ _ _
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext ?_))
    refine Prod.ext ?_ (Prod.ext rfl x.1.2.2.symm)
    change conE (L x.1.1.2.1) x.1.1.2.1 ((1 : ℤ) : Fun V.unop) x.1.1.1 = _
    rw [Int.cast_one]
    exact conE_one (tau x.2) x.1.2.1.1 x.1.2.1.2.1

/-- *Where `n_K ≠ 0`, the pairs `(e, n)` are equivalent to the vectors `n`.* -/
theorem isA1Equiv_toVec (H : NisnevichLocal S) {E : VCond S}
    (hE : ∀ V n, E.mem V n → n.inK.Nonzero) : IsA1Equiv (dis.map (toVec E)) := by
  refine isA1Equiv_of_local H (toVec E) (List.ofFn (vecCrd E)) (fun V x p ↦ ?_) fun a ha P hP ↦ ?_
  · obtain ⟨j, hj⟩ := hE _ _ x.2.1 p
    have no (hp : p ∈ V.unop.scheme.basicOpen (0 : Fun V.unop)) : False :=
      (mem_basicOpen_iff_valAt _ p).1 hp (map_zero _)
    have key (i : Fin 4) (hi : p ∈ V.unop.scheme.basicOpen (x.1.2.1.crdK i)) :
        ∃ a ∈ List.ofFn (vecCrd E), p ∈ V.unop.scheme.basicOpen (a.val V.unop x) :=
      ⟨vecCrd E i, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, hi⟩
    fin_cases j
    · exact (no hj).elim
    · exact (no hj).elim
    · exact key 0 hj
    · exact key 1 hj
    · exact key 2 hj
    · exact key 3 hj
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    exact isA1Equiv_toVec_part i P hP

/-! ## Scaling the component in `K` -/

/-- The vector `n_H + t n_K`. -/
def Vec.scaleK {R : Type u} [CommRing R] (n : Vec R) (t : R) : Vec R :=
  ⟨n.x1, n.x2, t * n.x3, t * n.x4, t * n.x5, t * n.x6⟩

section Scale

variable {R : Type u} [CommRing R]

lemma scaleK_one (n : Vec R) : n.scaleK 1 = n := by
  ext <;> simp only [Vec.scaleK, one_mul]

lemma scaleK_inH (n : Vec R) (t : R) : (n.scaleK t).inH = n.inH := rfl

lemma scaleK_zero (n : Vec R) : (n.scaleK 0).inK = Vec.zero := by
  ext <;> simp only [Vec.scaleK, Vec.inK, Vec.zero, zero_mul]

lemma scaleK_zero_of {n : Vec R} (h : n.inK = Vec.zero) : n.scaleK 0 = n := by
  simp only [Vec.inK, Vec.zero, Vec.ext_iff] at h
  ext <;> simp only [Vec.scaleK, zero_mul]
  · exact h.2.2.1.symm
  · exact h.2.2.2.1.symm
  · exact h.2.2.2.2.1.symm
  · exact h.2.2.2.2.2.symm

lemma act_scaleK {e : Biv R} (h : IsLinePt e Vec.zero Vec.zero) {n : Vec R}
    (hn : Biv.act e n = Vec.zero) (t : R) : Biv.act e (n.scaleK t) = Vec.zero := by
  have k : Biv.act e (n.scaleK t) = Vec.smul t (Biv.act e n) := by
    rw [eq_ofK h.h₁ h.h₂]
    ext <;> simp only [Biv.act, Biv.ofK, Vec.scaleK, Vec.smul] <;> ring
  rw [k, hn, smul_vzero]

end Scale

/-- The scaling on triples. -/
def triScale {R : Type u} [CommRing R] (y : Tri R) (t : R) : Tri R := (y.1, y.2.1.scaleK t, y.2.2)

lemma triScale_map {R T : Type u} [CommRing R] [CommRing T] (f : R →+* T) (y : Tri R) (t : R) :
    triScale (y.map f) (f t) = (triScale y t).map f := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change Vec.scaleK _ _ = Vec.map f (Vec.scaleK _ _)
  ext <;> simp only [Vec.scaleK, Vec.map, map_mul]
  all_goals rfl

/-- The pairs with `n` in `H` are equivalent to all pairs, if the condition depends on `n_H`. -/
theorem isA1Equiv_pairs_inH (E : VCond S) (hE : ∀ V n t, E.mem V n → E.mem V (n.scaleK t)) :
    IsA1Equiv (dis.map (pairsIncl (E := E.inH) (F := E) fun _ _ h ↦ h.1)) :=
  isA1Equiv_triIncl_of_scale _ triScale triScale_map
    (fun _ _ t h ↦ ⟨⟨h.1.1, act_scaleK h.1.1 h.1.2.1 t, hE _ _ t h.1.2.2⟩, h.2⟩)
    (fun _ ↦ Prod.ext rfl (Prod.ext (scaleK_one _) rfl))
    (fun _ _ h ↦ ⟨⟨h.1.1, act_scaleK h.1.1 h.1.2.1 0, hE _ _ 0 h.1.2.2, scaleK_zero _⟩, h.2⟩)
    fun _ _ h ↦ Prod.ext rfl (Prod.ext (scaleK_zero_of h.1.2.2.2) rfl)

/-- The vectors in `H` are equivalent to all vectors, if the condition depends on `n_H`. -/
theorem isA1Equiv_vecs_inH (E : VCond S) (hE : ∀ V n t, E.mem V n → E.mem V (n.scaleK t)) :
    IsA1Equiv (dis.map (vecsIncl (E := E.inH) (F := E) fun _ _ h ↦ h.1)) :=
  isA1Equiv_triIncl_of_scale _ triScale triScale_map (fun _ _ t h ↦ ⟨hE _ _ t h.1, h.2⟩)
    (fun _ ↦ Prod.ext rfl (Prod.ext (scaleK_one _) rfl))
    (fun _ _ h ↦ ⟨⟨hE _ _ 0 h.1, scaleK_zero _⟩, h.2⟩)
    fun _ _ h ↦ Prod.ext rfl (Prod.ext (scaleK_zero_of h.1.2) rfl)

/-! ## The two covers -/

/-- *Two conditions that cover a third* give a square of triples that is locally a pushout. -/
theorem locSquare_tri {a b c d : ∀ V : SmFtSite S, Tri (Fun V) → Prop} {ha hb hc hd}
    (hab : ∀ V y, a V y → b V y) (hac : ∀ V y, a V y → c V y) (hbd : ∀ V y, b V y → d V y)
    (hcd : ∀ V y, c V y → d V y) (h : ∀ V y, b V y → c V y → a V y)
    (cov : ∀ V y, d V y → ∃ T : Sieve V, NisCover T ∧ ∀ ⦃W⦄ (g : W ⟶ V), T g →
      b W (y.map (pull g)) ∨ c W (y.map (pull g))) :
    LocSquare (triIncl hab : triPts a ha ⟶ triPts b hb) (triIncl hac : _ ⟶ triPts c hc)
      (triIncl hbd : _ ⟶ triPts d hd) (triIncl hcd) where
  w := rfl
  inj_i _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  inj_j _ _ _ h := Subtype.ext (congrArg (fun t ↦ t.1) h)
  pull V x y k := by
    have e : x.1 = y.1 := congrArg (fun t ↦ t.1) k
    exact ⟨⟨x.1, h _ _ x.2 (by rw [e]; exact y.2)⟩, rfl⟩
  cover V y := by
    obtain ⟨T, hT, k⟩ := cov V y.1 y.2
    refine ⟨T, hT, fun W g hg ↦ ?_⟩
    rcases k g hg with k | k
    · exact .inr ⟨⟨_, k⟩, rfl⟩
    · exact .inl ⟨⟨_, k⟩, rfl⟩
  glue V x y k := by
    have e : x = y := Subtype.ext (congrArg (fun t ↦ t.1) k)
    exact ⟨⊤, nisCover_top V, fun W g _ ↦ .inl (by rw [e])⟩

/-- A nonzero vector has locally a nonzero component in `K` or in `H`. -/
lemma cover_nz (V : SmFtSite S) (n : Vec (Fun V)) (h : n.Nonzero) : ∃ T : Sieve V, NisCover T ∧
    ∀ ⦃W⦄ (g : W ⟶ V), T g → (n.map (pull g)).inK.Nonzero ∨ (n.map (pull g)).inH.Nonzero := by
  let T : Sieve V :=
    { arrows := fun W g ↦ (n.map (pull g)).inK.Nonzero ∨ (n.map (pull g)).inH.Nonzero
      downward_closed := by
        intro W Z g hg k
        have e : n.map (pull (k ≫ g)) = (n.map (pull g)).map (pull k) := by
          ext <;> exact pull_comp _ _ _
        rw [e]
        refine hg.imp (fun h ↦ ?_) fun h ↦ ?_
        · rw [← map_inK]
          exact h.map k
        · rw [← map_inH]
          exact h.map k }
  refine ⟨T, nisCover_of_isUnit n.crd (fun p ↦ h p) T fun W g i hi ↦ ?_, fun W g hg ↦ hg⟩
  rw [← crd_map] at hi
  fin_cases i
  · exact .inr (Vec.nonzero_of_isUnit 0 hi)
  · exact .inr (Vec.nonzero_of_isUnit 1 hi)
  · exact .inl (Vec.nonzero_of_isUnit 2 hi)
  · exact .inl (Vec.nonzero_of_isUnit 3 hi)
  · exact .inl (Vec.nonzero_of_isUnit 4 hi)
  · exact .inl (Vec.nonzero_of_isUnit 5 hi)

/-- A vector with a nonzero component is nonzero. -/
lemma nz_of_inK {V : SmFtSite S} {n : Vec (Fun V)} (h : n.inK.Nonzero) : n.Nonzero :=
  (nonzero_iff _).2 fun x k ↦ (nonzero_iff _).1 h x (by rw [map_inK, k]; rfl)

lemma nz_of_inH {V : SmFtSite S} {n : Vec (Fun V)} (h : n.inH.Nonzero) : n.Nonzero :=
  (nonzero_iff _).2 fun x k ↦ (nonzero_iff _).1 h x (by rw [map_inH, k]; rfl)

end AtlasOfSpheres.OP2.Symplectic

end
