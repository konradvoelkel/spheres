import AtlasOfSpheres.Theory.Motivic.LocalOnBase
import AtlasOfSpheres.Theory.Motivic.PlaneBundle
import AtlasOfSpheres.Theory.Motivic.SymplecticPlaneFibre

/-!
# The locus `n ≠ 0` of the plane is equivalent to `𝔸⁶ ∖ 0`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The map `(A, n, w) ↦ n` from the locus `n ≠ 0` of the plane to `𝔸⁶ ∖ 0` has affine spaces of
dimension ten as fibres. Where a coordinate of `n` is invertible, two transvections carry the fibre
over the first basis vector to the fibre over `n`, so the scaling of that fibre gives a contraction
that is natural in `n`. Main result: `isA1Equiv_nMap`, from the hypothesis `NisnevichLocal S`.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg

noncomputable section

namespace AtlasOfSpheres.OP2.Symplectic

/-! ## The contraction of a fibre -/

section Algebra

variable {R T : Type u} [CommRing R] [CommRing T]

/-- The pairs `(A, w)`. -/
abbrev Two (R : Type u) : Type u := Biv R × Vec R

/-- Base change. -/
def Two.map (f : R →+* T) (p : Two R) : Two T := (p.1.map f, p.2.map f)

/-- The transvection that carries `u` to `n`, on pairs. -/
def Two.tv (n u : Vec R) (s : R) (p : Two R) : Two R :=
  (Biv.transv (Vec.lin 1 n (-1) u 0 u) s p.1, Vec.transv (Vec.lin 1 n (-1) u 0 u) s p.2)

lemma Two.map_tv (f : R →+* T) (n u : Vec R) (s : R) (p : Two R) :
    (p.tv n u s).map f = (p.map f).tv (n.map f) (u.map f) (f s) := by
  refine Prod.ext ?_ ?_
  · ext <;> simp only [Two.map, Two.tv, Biv.map, Biv.transv, Biv.comb, Biv.wedge, Biv.act, Vec.map,
      Vec.lin, map_add, map_sub, map_mul, map_neg, map_one, map_zero]
  · ext <;> simp only [Two.map, Two.tv, Vec.transv, Vec.form, Vec.map, Vec.lin, map_add, map_sub,
      map_mul, map_neg, map_one, map_zero]

/-- The scaling of the fibre over the first basis vector. -/
def Two.scale (t : R) (p : Two R) : Two R :=
  (baseBiv (t * p.1.a13) (t * p.1.a14) (t * p.1.a15) (t * p.1.a16) (t * p.1.a34) (t * p.1.a35)
      (t * p.1.a36) (t * p.1.a45) (t * p.1.a46),
    baseVec (t * p.1.a13) (t * p.1.a14) (t * p.1.a15) (t * p.1.a16) (t * p.1.a34) (t * p.1.a35)
      (t * p.1.a36) (t * p.1.a45) (t * p.1.a46) (t * p.2.x1))

lemma Two.map_scale (f : R →+* T) (t : R) (p : Two R) :
    (p.scale t).map f = (p.map f).scale (f t) := by
  refine Prod.ext ?_ ?_
  · ext <;> simp only [Two.map, Two.scale, Biv.map, baseBiv, map_sub, map_mul, map_one, map_zero]
  · ext <;> simp only [Two.map, Two.scale, Biv.map, baseVec, Vec.map, map_add, map_sub, map_mul,
      map_neg, map_one]

lemma Two.scale_zero (p q : Two R) : p.scale 0 = q.scale 0 := by
  simp only [Two.scale, zero_mul]

lemma Two.scale_isPlane (t : R) (p : Two R) : IsPlane (p.scale t).1 (e₁ : Vec R) (p.scale t).2 :=
  (baseFibreEquiv ((t * p.1.a13, t * p.1.a14, t * p.1.a15, t * p.1.a16), t * p.1.a34,
    (t * p.1.a35, t * p.1.a36, t * p.1.a45, t * p.1.a46), t * p.2.x1)).2

lemma Two.scale_one {p : Two R} (h : IsPlane p.1 (e₁ : Vec R) p.2) : p.scale 1 = p := by
  have k := congrArg Subtype.val (baseFibreEquiv.right_inv (⟨p, h⟩ : Fibre (e₁ : Vec R)))
  refine Eq.trans ?_ k
  simp only [Two.scale, one_mul]
  rfl

lemma map_e₁ (f : R →+* T) : (e₁ : Vec R).map f = e₁ := by
  ext <;> simp only [e₁, Vec.map, map_one, map_zero]

/-- The intermediate vector, for `n` with a coordinate `i` whose inverse is `q`. -/
def mid (i : Fin 6) (n : Vec R) (q : R) : Vec R :=
  match i with
  | 0 => ⟨0, 1, 0, 0, 0, 0⟩
  | 1 => ⟨(n.x1 - 1) * q, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 1, 0, (1 - n.x1) * q, 0, 0⟩
  | 3 => ⟨0, 1, (n.x1 - 1) * q, 0, 0, 0⟩
  | 4 => ⟨0, 1, 0, 0, 0, (1 - n.x1) * q⟩
  | 5 => ⟨0, 1, 0, 0, (n.x1 - 1) * q, 0⟩

/-- The inverse of `ω(n, mid)`. -/
def midInv (i : Fin 6) (q : R) : R := if i = 0 then q else 1

lemma map_mid (f : R →+* T) (i : Fin 6) (n : Vec R) (q : R) :
    (mid i n q).map f = mid i (n.map f) (f q) := by
  fin_cases i <;> ext <;> simp only [mid, Vec.map, map_mul, map_sub, map_one, map_zero]

lemma map_midInv (f : R →+* T) (i : Fin 6) (q : R) : f (midInv i q) = midInv i (f q) := by
  unfold midInv
  split_ifs <;> simp

lemma midInv_mul {i : Fin 6} {n : Vec R} {q : R} (h : q * n.crd i = 1) :
    midInv i q * Vec.form n (mid i n q) = 1 := by
  fin_cases i
  · change q * n.x1 = 1 at h
    change q * _ = 1
    simp only [mid, Vec.form]
    linear_combination h
  · change q * n.x2 = 1 at h
    change 1 * _ = (1 : R)
    simp only [mid, Vec.form]
    linear_combination (1 - n.x1) * h
  · change q * n.x3 = 1 at h
    change 1 * _ = (1 : R)
    simp only [mid, Vec.form]
    linear_combination (1 - n.x1) * h
  · change q * n.x4 = 1 at h
    change 1 * _ = (1 : R)
    simp only [mid, Vec.form]
    linear_combination (1 - n.x1) * h
  · change q * n.x5 = 1 at h
    change 1 * _ = (1 : R)
    simp only [mid, Vec.form]
    linear_combination (1 - n.x1) * h
  · change q * n.x6 = 1 at h
    change 1 * _ = (1 : R)
    simp only [mid, Vec.form]
    linear_combination (1 - n.x1) * h

lemma mid_e₁ (i : Fin 6) (n : Vec R) (q : R) : -1 * Vec.form (mid i n q) e₁ = 1 := by
  fin_cases i <;> simp only [mid, Vec.form, e₁] <;> ring

/-- The fibre over `e₁` is the fibre over `n`. -/
def toFibre {i : Fin 6} {n : Vec R} {q : R} (h : q * n.crd i = 1) :
    Fibre (e₁ : Vec R) ≃ Fibre n := (fibreEquiv (mid_e₁ i n q)).trans (fibreEquiv (midInv_mul h))

/-- The contraction of the fibre over `n`. -/
def contr (i : Fin 6) (n : Vec R) (q t : R) (p : Two R) : Two R :=
  (((((p.tv n (mid i n q) (-midInv i q)).tv (mid i n q) e₁ (-(-1))).scale t).tv
    (mid i n q) e₁ (-1)).tv n (mid i n q) (midInv i q))

lemma map_contr (f : R →+* T) (i : Fin 6) (n : Vec R) (q t : R) (p : Two R) :
    (contr i n q t p).map f = contr i (n.map f) (f q) (f t) (p.map f) := by
  simp only [contr, Two.map_tv, Two.map_scale, map_mid, map_midInv, map_e₁, map_neg, map_one]

lemma contr_eq {i : Fin 6} {n : Vec R} {q : R} (h : q * n.crd i = 1) (t : R) (p : Fibre n) :
    contr i n q t p.1 = (toFibre h ⟨Two.scale t ((toFibre h).symm p).1,
      Two.scale_isPlane t _⟩).1 := rfl

lemma contr_isPlane {i : Fin 6} {n : Vec R} {q : R} (h : q * n.crd i = 1) (t : R) (p : Fibre n) :
    IsPlane (contr i n q t p.1).1 n (contr i n q t p.1).2 := by
  exact (toFibre h ⟨Two.scale t ((toFibre h).symm p).1, Two.scale_isPlane t _⟩).2

lemma contr_one {i : Fin 6} {n : Vec R} {q : R} (h : q * n.crd i = 1) (p : Fibre n) :
    contr i n q 1 p.1 = p.1 := by
  rw [contr_eq h]
  have k : (⟨Two.scale 1 ((toFibre h).symm p).1, Two.scale_isPlane 1 _⟩ : Fibre (e₁ : Vec R)) =
      (toFibre h).symm p := Subtype.ext (Two.scale_one ((toFibre h).symm p).2)
  rw [k, Equiv.apply_symm_apply]

lemma contr_zero (i : Fin 6) (n : Vec R) (q : R) (p p' : Two R) :
    contr i n q 0 p = contr i n q 0 p' := by
  unfold contr
  rw [Two.scale_zero]

/-- A fibre over a vector with an invertible coordinate has the point `contr i n q 0 p`, for
every `p`. -/
lemma contr_zero_isPlane {i : Fin 6} {n : Vec R} {q : R} (h : q * n.crd i = 1) (p : Two R) :
    IsPlane (contr i n q 0 p).1 n (contr i n q 0 p).2 := by
  let p₀ : Fibre n := toFibre h ⟨Two.scale 0 p, Two.scale_isPlane 0 p⟩
  rw [contr_zero i n q p p₀.1]
  exact contr_isPlane h 0 p₀

/-- The inverse of a unit commutes with base change. -/
lemma map_ringInverse (f : R →+* T) {a : R} (h : IsUnit a) :
    f (Ring.inverse a) = Ring.inverse (f a) := by
  obtain ⟨a, rfl⟩ := h
  rw [Ring.inverse_unit]
  exact (Ring.inverse_unit (Units.map f.toMonoidHom a)).symm

end Algebra

/-! ## The map to `𝔸⁶ ∖ 0` -/

variable (S : Scheme.{u})

/-- `𝔸⁶ ∖ 0`, as the triples `(0, n, 0)` with `n ≠ 0`. -/
def punctP : Pts S := triPts (fun _ y ↦ y.2.1.Nonzero ∧ y.1 = Biv.zero ∧ y.2.2 = Vec.zero)
  fun g y h ↦ ⟨h.1.map g, by
    change y.1.map (pull g) = _ ∧ y.2.2.map (pull g) = _
    rw [h.2.1, h.2.2, map_vzero, map_bzero]
    exact ⟨rfl, rfl⟩⟩

/-- The map `(A, n, w) ↦ n`. -/
def nMap : planeNP S ⟶ punctP S where
  app _ := TypeCat.ofHom fun y ↦ ⟨(Biv.zero, y.1.2.1, Vec.zero), y.2.2, rfl, rfl⟩
  naturality _ _ g := typ_ext fun _ ↦ Subtype.ext
    (Prod.ext (map_bzero (pull g.unop)).symm (Prod.ext rfl (map_vzero (pull g.unop)).symm))

/-- The coordinates of `n`, as functions on `𝔸⁶ ∖ 0`. -/
def nCrd (i : Fin 6) : PtsFun (punctP S) :=
  ⟨fun _ y ↦ y.1.2.1.crd i, fun g _ ↦ crd_map (pull g) _ i⟩

variable {S}

/-- Over a part where a coordinate is invertible, `n` is an A¹-equivalence. -/
lemma isA1Equiv_nMap_part (i : Fin 6) (P : Part (punctP S))
    (hP : ∀ V x, P.mem V x → (nCrd S i).unitPart.mem V x) :
    IsA1Equiv (dis.map (Part.restr (nMap S) P)) := by
  let inv {V : SmFtSite S} (n : Vec (Fun V)) : Fun V := Ring.inverse (n.crd i)
  have hinv {V W : SmFtSite S} (g : W ⟶ V) (n : Vec (Fun V)) (h : IsUnit (n.crd i)) :
      inv (n.map (pull g)) = pull g (inv n) := by
    change Ring.inverse _ = _
    rw [crd_map, map_ringInverse _ h]
  have hmul {V : SmFtSite S} (n : Vec (Fun V)) (h : IsUnit (n.crd i)) : inv n * n.crd i = 1 :=
    Ring.inverse_mul_cancel _ h
  let z {V : SmFtSite S} : Two (Fun V) := (Biv.zero, Vec.zero)
  have hz {V W : SmFtSite S} (g : W ⟶ V) : (z : Two (Fun V)).map (pull g) = z :=
    Prod.ext (map_bzero _) (map_vzero _)
  -- the section
  let s : P.pts ⟶ (P.comap (nMap S)).pts :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦
        let c := contr i x.1.1.2.1 (inv x.1.1.2.1) 0 z
        ⟨⟨(c.1, x.1.1.2.1, c.2), contr_zero_isPlane (hmul _ (hP _ _ x.2)) z, x.1.2.1⟩, by
          have e : (nMap S).app V ⟨(c.1, x.1.1.2.1, c.2),
              contr_zero_isPlane (hmul _ (hP _ _ x.2)) z, x.1.2.1⟩ = x.1 :=
            Subtype.ext (Prod.ext x.1.2.2.1.symm (Prod.ext rfl x.1.2.2.2.symm))
          change P.mem V _
          rw [e]
          exact x.2⟩
      naturality := fun V W g ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext (by
        have k := map_contr (pull g.unop) i x.1.1.2.1 (inv x.1.1.2.1) 0 z
        rw [map_zero, hz, ← hinv g.unop _ (hP _ _ x.2)] at k
        exact Prod.ext (congrArg Prod.fst k).symm (Prod.ext rfl (congrArg Prod.snd k).symm))) }
  -- the contraction
  let H : timesLine (P.comap (nMap S)).pts ⟶ (P.comap (nMap S)).pts :=
    { app := fun V ↦ TypeCat.ofHom fun x ↦
        let c := contr i x.1.1.1.2.1 (inv x.1.1.1.2.1) x.2 (x.1.1.1.1, x.1.1.1.2.2)
        ⟨⟨(c.1, x.1.1.1.2.1, c.2), contr_isPlane (hmul _ (hP _ _ x.1.2)) x.2
          ⟨(x.1.1.1.1, x.1.1.1.2.2), x.1.1.2.1⟩, x.1.1.2.2⟩, x.1.2⟩
      naturality := fun V W g ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext (by
        have k := map_contr (pull g.unop) i x.1.1.1.2.1 (inv x.1.1.1.2.1) x.2
          (x.1.1.1.1, x.1.1.1.2.2)
        rw [← hinv g.unop x.1.1.1.2.1 (hP _ _ x.1.2)] at k
        exact Prod.ext (congrArg Prod.fst k).symm (Prod.ext rfl (congrArg Prod.snd k).symm))) }
  refine (isA1Equiv_of_lineRetract s (Part.restr (nMap S) P) ?_ H ?_ ?_).2
  · exact NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext
      (Prod.ext x.1.2.2.1.symm (Prod.ext rfl x.1.2.2.2.symm))))
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext ?_))
    have k := contr_zero i x.1.1.2.1 (inv x.1.1.2.1) (x.1.1.1, x.1.1.2.2) z
    have e : ((0 : ℤ) : Fun V.unop) = 0 := Int.cast_zero
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change (contr i x.1.1.2.1 (inv x.1.1.2.1) ((0 : ℤ) : Fun V.unop) (x.1.1.1, x.1.1.2.2)).1 = _
      rw [e, k]
      rfl
    · change (contr i x.1.1.2.1 (inv x.1.1.2.1) ((0 : ℤ) : Fun V.unop) (x.1.1.1, x.1.1.2.2)).2 = _
      rw [e, k]
      rfl
  · refine NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ Subtype.ext (Subtype.ext ?_))
    have k := contr_one (hmul _ (hP _ _ x.2)) ⟨(x.1.1.1, x.1.1.2.2), x.1.2.1⟩
    have e : ((1 : ℤ) : Fun V.unop) = 1 := Int.cast_one
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change (contr i x.1.1.2.1 (inv x.1.1.2.1) ((1 : ℤ) : Fun V.unop) (x.1.1.1, x.1.1.2.2)).1 = _
      rw [e]
      exact congrArg Prod.fst k
    · change (contr i x.1.1.2.1 (inv x.1.1.2.1) ((1 : ℤ) : Fun V.unop) (x.1.1.1, x.1.1.2.2)).2 = _
      rw [e]
      exact congrArg Prod.snd k

/-- *The locus `n ≠ 0` of the plane is equivalent to `𝔸⁶ ∖ 0`.* -/
theorem isA1Equiv_nMap (H : NisnevichLocal S) : IsA1Equiv (dis.map (nMap S)) := by
  refine isA1Equiv_of_local H (nMap S) (List.ofFn (nCrd S)) (fun V x p ↦ ?_) fun a ha P hP ↦ ?_
  · obtain ⟨i, hi⟩ := x.2.1 p
    exact ⟨nCrd S i, (List.mem_ofFn' _ _).2 ⟨i, rfl⟩, hi⟩
  · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha
    exact isA1Equiv_nMap_part i P hP

end AtlasOfSpheres.OP2.Symplectic

end
