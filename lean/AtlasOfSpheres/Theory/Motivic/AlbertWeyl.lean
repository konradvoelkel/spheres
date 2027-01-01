import AtlasOfSpheres.Theory.Motivic.AlbertRootMatrix

/-!
# The long root elements in the Chevalley group of the split Albert algebra

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

## Main definitions and results

* `H A`: the subgroup of the automorphisms of the split Albert algebra whose matrices are points of
  the Chevalley group of `albertDatum`. By `points_le_range` it is that group.
* `rootAut_mem`, `gRot_mem`: it contains the simple root elements, and the cyclic permutation, which
  is a product of four simple reflections.
* `exists_long`: it contains the 24 long root elements, with their action on the coordinates of the
  three octonions (the table `tb`). They are conjugate by simple reflections.

The identities of integral matrices are checked by the kernel.

## Generality

Every commutative ring.

## References

None was read for this file.
-/

universe u

open TauCeti Matrix AtlasOfSpheres.Sparse AtlasOfSpheres.AlbertF4 AtlasOfSpheres.Chevalley

namespace AtlasOfSpheres.OP2.RootGroup

/-! ## The tables -/

/-- The matrices of the simple reflections. -/
def nL : Fin 4 → SL 27 := ![
  [(0, 0, 1), (1, 1, 1), (2, 2, 1), (3, 3, 1), (4, 4, 1), (5, 6, -1), (6, 5, 1), (7, 7, 1),
    (8, 9, -1), (9, 8, 1), (10, 10, 1), (11, 11, 1), (12, 12, 1), (13, 14, -1), (14, 13, 1),
    (15, 15, 1), (16, 17, -1), (17, 16, 1), (18, 18, 1), (19, 19, 1), (20, 20, 1), (21, 22, -1),
    (22, 21, 1), (23, 23, 1), (24, 25, -1), (25, 24, 1), (26, 26, 1)],
  [(0, 0, 1), (1, 1, 1), (2, 2, 1), (3, 5, -1), (4, 8, 1), (5, 3, 1), (6, 6, 1), (7, 7, 1),
    (8, 4, -1), (9, 9, 1), (10, 10, 1), (11, 16, -1), (12, 13, 1), (13, 12, -1), (14, 14, 1),
    (15, 15, 1), (16, 11, 1), (17, 17, 1), (18, 18, 1), (19, 19, 1), (20, 20, 1), (21, 21, 1),
    (22, 26, -1), (23, 25, 1), (24, 24, 1), (25, 23, -1), (26, 22, 1)],
  [(0, 0, 1), (1, 2, 1), (2, 1, 1), (3, 4, -1), (4, 3, -1), (5, 5, 1), (6, 6, 1), (7, 7, 1),
    (8, 8, 1), (9, 9, 1), (10, 10, 1), (11, 20, -1), (12, 19, -1), (13, 21, 1), (14, 22, 1),
    (15, 23, 1), (16, 24, 1), (17, 25, 1), (18, 26, 1), (19, 12, 1), (20, 11, 1), (21, 13, -1),
    (22, 14, -1), (23, 15, -1), (24, 16, -1), (25, 17, -1), (26, 18, -1)],
  [(0, 1, 1), (1, 0, 1), (2, 2, 1), (3, 12, -1), (4, 11, -1), (5, 13, 1), (6, 14, 1), (7, 15, 1),
    (8, 16, 1), (9, 17, 1), (10, 18, 1), (11, 4, 1), (12, 3, 1), (13, 5, -1), (14, 6, -1),
    (15, 7, -1), (16, 8, -1), (17, 9, -1), (18, 10, -1), (19, 20, -1), (20, 19, -1), (21, 21, 1),
    (22, 22, 1), (23, 23, 1), (24, 24, 1), (25, 25, 1), (26, 26, 1)]]

/-- Their inverses. -/
def nL' : Fin 4 → SL 27 := ![
  [(0, 0, 1), (1, 1, 1), (2, 2, 1), (3, 3, 1), (4, 4, 1), (5, 6, 1), (6, 5, -1), (7, 7, 1),
    (8, 9, 1), (9, 8, -1), (10, 10, 1), (11, 11, 1), (12, 12, 1), (13, 14, 1), (14, 13, -1),
    (15, 15, 1), (16, 17, 1), (17, 16, -1), (18, 18, 1), (19, 19, 1), (20, 20, 1), (21, 22, 1),
    (22, 21, -1), (23, 23, 1), (24, 25, 1), (25, 24, -1), (26, 26, 1)],
  [(0, 0, 1), (1, 1, 1), (2, 2, 1), (3, 5, 1), (4, 8, -1), (5, 3, -1), (6, 6, 1), (7, 7, 1),
    (8, 4, 1), (9, 9, 1), (10, 10, 1), (11, 16, 1), (12, 13, -1), (13, 12, 1), (14, 14, 1),
    (15, 15, 1), (16, 11, -1), (17, 17, 1), (18, 18, 1), (19, 19, 1), (20, 20, 1), (21, 21, 1),
    (22, 26, 1), (23, 25, -1), (24, 24, 1), (25, 23, 1), (26, 22, -1)],
  [(0, 0, 1), (1, 2, 1), (2, 1, 1), (3, 4, -1), (4, 3, -1), (5, 5, 1), (6, 6, 1), (7, 7, 1),
    (8, 8, 1), (9, 9, 1), (10, 10, 1), (11, 20, 1), (12, 19, 1), (13, 21, -1), (14, 22, -1),
    (15, 23, -1), (16, 24, -1), (17, 25, -1), (18, 26, -1), (19, 12, -1), (20, 11, -1),
    (21, 13, 1), (22, 14, 1), (23, 15, 1), (24, 16, 1), (25, 17, 1), (26, 18, 1)],
  [(0, 1, 1), (1, 0, 1), (2, 2, 1), (3, 12, 1), (4, 11, 1), (5, 13, -1), (6, 14, -1), (7, 15, -1),
    (8, 16, -1), (9, 17, -1), (10, 18, -1), (11, 4, -1), (12, 3, -1), (13, 5, 1), (14, 6, 1),
    (15, 7, 1), (16, 8, 1), (17, 9, 1), (18, 10, 1), (19, 20, -1), (20, 19, -1), (21, 21, 1),
    (22, 22, 1), (23, 23, 1), (24, 24, 1), (25, 25, 1), (26, 26, 1)]]

/-- The 24 long roots: the root element `n` adds to the coordinate `i` of the entry `e` the multiple
`c s` of the coordinate `j`, for the two triples `(i, j, c)` in `tb n e`. -/
def tb : Fin 24 → Fin 3 → (Fin 8 × Fin 8 × ℤ) × (Fin 8 × Fin 8 × ℤ) := ![
  ![((3, 2, 1), (5, 6, -1)), ((3, 2, 1), (5, 6, -1)), ((3, 2, 1), (5, 6, -1))],
  ![((2, 3, -1), (6, 5, 1)), ((2, 3, -1), (6, 5, 1)), ((2, 3, -1), (6, 5, 1))],
  ![((1, 6, -1), (3, 0, -1)), ((0, 6, 1), (3, 1, 1)), ((5, 4, -1), (7, 2, 1))],
  ![((0, 3, 1), (6, 1, 1)), ((1, 3, -1), (6, 0, -1)), ((2, 7, -1), (4, 5, 1))],
  ![((1, 5, 1), (2, 0, 1)), ((0, 5, -1), (2, 1, -1)), ((6, 4, -1), (7, 3, 1))],
  ![((0, 6, 1), (3, 1, 1)), ((5, 4, -1), (7, 2, 1)), ((1, 6, -1), (3, 0, -1))],
  ![((0, 2, -1), (5, 1, -1)), ((1, 2, 1), (5, 0, 1)), ((3, 7, -1), (4, 6, 1))],
  ![((1, 3, -1), (6, 0, -1)), ((2, 7, -1), (4, 5, 1)), ((0, 3, 1), (6, 1, 1))],
  ![((0, 5, -1), (2, 1, -1)), ((6, 4, -1), (7, 3, 1)), ((1, 5, 1), (2, 0, 1))],
  ![((2, 6, 1), (3, 5, -1)), ((0, 4, 1), (7, 1, 1)), ((1, 4, -1), (7, 0, -1))],
  ![((5, 4, -1), (7, 2, 1)), ((1, 6, -1), (3, 0, -1)), ((0, 6, 1), (3, 1, 1))],
  ![((1, 2, 1), (5, 0, 1)), ((3, 7, -1), (4, 6, 1)), ((0, 2, -1), (5, 1, -1))],
  ![((5, 3, 1), (6, 2, -1)), ((1, 7, -1), (4, 0, -1)), ((0, 7, 1), (4, 1, 1))],
  ![((2, 7, -1), (4, 5, 1)), ((0, 3, 1), (6, 1, 1)), ((1, 3, -1), (6, 0, -1))],
  ![((6, 4, -1), (7, 3, 1)), ((1, 5, 1), (2, 0, 1)), ((0, 5, -1), (2, 1, -1))],
  ![((1, 4, -1), (7, 0, -1)), ((2, 6, 1), (3, 5, -1)), ((0, 4, 1), (7, 1, 1))],
  ![((3, 7, -1), (4, 6, 1)), ((0, 2, -1), (5, 1, -1)), ((1, 2, 1), (5, 0, 1))],
  ![((0, 7, 1), (4, 1, 1)), ((5, 3, 1), (6, 2, -1)), ((1, 7, -1), (4, 0, -1))],
  ![((0, 4, 1), (7, 1, 1)), ((1, 4, -1), (7, 0, -1)), ((2, 6, 1), (3, 5, -1))],
  ![((1, 7, -1), (4, 0, -1)), ((0, 7, 1), (4, 1, 1)), ((5, 3, 1), (6, 2, -1))],
  ![((2, 4, 1), (7, 5, -1)), ((2, 4, 1), (7, 5, -1)), ((2, 4, 1), (7, 5, -1))],
  ![((4, 2, -1), (5, 7, 1)), ((4, 2, -1), (5, 7, 1)), ((4, 2, -1), (5, 7, 1))],
  ![((3, 4, 1), (7, 6, -1)), ((3, 4, 1), (7, 6, -1)), ((3, 4, 1), (7, 6, -1))],
  ![((4, 3, -1), (6, 7, 1)), ((4, 3, -1), (6, 7, 1)), ((4, 3, -1), (6, 7, 1))]]

/-- The long root from which a long root is obtained by a simple reflection. -/
def par : Fin 24 → Fin 24 :=
  ![0, 0, 0, 1, 2, 2, 3, 3, 4, 5, 5, 6, 7, 7, 8, 9, 11, 12, 15, 17, 18, 19, 20, 21]

/-- The simple reflection. -/
def st : Fin 24 → Fin 4 :=
  ![0, 0, 1, 1, 0, 2, 0, 2, 2, 1, 3, 2, 1, 3, 3, 3, 3, 3, 2, 2, 1, 1, 0, 0]

/-- The matrix of a long root. -/
def lgL (n : Fin 24) : SL 27 := (List.finRange 3).flatMap fun e ↦
  [(idx (.inr (e, (tb n e).1.1)), idx (.inr (e, (tb n e).1.2.1)), (tb n e).1.2.2),
    (idx (.inr (e, (tb n e).2.1)), idx (.inr (e, (tb n e).2.2.1)), (tb n e).2.2.2)]

/-- The identity matrix. -/
def oneL : SL 27 := diagL fun _ ↦ 1

/-- The matrix of a simple root element with an integral parameter. -/
def xL (k : Fin 4 ⊕ Fin 4) (a : ℤ) : SL 27 := oneL ++ smulS a (rL k) ++ smulS (a ^ 2) (rL2 k)

lemma nL_eq (i : Fin 4) : isZ (mulS (xL (.inl i) 1) (mulS (xL (.inr i) (-1)) (xL (.inl i) 1)) ++
    negL (nL i)) = true := by
  revert i
  decide +kernel

lemma nL_mul (i : Fin 4) : isZ (mulS (nL i) (nL' i) ++ negL oneL) = true := by
  revert i
  decide +kernel

lemma lgL_zero : isZ (rL (.inl 0) ++ negL (lgL 0)) = true := by decide +kernel

lemma lgL_conj (n : Fin 24) (h : n ≠ 0) : par n < n ∧
    isZ (mulS (nL (st n)) (mulS (lgL (par n)) (nL' (st n))) ++ negL (lgL n)) = true := by
  revert n
  decide +kernel

/-- The cyclic permutation of the coordinates. -/
def rotIdx : Fin 27 → Fin 27 := ![2, 0, 1, 19, 20, 21, 22, 23, 24, 25, 26, 3, 4, 5, 6, 7, 8, 9, 10,
  11, 12, 13, 14, 15, 16, 17, 18]

/-- Its matrix. -/
def rotL : SL 27 := (List.finRange 27).map fun k ↦ (k, rotIdx k, 1)

lemma rot_word : isZ (mulS (nL 2) (mulS (nL 2) (mulS (nL 3) (nL 2))) ++ negL rotL) = true := by
  decide +kernel

lemma coef_rotL (a b : Fin 27) : coef rotL a b = if rotIdx a = b then 1 else 0 := by
  revert a b
  decide +kernel

noncomputable section

variable {A : Type u} [CommRing A]

variable (A) in
/-- The automorphisms whose matrices are points of the Chevalley group of `albertDatum`. -/
def H : Subgroup (F4 A) := (albertDatum.points A : Subgroup (GL (Fin 27) A)).comap Φ

lemma mem_H {g : F4 A} : g ∈ H A ↔ Φ g ∈ (albertDatum.points A : Subgroup (GL (Fin 27) A)) :=
  Iff.rfl

lemma rootAut_mem (k : Fin 4 ⊕ Fin 4) (a : A) : rootAut a k ∈ H A := by
  have h := Φ_rootAut k (Multiplicative.ofAdd a)
  rw [toAdd_ofAdd] at h
  rw [mem_H, h]
  exact (sr albertDatum A k _).2

lemma H_map {B : Type*} [CommRing B] (f : A →+* B) {g : F4 A} (h : g ∈ H A) : F4.map f g ∈ H B := by
  rw [mem_H, Φ_map]
  exact map_mem_points albertDatum f h

/-- The simple reflections over `ℤ`. -/
def rn (i : Fin 4) : F4 ℤ := rootAut 1 (.inl i) * rootAut (-1) (.inr i) * rootAut 1 (.inl i)

lemma rn_mem (i : Fin 4) : rn i ∈ H ℤ :=
  mul_mem (mul_mem (rootAut_mem _ _) (rootAut_mem _ _)) (rootAut_mem _ _)

lemma toMat_oneL : toMat oneL = 1 := (toMat_diagL _).trans diagonal_one

lemma Φ_rootAut_int (k : Fin 4 ⊕ Fin 4) (a : ℤ) : (Φ (rootAut a k)).1 = toMat (xL k a) := by
  have h := congrArg Units.val (Φ_rootAut k (Multiplicative.ofAdd a))
  refine (h.trans (coe_sr_albertDatum k (Multiplicative.ofAdd a))).trans ?_
  have e (M : Matrix (Fin 27) (Fin 27) ℤ) : M.map (Int.cast : ℤ → ℤ) = M := by
    ext i j
    exact Int.cast_id
  rw [e, e, toAdd_ofAdd, xL, toMat_append, toMat_append, toMat_smulS, toMat_smulS, toMat_oneL]

lemma Φ_rn (i : Fin 4) : (Φ (rn i)).1 = toMat (nL i) := by
  rw [rn, map_mul, map_mul, Units.val_mul, Units.val_mul, Φ_rootAut_int, Φ_rootAut_int, mul_assoc,
    ← toMat_mulS, ← toMat_mulS]
  exact toMat_eq (nL_eq i)

lemma Φ_rn_inv (i : Fin 4) : (Φ (rn i)⁻¹).1 = toMat (nL' i) := by
  have h : (Φ (rn i)).1 * toMat (nL' i) = 1 := by
    rw [Φ_rn, ← toMat_mulS, ← toMat_oneL]
    exact toMat_eq (nL_mul i)
  rw [map_inv]
  exact Units.inv_eq_of_mul_eq_one_right h

lemma Φ_gRot : (Φ (gRot : F4 ℤ)).1 = toMat rotL := by
  refine matrix_ext fun x ↦ funext fun k ↦ ?_
  have h : (toMat rotL *ᵥ crd ℤ x) k = crd ℤ x (rotIdx k) := by
    simp [mulVec, dotProduct, toMat_apply, coef_rotL]
  rw [h, Φ_mulVec]
  change crd ℤ (rot x) k = _
  rw [crd_eq, crd_eq]
  fin_cases k <;> rfl

/-- The cyclic permutation lies in the Chevalley group. -/
lemma gRot_mem : (gRot : F4 A) ∈ H A := by
  have h : (gRot : F4 ℤ) = rn 2 * (rn 2 * (rn 3 * rn 2)) := by
    refine Φ_injective (Units.ext ?_)
    rw [Φ_gRot, map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, Units.val_mul, Φ_rn, Φ_rn,
      ← toMat_mulS, ← toMat_mulS, ← toMat_mulS]
    exact (toMat_eq rot_word).symm
  have h' : (gRot : F4 ℤ) ∈ H ℤ :=
    h ▸ mul_mem (rn_mem _) (mul_mem (rn_mem _) (mul_mem (rn_mem _) (rn_mem _)))
  have e : (gRot : F4 A) = F4.map (Int.castRingHom A) gRot := F4.eq_map _ fun _ ↦ rfl
  exact e ▸ H_map _ h'

/-- The integral matrix over another ring. -/
abbrev cst (M : Matrix (Fin 27) (Fin 27) ℤ) : Matrix (Fin 27) (Fin 27) A :=
  (Int.castRingHom A).mapMatrix M

lemma exists_long_matrix (n : Fin 24) (s : A) :
    ∃ h ∈ H A, (Φ h).1 = 1 + s • cst (toMat (lgL n)) := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      refine ⟨rootAut s (.inl 0), rootAut_mem _ _, ?_⟩
      have h := congrArg Units.val (Φ_rootAut (.inl 0) (Multiplicative.ofAdd s))
      refine (h.trans (coe_sr_albertDatum _ _)).trans ?_
      have z : toMat (rL2 (.inl 0)) = 0 := rfl
      rw [z, Matrix.map_zero _ Int.cast_zero, smul_zero, add_zero, toAdd_ofAdd,
        ← toMat_eq lgL_zero]
      rfl
    · obtain ⟨hp, e⟩ := lgL_conj n hn
      obtain ⟨h, hh, k⟩ := ih (par n) hp
      let r : F4 A := F4.map (Int.castRingHom A) (rn (st n))
      have hr : r ∈ H A := H_map _ (rn_mem _)
      have r₁ : (Φ r).1 = cst (toMat (nL (st n))) := by
        rw [Φ_map, ← Φ_rn]
        rfl
      have r₂ : (Φ r⁻¹).1 = cst (toMat (nL' (st n))) := by
        rw [← map_inv, Φ_map, ← Φ_rn_inv]
        rfl
      refine ⟨r * h * r⁻¹, mul_mem (mul_mem hr hh) (inv_mem hr), ?_⟩
      have u : (Φ r).1 * (Φ r⁻¹).1 = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      rw [map_mul, map_mul, Units.val_mul, Units.val_mul, k, Matrix.mul_add, Matrix.mul_one,
        Matrix.add_mul, u, r₁, r₂, mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, mul_assoc,
        ← toMat_mulS, ← toMat_mulS, toMat_eq e]

/-- What the long root `n` adds to the coordinates of the entry `e`. -/
def eff (n : Fin 24) (e : Fin 3) (y : Fin 8 → A) (k : Fin 8) : A :=
  (if (tb n e).1.1 = k then ((tb n e).1.2.2 : A) * y (tb n e).1.2.1 else 0) +
    if (tb n e).2.1 = k then ((tb n e).2.2.2 : A) * y (tb n e).2.2.1 else 0

lemma app_cons (e) (l : SL 27) (v : Fin 27 → A) (k) :
    app (e :: l) v k = (if e.1 = k then (e.2.2 : A) * v e.2.1 else 0) + app l v k := by
  rw [app, app, List.filter_cons]
  by_cases h : e.1 = k
  · simp [h]
  · simp [h]

lemma crd_inl (x : AlbertAlgebra A) (i : Fin 3) : crd A x (idx (.inl i)) = x.diag i :=
  congrArg (crdEquiv A x) (idx.symm_apply_apply _)

lemma crd_inr (x : AlbertAlgebra A) (e : Fin 3) (j : Fin 8) :
    crd A x (idx (.inr (e, j))) = octCrd (x.offDiag e) j :=
  congrArg (crdEquiv A x) (idx.symm_apply_apply _)

lemma app_lgL_inl (n : Fin 24) (v : Fin 27 → A) (i : Fin 3) : app (lgL n) v (idx (.inl i)) = 0 := by
  have h : lgL n = [(idx (.inr (0, (tb n 0).1.1)), idx (.inr (0, (tb n 0).1.2.1)), (tb n 0).1.2.2),
    (idx (.inr (0, (tb n 0).2.1)), idx (.inr (0, (tb n 0).2.2.1)), (tb n 0).2.2.2),
    (idx (.inr (1, (tb n 1).1.1)), idx (.inr (1, (tb n 1).1.2.1)), (tb n 1).1.2.2),
    (idx (.inr (1, (tb n 1).2.1)), idx (.inr (1, (tb n 1).2.2.1)), (tb n 1).2.2.2),
    (idx (.inr (2, (tb n 2).1.1)), idx (.inr (2, (tb n 2).1.2.1)), (tb n 2).1.2.2),
    (idx (.inr (2, (tb n 2).2.1)), idx (.inr (2, (tb n 2).2.2.1)), (tb n 2).2.2.2)] := rfl
  rw [h]
  simp only [app_cons, idx.apply_eq_iff_eq, reduceCtorEq, ite_false, zero_add]
  rfl

lemma app_lgL_inr (n : Fin 24) (v : Fin 27 → A) (e : Fin 3) (j : Fin 8) :
    app (lgL n) v (idx (.inr (e, j))) = eff n e (fun j ↦ v (idx (.inr (e, j)))) j := by
  have h : lgL n = [(idx (.inr (0, (tb n 0).1.1)), idx (.inr (0, (tb n 0).1.2.1)), (tb n 0).1.2.2),
    (idx (.inr (0, (tb n 0).2.1)), idx (.inr (0, (tb n 0).2.2.1)), (tb n 0).2.2.2),
    (idx (.inr (1, (tb n 1).1.1)), idx (.inr (1, (tb n 1).1.2.1)), (tb n 1).1.2.2),
    (idx (.inr (1, (tb n 1).2.1)), idx (.inr (1, (tb n 1).2.2.1)), (tb n 1).2.2.2),
    (idx (.inr (2, (tb n 2).1.1)), idx (.inr (2, (tb n 2).1.2.1)), (tb n 2).1.2.2),
    (idx (.inr (2, (tb n 2).2.1)), idx (.inr (2, (tb n 2).2.2.1)), (tb n 2).2.2.2)] := rfl
  have z (v : Fin 27 → A) (k) : app ([] : SL 27) v k = 0 := rfl
  rw [h]
  simp only [app_cons, idx.apply_eq_iff_eq, Sum.inr.injEq, Prod.mk.injEq, z, eff]
  fin_cases e <;> simp

/-- *The long root elements.* -/
theorem exists_long (n : Fin 24) (s : A) : ∃ h ∈ H A, ∀ x, (h.1 x).diag = x.diag ∧ ∀ e j,
    octCrd ((h.1 x).offDiag e) j =
      octCrd (x.offDiag e) j + s * eff n e (octCrd (x.offDiag e)) j := by
  obtain ⟨h, hh, k⟩ := exists_long_matrix n s
  have m (x) (i) : crd A (h.1 x) i = crd A x i + s * app (lgL n) (crd A x) i := by
    rw [← Φ_mulVec, k, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    exact congrArg (_ + s * ·) (toMat_mulVec _ _ _)
  refine ⟨h, hh, fun x ↦ ⟨funext fun i ↦ ?_, fun e j ↦ ?_⟩⟩
  · have := m x (idx (.inl i))
    rwa [app_lgL_inl, mul_zero, add_zero, crd_inl, crd_inl] at this
  · have := m x (idx (.inr (e, j)))
    rw [app_lgL_inr, crd_inr, crd_inr] at this
    refine this.trans (congrArg (fun y ↦ _ + s * eff n e y j) (funext fun j ↦ ?_))
    exact crd_inr x e j

end

end AtlasOfSpheres.OP2.RootGroup
