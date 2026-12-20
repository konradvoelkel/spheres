/-
Copyright (c) 2026 Konrad Völkel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Konrad Völkel, Claude (Anthropic)
-/
module

public import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.KanComplex.GroupOne
public import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup

/-!
# The homotopy groups `π_n`, `n ≥ 2`, of a Kan complex are commutative

`SSet.KanComplex.π.mul_comm'`: `π_{n+2}(X, x)` is commutative, for TauCeti's simplicial homotopy
groups (`SSet.KanComplex.π`) of a Kan complex `X`.

The proof is a direct one with horn fillings, without geometric realization. A tuple `F` of `m + 2`
pointed `m`-simplices is a *cycle* (`PiComm.Cyc`) if it is the tuple of faces of an
`(m + 1)`-simplex. For a symmetric matrix `E` of pointed `m`-simplices, indexed by the `m + 3`
vertices of `Δ[m + 2]`, the rows (without the diagonal) are tuples of this kind, and if all rows
but one are cycles, so is the last one (`PiComm.fill`). The matrices used here are constant
outside the last five vertices (`PiComm.fill₅`), so a row is given by four entries, and
`(1, q, pq, p)` is a cycle exactly when `pq` is the product of `p` and `q`. Four matrices give the
commutativity.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial SSet SSet.KanComplex

namespace SSet.KanComplex

namespace PiComm

variable {X : SSet.{u}} {x : X _⦋0⦌} {m k : ℕ}

/-- The tuple `F` of pointed `m`-simplices is the tuple of the faces of an `(m + 1)`-simplex. -/
def Cyc (F : Fin (m + 2) → X.PtSimplex m x) : Prop :=
  ∃ φ : Δ[m + 1] ⟶ X, ∀ j, stdSimplex.δ j ≫ φ = (F j).map

/-- For a symmetric matrix of pointed simplices: if all rows but one are cycles, so is the last
one. -/
theorem fill [KanComplex X] (E : Fin (m + 3) → Fin (m + 3) → X.PtSimplex m x)
    (hE : ∀ i j, E i j = E j i) (j₀ : Fin (m + 3))
    (h : ∀ j, j ≠ j₀ → Cyc fun p ↦ E j (j.succAbove p)) :
    Cyc fun p ↦ E j₀ (j₀.succAbove p) := by
  choose φ hφ using h
  have hc : horn.IsCompatible (i := j₀) (fun j hj ↦ φ j hj) := by
    rw [horn.isCompatible_iff]
    intro i j hi hj hij
    refine (hφ i hi _).trans (Eq.trans ?_ (hφ j hj _).symm)
    dsimp only
    rw [Fin.succAbove_pred_of_lt _ _ hij, Fin.succAbove_castPred_of_lt _ _ hij, hE]
  refine ⟨stdSimplex.δ j₀ ≫ hc.liftOfKanComplex, fun p ↦ ?_⟩
  have key : ∀ j (hj : j ≠ j₀), stdSimplex.δ j ≫ hc.liftOfKanComplex = φ j hj :=
    fun j hj ↦ hc.δ_liftOfKanComplex j hj
  by_cases hp : p.castSucc < j₀
  · obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hp)
    have hj : p ≤ j := Fin.castSucc_lt_succ_iff.1 hp
    rw [stdSimplex.δ_comp_δ_assoc hj, key _ hp.ne, hφ]
    dsimp only
    rw [Fin.succAbove_of_castSucc_lt _ _ hp, hE,
      Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hj)]
  · have hp' := not_lt.1 hp
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last
      (fun h ↦ (Fin.castSucc_lt_last p).not_ge (h ▸ hp'))
    have hj : j ≤ p := Fin.castSucc_le_castSucc_iff.1 hp'
    have hj' : j.castSucc < p.succ := Fin.castSucc_lt_succ_iff.2 hj
    rw [← stdSimplex.δ_comp_δ_assoc hj, key _ hj'.ne', hφ]
    dsimp only
    rw [Fin.succAbove_of_le_castSucc _ _ hp', hE, Fin.succAbove_of_castSucc_lt _ _ hj']

/-- The tuple of `k + 4` pointed simplices with the last four entries `a`, `b`, `c`, `d`; the
others are constant. -/
def tup (a b c d : X.PtSimplex (k + 2) x) (p : Fin (k + 4)) : X.PtSimplex (k + 2) x :=
  if p.val = k then a else if p.val = k + 1 then b else if p.val = k + 2 then c else
    if p.val = k + 3 then d else .const

/-- The upper triangular matrix with the given entries in the last five rows and columns. -/
def mat (a₀₁ a₀₂ a₀₃ a₀₄ a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄ : X.PtSimplex (k + 2) x) (i j : ℕ) :
    X.PtSimplex (k + 2) x :=
  if i = k then
    if j = k + 1 then a₀₁ else if j = k + 2 then a₀₂ else if j = k + 3 then a₀₃ else a₀₄
  else if i = k + 1 then
    if j = k + 2 then a₁₂ else if j = k + 3 then a₁₃ else a₁₄
  else if i = k + 2 then
    if j = k + 3 then a₂₃ else a₂₄
  else if i = k + 3 then a₃₄ else .const

/-- The rows of a symmetric matrix of pointed simplices that is constant outside the last five
vertices. -/
def row (a₀₁ a₀₂ a₀₃ a₀₄ a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄ : X.PtSimplex (k + 2) x) (s : Fin 5) :
    Fin (k + 4) → X.PtSimplex (k + 2) x :=
  ![tup a₀₁ a₀₂ a₀₃ a₀₄, tup a₀₁ a₁₂ a₁₃ a₁₄, tup a₀₂ a₁₂ a₂₃ a₂₄, tup a₀₃ a₁₃ a₂₃ a₃₄,
    tup a₀₄ a₁₄ a₂₄ a₃₄] s

/-- If four of the five rows are cycles, so is the last one. -/
theorem fill₅ [KanComplex X] {a₀₁ a₀₂ a₀₃ a₀₄ a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄ : X.PtSimplex (k + 2) x}
    (s₀ : Fin 5)
    (h : ∀ s, s ≠ s₀ → Cyc (row a₀₁ a₀₂ a₀₃ a₀₄ a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄ s)) :
    Cyc (row a₀₁ a₀₂ a₀₃ a₀₄ a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄ s₀) := by
  let E : Fin (k + 5) → Fin (k + 5) → X.PtSimplex (k + 2) x := fun i j ↦
    mat a₀₁ a₀₂ a₀₃ a₀₄ a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄ (min i.val j.val) (max i.val j.val)
  have hval (j : Fin (k + 5)) (p : Fin (k + 4)) :
      (j.succAbove p).val = if p.val < j.val then p.val else p.val + 1 := by
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp
  have hrow (s : Fin 5) : (fun p ↦ E ⟨k + s, by omega⟩ (Fin.succAbove ⟨k + s, by omega⟩ p)) =
      row a₀₁ a₀₂ a₀₃ a₀₄ a₁₂ a₁₃ a₁₄ a₂₃ a₂₄ a₃₄ s := by
    funext p
    have hp := p.isLt
    simp only [E, hval]
    have hp' : p.val < k ∨ p.val = k ∨ p.val = k + 1 ∨ p.val = k + 2 ∨ p.val = k + 3 := by omega
    fin_cases s <;> obtain hp' | hp' | hp' | hp' | hp' := hp' <;>
      simp [row, tup, mat, hp'] <;> grind
  have hlow (j : Fin (k + 5)) (hj : j.val < k) (p : Fin (k + 4)) :
      E j (j.succAbove p) = .const := by
    have : min j.val (j.succAbove p).val < k := lt_of_le_of_lt (min_le_left _ _) hj
    simp only [E, mat]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  rw [← hrow]
  refine fill E (fun i j ↦ by simp only [E, min_comm, max_comm]) _ fun j hj ↦ ?_
  by_cases hk : j.val < k
  · simp only [hlow j hk]
    exact ⟨const x, fun i ↦ by simp⟩
  · obtain ⟨s, hs⟩ : ∃ s : Fin 5, j = ⟨k + s, by omega⟩ :=
      ⟨⟨j.val - k, by omega⟩, Fin.ext (by simp; omega)⟩
    rw [hs, hrow]
    exact h s fun h' ↦ hj (by rw [hs, h'])

/-! ### The cycles with a product -/

variable {p q r : X.PtSimplex (k + 2) x}

/-- The entries of `tup a b c d`: constant before the place `k`, then `a`, `b`, `c`, `d`. -/
lemma tup_eq (a b c d : X.PtSimplex (k + 2) x) {j : Fin (k + 4)} :
    (j.val < k → tup a b c d j = .const) ∧ (j.val = k → tup a b c d j = a) ∧
      (j.val = k + 1 → tup a b c d j = b) ∧ (j.val = k + 2 → tup a b c d j = c) ∧
      (j.val = k + 3 → tup a b c d j = d) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> unfold tup <;> grind

/-- `(1, q, pq, p)` is a cycle exactly when `pq` is a product of `p` and `q` in the last
direction. -/
lemma cyc_iff_mulStruct :
    Cyc (tup .const q r p) ↔ Nonempty (PtSimplex.MulStruct p q r (Fin.last (k + 1))) := by
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨{
      map := φ
      δ_castSucc_castSucc_map := by rw [hφ, (tup_eq _ _ _ _).2.2.1 (by simp)]
      δ_succ_castSucc_map := by rw [hφ, (tup_eq _ _ _ _).2.2.2.1 (by simp)]
      δ_succ_succ_map := by rw [hφ, (tup_eq _ _ _ _).2.2.2.2 (by simp)]
      δ_map_of_lt := fun j hj ↦ by
        have hj' : j.val < k + 1 := by simpa [Fin.lt_def] using hj
        rw [hφ]
        obtain h | h : j.val < k ∨ j.val = k := by omega
        · rw [(tup_eq _ _ _ _).1 h]; rfl
        · rw [(tup_eq _ _ _ _).2.1 h]; rfl
      δ_map_of_gt := fun j hj ↦ absurd hj (by simp [Fin.lt_def]; omega) }⟩
  · rintro ⟨h⟩
    refine ⟨h.map, fun j ↦ ?_⟩
    obtain hj | hj | hj | hj | hj : j.val < k ∨ j.val = k ∨ j.val = k + 1 ∨ j.val = k + 2 ∨
      j.val = k + 3 := by omega
    · rw [(tup_eq _ _ _ _).1 hj, h.δ_map_of_lt _ (by simp [Fin.lt_def]; omega)]; rfl
    · rw [(tup_eq _ _ _ _).2.1 hj, h.δ_map_of_lt _ (by simp [Fin.lt_def]; omega)]; rfl
    · rw [(tup_eq _ _ _ _).2.2.1 hj, ← h.δ_castSucc_castSucc_map]
      exact congrArg (fun i ↦ stdSimplex.δ i ≫ h.map) (Fin.ext (by simp [hj]))
    · rw [(tup_eq _ _ _ _).2.2.2.1 hj, ← h.δ_succ_castSucc_map]
      exact congrArg (fun i ↦ stdSimplex.δ i ≫ h.map) (Fin.ext (by simp [hj]))
    · rw [(tup_eq _ _ _ _).2.2.2.2 hj, ← h.δ_succ_succ_map]
      exact congrArg (fun i ↦ stdSimplex.δ i ≫ h.map) (Fin.ext (by simp [hj]))

/-- `(q, r, p, 1)` is a cycle if `r` is a product of `p` and `q` in the direction before the last
one. -/
lemma cyc_of_mulStruct (h : PtSimplex.MulStruct p q r (Fin.last k).castSucc) :
    Cyc (tup q r p .const) := by
  refine ⟨h.map, fun j ↦ ?_⟩
  obtain hj | hj | hj | hj | hj : j.val < k ∨ j.val = k ∨ j.val = k + 1 ∨ j.val = k + 2 ∨
    j.val = k + 3 := by omega
  · rw [(tup_eq _ _ _ _).1 hj, h.δ_map_of_lt _ (by simp [Fin.lt_def]; omega)]; rfl
  · rw [(tup_eq _ _ _ _).2.1 hj, ← h.δ_castSucc_castSucc_map]
    exact congrArg (fun i ↦ stdSimplex.δ i ≫ h.map) (Fin.ext (by simp [hj]))
  · rw [(tup_eq _ _ _ _).2.2.1 hj, ← h.δ_succ_castSucc_map]
    exact congrArg (fun i ↦ stdSimplex.δ i ≫ h.map) (Fin.ext (by simp [hj]))
  · rw [(tup_eq _ _ _ _).2.2.2.1 hj, ← h.δ_succ_succ_map]
    exact congrArg (fun i ↦ stdSimplex.δ i ≫ h.map) (Fin.ext (by simp [hj]))
  · rw [(tup_eq _ _ _ _).2.2.2.2 hj, h.δ_map_of_gt _ (by simp [Fin.lt_def]; omega)]; rfl

/-- In a Kan complex, `(1, q, r, p)` is a cycle exactly when `[p] [q] = [r]` in `π`. -/
lemma cyc_iff_mul [KanComplex X] : Cyc (tup .const q r p) ↔ π.mk p * π.mk q = π.mk r :=
  cyc_iff_mulStruct.trans π.mul_mk_eq_iff.symm

variable (p) in
/-- `(1, p, p, 1)` is a cycle: `p = 1 · p`. -/
lemma cyc_mid : Cyc (tup .const p p .const) :=
  cyc_iff_mulStruct.2 ⟨.oneMul p _⟩

variable (p) in
/-- `(1, 1, p, p)` is a cycle: `p = p · 1`. -/
lemma cyc_right : Cyc (tup .const .const p p) :=
  cyc_iff_mulStruct.2 ⟨.mulOne p _⟩

variable (p) in
/-- `(p, p, 1, 1)` is a cycle: `p = 1 · p` in the direction before the last one. -/
lemma cyc_left : Cyc (tup p p .const .const) :=
  cyc_of_mulStruct (.oneMul p _)

variable [KanComplex X]

/-- The product in the direction before the last one is the opposite of the product. -/
lemma mul_of_cyc {u y w : X.PtSimplex (k + 2) x} (h : Cyc (tup y w u .const)) :
    π.mk w = π.mk y * π.mk u := by
  obtain ⟨v, hv⟩ := π.mk_surjective (π.mk u)⁻¹
  have h₁ : Cyc (tup .const v y w) :=
    fill₅ (a₀₁ := .const) (a₀₂ := .const) (a₀₃ := y) (a₀₄ := y) (a₁₂ := v) (a₁₃ := y) (a₁₄ := w)
      (a₂₃ := .const) (a₂₄ := u) (a₃₄ := .const) 1 fun s hs ↦ by
        fin_cases s
        · exact cyc_right y
        · exact absurd rfl hs
        · exact cyc_iff_mul.2 (by rw [hv, mul_inv_cancel, ← π.one_eq_group_one, π.one_def])
        · exact cyc_left y
        · exact h
  rw [← cyc_iff_mul.1 h₁, hv, inv_mul_cancel_right]

/-- The product in the direction before the last one is the product. -/
lemma mul_of_cyc' {u y w : X.PtSimplex (k + 2) x} (h : Cyc (tup y w u .const)) :
    π.mk w = π.mk u * π.mk y := by
  obtain ⟨v, hv⟩ := π.mk_surjective (π.mk u)⁻¹
  have hu : Cyc (tup .const u .const v) :=
    cyc_iff_mul.2 (by rw [hv, inv_mul_cancel, ← π.one_eq_group_one, π.one_def])
  have h₁ : Cyc (tup v .const .const v) :=
    fill₅ (a₀₁ := .const) (a₀₂ := u) (a₀₃ := .const) (a₀₄ := v) (a₁₂ := u) (a₁₃ := u)
      (a₁₄ := .const) (a₂₃ := .const) (a₂₄ := .const) (a₃₄ := v) 4 fun s hs ↦ by
        fin_cases s
        · exact hu
        · exact cyc_mid u
        · exact cyc_left u
        · exact hu
        · exact absurd rfl hs
  have h₂ : Cyc (tup y w .const v) :=
    fill₅ (a₀₁ := y) (a₀₂ := w) (a₀₃ := .const) (a₀₄ := v) (a₁₂ := w) (a₁₃ := u)
      (a₁₄ := .const) (a₂₃ := .const) (a₂₄ := .const) (a₃₄ := v) 0 fun s hs ↦ by
        fin_cases s
        · exact absurd rfl hs
        · exact h
        · exact cyc_left w
        · exact hu
        · exact h₁
  have h₃ : Cyc (tup .const w y v) :=
    fill₅ (a₀₁ := .const) (a₀₂ := y) (a₀₃ := y) (a₀₄ := .const) (a₁₂ := w) (a₁₃ := y)
      (a₁₄ := v) (a₂₃ := .const) (a₂₄ := v) (a₃₄ := .const) 1 fun s hs ↦ by
        fin_cases s
        · exact cyc_mid y
        · exact absurd rfl hs
        · exact h₂
        · exact cyc_left y
        · exact cyc_mid v
  rw [← cyc_iff_mul.1 h₃, hv, mul_inv_cancel_left]

end PiComm

open PiComm in
/-- **`π_{n+2}` of a Kan complex is commutative.** -/
protected theorem π.mul_comm' {X : SSet.{u}} [KanComplex X] {x : X _⦋0⦌} {k : ℕ}
    (a b : π (k + 2) X x) : a * b = b * a := by
  induction a with | mk p
  induction b with | mk q
  obtain ⟨r, ⟨h⟩⟩ := PtSimplex.MulStruct.nonempty p q (Fin.last k).castSucc
  exact (mul_of_cyc' (cyc_of_mulStruct h)).symm.trans (mul_of_cyc (cyc_of_mulStruct h))

end SSet.KanComplex
