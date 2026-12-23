import AtlasOfSpheres.Theory.Steenrod.SteenrodResolutionTable

/-!
# A checked certificate gives a resolution

If `c.check = true`, then the lists of `c` describe a complex of free modules over the Steenrod
algebra that resolves `𝔽₂` in the degrees `≤ c.top` (`ExtCertificate.Valid.resolution`). The
differentials vanish into every module living in one degree, because every term has positive degree
(`ExtCertificate.Minimal`, `ExtCertificate.Valid.diff_comp`). The resolution itself does not need
this: `Valid` allows terms of degree `0`, which occur in the resolution over the motivic Steenrod
algebra at `τ = 1` (`MotivicTauOne.lean`).
-/

namespace AtlasOfSpheres.ExtCertificate

open DualSteenrod ExtCheck SteenrodAlgebra TauCeti TauCeti.GradedModuleCat CategoryTheory
open scoped TensorProduct DirectSum

/-! ### Lists -/

/-- An entry that `look` finds is in the list. -/
theorem mem_of_look {q : ℕ × ℕ} {M : List ((ℕ × ℕ) × Places)} {l : Places}
    (h : look q M = some l) : (q, l) ∈ M := by
  induction M with
  | nil => simp [look] at h
  | cons x M ih =>
    obtain ⟨p, l'⟩ := x
    by_cases hp : eqp q p = true
    · obtain rfl := eqp_iff.1 hp
      simp only [look, hp, Bool.cond_true, Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
    · simp only [look, hp, Bool.cond_false] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The sum over the places of `contract i S l` is the sum over the terms of `l` whose second
component is `S`, moved to the generator `i`. -/
theorem sumOn_contract {B : Type*} [AddCommGroup B] (f : ℕ × ℕ → B) (i S : ℕ) (l : Places) :
    sumOn f (contract i S l) = sumOn (fun p ↦ if p.2 = S then f (i, p.1) else 0) l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : p.2 = S
    · simp [contract, h, ih]
    · have h' : Nat.beq p.2 S = false := Bool.eq_false_iff.2 (by simpa using h)
      simp [contract, h, h', ih]

/-! ### Values in free modules -/

section Free

variable {n : ℕ} {dg : Fin n → ℤ}

/-- The value of an element of a free module at a place: the coefficient of the monomial in the
coordinate. -/
noncomputable def at' (z : free deg dg) (p : ℕ × ℕ) : ZMod 2 :=
  if h : p.1 < n then coeff (expo p.2) (z ⟨p.1, h⟩) else 0

/-- The sum of the values over a list of places. -/
noncomputable def ev (z : free deg dg) (l : Places) : ZMod 2 := sumOn (at' z) l

/-- The element of a free module with given coordinates. -/
noncomputable def ofCoords (w : Fin n → SteenrodAlgebra) : free deg dg :=
  (DFinsupp.equivFunOnFintype (ι := Fin n) (β := fun _ ↦ SteenrodAlgebra)).symm w

/-- The coordinates of `ofCoords w` are `w`. -/
theorem ofCoords_apply (w : Fin n → SteenrodAlgebra) (i : Fin n) :
    (ofCoords w : free deg dg) i = w i := rfl

/-- The value of a map out of a free module. -/
theorem freeLift_apply {M : GradedModuleCat.{0} deg} (x : ∀ i, M.grading.piece (dg i))
    (z : free deg dg) : (freeLift x).hom z = ∑ i, z i • (x i : M) := by
  conv_lhs => rw [← DirectSum.sum_univ_of z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact freeLift_lof x i (z i)

end Free

/-- The coefficient of a product with a Milnor basis element, from the coproduct of the monomial. -/
theorem coeff_mul_milnor {m : ℕ →₀ ℕ} {l : Places} (hl : GoodL l)
    (hs : sem l = comulAlg (mono m)) (a : SteenrodAlgebra) {S : ℕ} (hS : Good S) :
    coeff m (a * milnor (expo S)) =
      sumOn (fun p ↦ if p.2 = S then coeff (expo p.1) a else 0) l := by
  classical
  have h0 : coeff m (a * milnor (expo S)) = LinearMap.mul' (ZMod 2) (ZMod 2)
      (TensorProduct.map (val a).ofConv (val (milnor (expo S))).ofConv (comulAlg (mono m))) := by
    rw [coeff_def, map_mul]; rfl
  rw [h0, ← hs, sem]
  clear h0 hs
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [sumOn_cons, map_add, map_add, ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq), sumOn_cons]
    congr 1
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
    change coeff (expo p.1) a * coeff (expo p.2) (milnor (expo S)) = _
    rw [coeff_milnor]
    have : expo p.2 = expo S ↔ p.2 = S := ⟨fun h ↦ by
      rw [← (hl p List.mem_cons_self).2, h, hS], fun h ↦ h ▸ rfl⟩
    by_cases h : p.2 = S <;> simp [this, h]

/-- The sum of `f` over `List.range n` is the sum over `Finset.range n`. -/
theorem sum_map_range (f : ℕ → ZMod 2) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- The contribution of one generator to a row. -/
theorem sumOn_terms {n : ℕ} {dg : Fin n → ℤ} {m : ℕ →₀ ℕ} {l : Places} (hl : GoodL l)
    (hs : sem l = comulAlg (mono m)) (z : free deg dg) (i : Fin n) (j : ℕ) (T : Places)
    (hT : ∀ q ∈ T, Good q.2) :
    sumOn (at' z) (T.flatMap fun q ↦ bif Nat.beq q.1 j then contract i q.2 l else []) =
      coeff m (z i * (T.map fun q ↦ if q.1 = j then milnor (expo q.2) else 0).sum) := by
  induction T with
  | nil => simp
  | cons q T ih =>
    rw [List.flatMap_cons, sumOn_append, ih fun p hp ↦ hT p (List.mem_cons_of_mem _ hp),
      List.map_cons, List.sum_cons, mul_add, map_add]
    congr 1
    by_cases h : q.1 = j
    · simp only [h, Nat.beq_refl, Bool.cond_true, ite_true]
      rw [sumOn_contract, coeff_mul_milnor hl hs _ (hT q List.mem_cons_self)]
      simp [at']
    · have h' : Nat.beq q.1 j = false := Bool.eq_false_iff.2 (by simpa using h)
      simp [h, h']

variable (c : ExtCertificate)

/-- The number of generators of `Cₛ`. -/
abbrev num (s : ℕ) : ℕ := (c.degs s).length

/-- The degree of a generator. -/
def dgr (s i : ℕ) : ℕ := (c.degs s).getD i 0

/-- The degrees of the generators, as a family. -/
def fam (s : ℕ) (i : Fin (c.num s)) : ℤ := c.dgr s i

/-! ### What the check says -/

/-- The places of a list of rows. -/
abbrev keys (L : List ((ℕ × ℕ) × Places)) : Places := L.map Prod.fst

/-- What is needed of the matrices at `Cₛ` in degree `t`: a contraction `h`, and for each row `r`
rows `L` of the next matrix at the places of `r` (as a sum modulo 2) which add up to zero
(`d d = 0`), and rows `L₀` of the matrix before, with `d H + H d = 1`. -/
def RowsAt (s t : ℕ) : Prop :=
  ∃ h : ℕ × ℕ → Places, ∀ r ∈ c.matrix s t, ∃ L L₀ : List ((ℕ × ℕ) × Places),
    (∀ x ∈ L, x ∈ c.matrix (s + 1) t) ∧ (∀ x ∈ L₀, x ∈ c.matrixOut s t) ∧
    (∀ f : ℕ × ℕ → ZMod 2, sumOn f r.2 = sumOn f (keys L)) ∧
    (∀ f : ℕ × ℕ → ZMod 2, sumOn f (L.flatMap Prod.snd) = 0) ∧
    ∀ f : ℕ × ℕ → ZMod 2, sumOn f (r.1 :: ((keys L).flatMap h ++ L₀.flatMap Prod.snd)) = 0

/-- The certificate describes a resolution. The degree does not drop along a differential, and it
rises for `s = 0`. -/
structure Valid : Prop where
  top_lt : c.top < 31
  degs_zero : c.degs 0 = [0]
  le_top : ∀ s i, i < c.num (s + 1) → c.dgr (s + 1) i ≤ c.top
  terms : ∀ s i, i < c.num (s + 1) → ∀ q ∈ c.terms s i, q.1 < c.num s ∧
    c.dgr s q.1 ≤ c.dgr (s + 1) i ∧ (s = 0 → c.dgr s q.1 < c.dgr (s + 1) i) ∧
      ∃ p ∈ table 4 (c.dgr (s + 1) i - c.dgr s q.1), p.1 = q.2
  rows : ∀ s, s < c.gens.length → ∀ t ≤ c.top, c.RowsAt s t

/-- Every term of a differential has positive degree. -/
def Minimal : Prop :=
  ∀ s i, i < c.num (s + 1) → ∀ q ∈ c.terms s i, c.dgr s q.1 < c.dgr (s + 1) i

/-- The modules `Cₛ` beyond the listed generators have no generators. -/
theorem num_eq_zero {s : ℕ} (hs : c.gens.length ≤ s) : c.num s = 0 := by
  simp [num, degs, List.getD_eq_getElem?_getD, List.getElem?_eq_none hs]

/-- A module `Cₛ` with a generator is among the listed ones. -/
theorem lt_length {s : ℕ} (j : Fin (c.num s)) : s < c.gens.length := by
  by_contra h
  exact (Fin.cast (c.num_eq_zero (not_lt.1 h)) j).elim0

/-- What `checkRow` checks: the places of the row have rows of their own, the row of `d d` cancels,
and the row of `d H + H d - 1` cancels. -/
theorem checkRow_spec {M₀ M₂ H₀ H₁ : List ((ℕ × ℕ) × Places)} {r : (ℕ × ℕ) × Places}
    (h : checkRow M₀ M₂ H₀ H₁ r = true) : (∀ p ∈ r.2, ∃ l, (p, l) ∈ M₂ ∧ look p M₂ = some l) ∧
      (reduce (subst M₂ r.2)).isEmpty = true ∧
        (reduce (r.1 :: (subst H₁ r.2 ++ subst M₀ (subst H₀ [r.1])))).isEmpty = true := by
  simp only [checkRow, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun p hp ↦ ?_, h.1.2, h.2⟩
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (h.1.1 p hp)
  exact ⟨l, mem_of_look hl, hl⟩

/-- The rows of a matrix at the places of a list. -/
def rowsOf (M : List ((ℕ × ℕ) × Places)) (l : Places) : List ((ℕ × ℕ) × Places) :=
  l.filterMap fun p ↦ (look p M).map fun x ↦ (p, x)

/-- The rows found by `rowsOf` are rows of the matrix. -/
theorem mem_of_mem_rowsOf {M : List ((ℕ × ℕ) × Places)} {l : Places} {x : (ℕ × ℕ) × Places}
    (hx : x ∈ rowsOf M l) : x ∈ M := by
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hp
  exact mem_of_look hy

/-- `subst` puts the rows found by `rowsOf` together. -/
theorem flatMap_rowsOf (M : List ((ℕ × ℕ) × Places)) (l : Places) :
    (rowsOf M l).flatMap Prod.snd = subst M l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [subst, List.flatMap_cons, ← subst, ← ih]
    cases h : look p M <;> simp [rowsOf, h]

/-- If every place has a row, `rowsOf` finds one for each. -/
theorem keys_rowsOf {M : List ((ℕ × ℕ) × Places)} {l : Places}
    (hl : ∀ p ∈ l, ∃ x, look p M = some x) : keys (rowsOf M l) = l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, hx⟩ := hl p List.mem_cons_self
    have := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
    simp_all [rowsOf, keys]

/-- `check` implies `Valid` and `Minimal`. -/
theorem valid_and_minimal_of_check (h : c.check = true) : c.Valid ∧ c.Minimal := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, checkAt,
    checkDegrees, List.any_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have lt {s i : ℕ} (hi : i < c.num (s + 1)) : s < c.gens.length := by
    by_contra hs
    rw [c.num_eq_zero (by omega)] at hi
    omega
  have hmin : c.Minimal := fun s i hi q hq ↦
    Nat.le_of_ble_eq_true ((h3 s (lt hi) i hi).2 q hq).1.2
  refine ⟨⟨by simpa using h1, h2, fun s i hi ↦ ?_, fun s i hi q hq ↦ ?_,
    fun s hs t ht ↦ ⟨fun q ↦ (look q (c.homotopy s t)).getD [], fun r hr ↦ ?_⟩⟩, hmin⟩
  · exact Nat.le_of_ble_eq_true (h3 s (lt hi) i hi).1
  · obtain ⟨⟨a, -⟩, p, hp, e⟩ := (h3 s (lt hi) i hi).2 q hq
    exact ⟨by simpa using a, (hmin s i hi q hq).le, fun _ ↦ hmin s i hi q hq, p, hp,
      by simpa using e⟩
  · obtain ⟨c1, c2, c3⟩ := checkRow_spec (h4 s hs t (by omega) r hr)
    have hk : keys (rowsOf (c.matrix (s + 1) t) r.2) = r.2 :=
      keys_rowsOf fun p hp ↦ (c1 p hp).imp fun _ h ↦ h.2
    refine ⟨rowsOf (c.matrix (s + 1) t) r.2,
      rowsOf (c.matrixOut s t) (subst (c.homotopyIn s t) [r.1]),
      fun x ↦ mem_of_mem_rowsOf, fun x ↦ mem_of_mem_rowsOf, fun f ↦ by rw [hk], fun f ↦ ?_,
      fun f ↦ ?_⟩
    · rw [flatMap_rowsOf]
      exact sumOn_eq_zero f c2
    · rw [hk, flatMap_rowsOf]
      exact sumOn_eq_zero f c3

variable {c} (hc : c.Valid)

include hc in
/-- A term `(j, T)` of `d eᵢ` is the number of a monomial whose degree is the difference of the
degrees of `eᵢ` and `e_j`. -/
theorem Valid.exists_term {s i : ℕ} (hi : i < c.num (s + 1)) {q : ℕ × ℕ} (hq : q ∈ c.terms s i) :
    Good q.2 ∧ ((Finsupp.weight wt (expo q.2) : ℕ) : ℤ) = (c.dgr (s + 1) i : ℤ) - c.dgr s q.1 := by
  obtain ⟨-, h2, -, p, hp, hpq⟩ := hc.terms s i hi q hq
  obtain ⟨m, hm, hw, hp1, -⟩ := table_spec 4 le_rfl _ p hp
  rw [← hpq, hp1, expo_code fun j hj ↦ (hm j hj).2]
  exact ⟨good_code fun j hj ↦ (hm j hj).2, by omega⟩

/-! ### The complex -/

/-- The value `d eᵢ`. -/
noncomputable def dgen (c : ExtCertificate) (s i : ℕ) : free deg (c.fam s) :=
  ofCoords fun j ↦ ((c.terms s i).map fun q ↦
    if q.1 = (j : ℕ) then milnor (expo q.2) else 0).sum

include hc in
/-- `d eᵢ` is homogeneous of the degree of `eᵢ`. -/
theorem Valid.dgen_mem {s : ℕ} (i : Fin (c.num (s + 1))) :
    c.dgen s i ∈ (free deg (c.fam s)).grading.piece (c.fam (s + 1) i) := by
  refine (mem_free_piece_iff deg (c.fam s) _ _).2 fun j ↦ ?_
  change ((c.terms s i).map _).sum ∈ _
  refine list_sum_mem fun a ha ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
  split_ifs with h
  · have := (hc.exists_term i.2 hq).2
    have e : c.fam (s + 1) i - c.fam s j = (Finsupp.weight wt (expo q.2) : ℕ) := by
      rw [this, h]; rfl
    rw [e]
    exact milnor_mem _
  · exact zero_mem _

/-- The differential. -/
noncomputable def Valid.diff (s : ℕ) : free deg (c.fam (s + 1)) ⟶ free deg (c.fam s) :=
  freeLift fun i ↦ ⟨c.dgen s i, hc.dgen_mem i⟩

/-- The coordinate `j` of `d z` is `∑ᵢ zᵢ · (d eᵢ)ⱼ`. -/
theorem Valid.diff_apply (s : ℕ) (z : free deg (c.fam (s + 1))) (j : Fin (c.num s)) :
    (hc.diff s).hom z j = ∑ i, z i * ((c.terms s i).map fun q ↦
      if q.1 = (j : ℕ) then milnor (expo q.2) else 0).sum := by
  rw [Valid.diff, freeLift_apply]
  let e : free deg (c.fam s) →ₗ[SteenrodAlgebra] SteenrodAlgebra :=
    DirectSum.component SteenrodAlgebra (Fin (c.num s)) (fun _ ↦ SteenrodAlgebra) j
  change e _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  rfl

include hc in
/-- The meaning of a row of the matrix. -/
theorem Valid.mem_matrix {s t : ℕ} {r : (ℕ × ℕ) × Places} (hr : r ∈ c.matrix s t) :
    ∃ (j : Fin (c.num s)) (m : ℕ →₀ ℕ), (∀ i, m i ≠ 0 → i < 4) ∧ r.1 = (↑j, code m) ∧
      Finsupp.weight wt m + c.dgr s j = t ∧
        ∀ z, ev z r.2 = coeff m ((hc.diff s).hom z j) := by
  simp only [matrix, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨j, hj, hr⟩ := hr
  by_cases ht : c.dgr s j ≤ t
  swap
  · have : Nat.ble ((c.degs s).getD j 0) t = false :=
      Bool.eq_false_iff.2 fun h ↦ ht (Nat.le_of_ble_eq_true h)
    rw [this] at hr
    exact absurd hr (List.not_mem_nil)
  have : Nat.ble ((c.degs s).getD j 0) t = true := Nat.ble_eq_true_of_le ht
  simp only [this, Bool.cond_true, List.mem_map] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  obtain ⟨m, hm, hw, hp1, hg, hs⟩ := table_spec 4 le_rfl _ p hp
  refine ⟨⟨j, hj⟩, m, fun i hi ↦ (hm i hi).2, by rw [hp1], ?_, fun z ↦ ?_⟩
  · change _ + c.dgr s j = t
    have : Finsupp.weight wt m = t - c.dgr s j := hw
    omega
  · rw [hc.diff_apply]
    refine Eq.trans ?_ (map_sum (coeff m) _ _).symm
    change sumOn _ (c.row s j p.2) = _
    rw [ExtCertificate.row, sumOn_flatMap, sum_map_range, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ ↦
      sumOn_terms hg hs z i j _ fun q hq ↦ (hc.exists_term i.2 hq).1

include hc in
/-- Every pair of a generator `e_j` and a monomial `ξ^m` of total degree `t ≤ top` has a row in the
matrix. -/
theorem Valid.exists_mem_matrix {s t : ℕ} (ht : t ≤ c.top) (j : Fin (c.num s)) {m : ℕ →₀ ℕ}
    (hm : Finsupp.weight wt m + c.dgr s j = t) :
    ∃ l, (((j : ℕ), code m), l) ∈ c.matrix s t := by
  have hlt := hc.top_lt
  obtain ⟨l, hl⟩ := exists_mem_table 4 le_rfl (t - c.dgr s j) m
    (fun i hi ↦ ⟨by omega, lt_four (by omega) hi⟩) (by omega)
  refine ⟨c.row s j l, ?_⟩
  simp only [matrix, List.mem_flatMap, List.mem_range]
  refine ⟨j, j.2, ?_⟩
  have : Nat.ble ((c.degs s).getD j 0) t = true :=
    Nat.ble_eq_true_of_le (by change c.dgr s j ≤ t; omega)
  simp only [this, Bool.cond_true, List.mem_map]
  exact ⟨_, hl, rfl⟩

/-! ### Exactness -/

/-- Two elements of a free module with the same values of all coordinates on all monomials are
equal. -/
theorem free_ext {n : ℕ} {dg : Fin n → ℤ} {x y : free deg dg}
    (h : ∀ j m, coeff m (x j) = coeff m (y j)) : x = y := DFinsupp.ext fun j ↦ ext_coeff (h j)

/-- The coefficients of an element of degree `t` outside this degree vanish. -/
theorem coeff_eq_zero {s : ℕ} {t : ℕ} {x : free deg (c.fam s)}
    (hx : x ∈ (free deg (c.fam s)).grading.piece t) (j : Fin (c.num s)) {m : ℕ →₀ ℕ}
    (hm : Finsupp.weight wt m + c.dgr s j ≠ t) : coeff m (x j) = 0 := by
  refine mem_deg.1 ((mem_free_piece_iff deg (c.fam s) _ _).1 hx j) m fun h ↦ hm ?_
  have : (Finsupp.weight wt m : ℤ) = t - c.dgr s j := h
  omega

include hc in
/-- **Exactness.** An element of `Cₛ` of degree `t ≤ top` on which the rows of the outgoing
differential vanish is a boundary. -/
theorem Valid.exact {s t : ℕ} (ht : t ≤ c.top) {x : free deg (c.fam s)}
    (hx : x ∈ (free deg (c.fam s)).grading.piece t) (h0 : ∀ r ∈ c.matrixOut s t, ev x r.2 = 0) :
    ∃ y, (hc.diff s).hom y = x := by
  rcases Nat.lt_or_ge s c.gens.length with hs | hs
  swap
  · exact ⟨0, free_ext fun j ↦ absurd (c.lt_length j) (not_lt.2 hs)⟩
  obtain ⟨H, hrows⟩ := hc.rows s hs t ht
  let w : Fin (c.num (s + 1)) → SteenrodAlgebra := fun k ↦
    ofCoeffs (fun m ↦ if Finsupp.weight wt m + c.dgr (s + 1) k = t then
      ev x (H ((k : ℕ), code m)) else 0) t fun m hm ↦
        ite_eq_right (by omega)
  have hwc (k : Fin (c.num (s + 1))) (m : ℕ →₀ ℕ) : coeff m (w k) =
      if Finsupp.weight wt m + c.dgr (s + 1) k = t then
        ev x (H ((k : ℕ), code m)) else 0 := coeff_ofCoeffs _ _ _ m
  have hw : (ofCoords w : free deg (c.fam (s + 1))) ∈
      (free deg (c.fam (s + 1))).grading.piece t := by
    refine (mem_free_piece_iff deg (c.fam (s + 1)) _ _).2 fun k ↦ mem_deg.2 fun m hm ↦ ?_
    refine (hwc k m).trans (ite_eq_right fun h ↦ hm ?_)
    change _ = (t : ℤ) - c.dgr (s + 1) k
    omega
  refine ⟨ofCoords w, free_ext fun j m ↦ ?_⟩
  by_cases hm : Finsupp.weight wt m + c.dgr s j = t
  swap
  · rw [coeff_eq_zero (map_mem (hc.diff s) hw) j hm, coeff_eq_zero hx j hm]
  obtain ⟨l, hl⟩ := hc.exists_mem_matrix ht j hm
  have h4 : ∀ i, m i ≠ 0 → i < 4 := fun i hi ↦ lt_four (by have := hc.top_lt; omega) hi
  obtain ⟨j', m', h4', e, -, hv⟩ := hc.mem_matrix hl
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain rfl : j = j' := Fin.ext e1
  obtain rfl : m = m' := by rw [← expo_code h4, ← expo_code h4']; exact congrArg expo e2
  rw [← hv]
  obtain ⟨L, L₀, c1, c0, c2, -, c3⟩ := hrows _ hl
  have key := c3 (at' x)
  rw [sumOn_cons, sumOn_append] at key
  have k1 : sumOn (at' x) (L₀.flatMap Prod.snd) = 0 := by
    rw [sumOn_flatMap]
    refine List.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    exact h0 r (c0 r hr)
  have k2 : at' x ((j : ℕ), code m) = coeff m (x j) := by simp [at', expo_code h4]
  have k3 : sumOn (at' x) ((keys L).flatMap H) =
      ev (ofCoords w : free deg (c.fam (s + 1))) l := by
    refine Eq.trans ?_ (c2 _).symm
    rw [sumOn_flatMap]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    obtain ⟨k, n, hn, e, hwt, -⟩ := hc.mem_matrix (c1 r hr)
    rw [e]
    have : at' (ofCoords w : free deg (c.fam (s + 1))) ((k : ℕ), code n) = coeff n (w k) := by
      simp [at', expo_code hn, ofCoords_apply]
    rw [this]
    exact ((hwc k n).trans (ite_eq_left hwt)).symm
  rw [k1, k2, k3, add_zero] at key
  have := charTwo (ZMod 2)
  exact (CharTwo.add_eq_zero.1 key).symm

include hc in
/-- **`d ∘ d = 0`.** The coordinates of `d (d eᵢ)` are sums of the matrix that cancel in pairs. -/
theorem Valid.diff_diff (s : ℕ) : hc.diff (s + 1) ≫ hc.diff s = 0 := by
  refine free_hom_ext fun i ↦ ?_
  have hi := i.2
  have hg := freeGenerator_mem_free_piece (𝒜 := deg) (d := c.fam (s + 2)) i
  set g : free deg (c.fam (s + 2)) := freeGenerator i with hgdef
  have hmem := map_mem (hc.diff s) (map_mem (hc.diff (s + 1)) hg)
  change (hc.diff s).hom ((hc.diff (s + 1)).hom g) = 0
  have ht : c.dgr (s + 2) i ≤ c.top := hc.le_top (s + 1) i hi
  refine free_ext fun j m ↦ ?_
  change _ = coeff m 0
  rw [map_zero]
  by_cases hm : Finsupp.weight wt m + c.dgr s j = c.dgr (s + 2) i
  swap
  · exact coeff_eq_zero hmem j hm
  have hs := c.lt_length j
  obtain ⟨l, hl⟩ := hc.exists_mem_matrix ht j hm
  have h4 : ∀ i, m i ≠ 0 → i < 4 := fun i hi ↦ lt_four (by have := hc.top_lt; omega) hi
  obtain ⟨j', m', h4', e, -, hv⟩ := hc.mem_matrix hl
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain rfl : j = j' := Fin.ext e1
  obtain rfl : m = m' := by rw [← expo_code h4, ← expo_code h4']; exact congrArg expo e2
  rw [← hv]
  obtain ⟨H, hrows⟩ := hc.rows s hs _ ht
  obtain ⟨L, -, c1, -, c2, c3, -⟩ := hrows _ hl
  refine Eq.trans (c2 _) (Eq.trans ?_ (c3 (at' g)))
  rw [sumOn_flatMap, sumOn, keys, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr ↦ ?_)
  obtain ⟨k, n, hn, e, -, hv'⟩ := hc.mem_matrix (c1 r hr)
  change at' _ r.1 = ev g r.2
  rw [hv' g, e]
  simp [at', expo_code hn]

/-! ### The differentials vanish into modules in one degree -/

include hc in
/-- Every map from `Cₛ` into a module concentrated in one degree is killed by the differential:
every term of `d eᵢ` comes from a generator of strictly lower degree (the resolution is minimal),
and a map into a module in one degree vanishes on the generators of all other degrees. -/
theorem Valid.diff_comp (hmin : c.Minimal) {Y : GradedModuleCat.{0} deg} {t : ℤ}
    (hY : ∀ q, q ≠ t → Y.grading.piece q = ⊥) (s : ℕ) (f : free deg (c.fam s) ⟶ Y) :
    hc.diff s ≫ f = 0 := by
  refine free_hom_ext fun i ↦ ?_
  have e : (hc.diff s).hom (freeGenerator i) = c.dgen s i := freeLift_generator _ i
  change f.hom ((hc.diff s).hom (freeGenerator i)) = 0
  rw [e, ← (freeHomEquiv Y).symm_apply_apply f, freeHomEquiv_symm_apply, freeLift_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hpos : c.dgen s i j ∈ ⨆ (p : ℤ) (_ : 0 < p), deg p := by
    refine list_sum_mem fun a ha ↦ ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    split_ifs with h
    · have h1 := (hc.exists_term i.2 hq).2
      have h2 := hmin s i i.2 q hq
      exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (by omega) (milnor_mem _))
    · exact zero_mem _
  have h := positive_smul_top_eq_bot_of_concentrated Y t hY
  exact (Submodule.mem_bot (ZMod 2)).1 (h ▸ Submodule.smul_mem_smul hpos Submodule.mem_top)

/-! ### The resolution -/

include hc in
/-- The generators of `C₀` have degree `0`. -/
theorem Valid.fam_zero (i : Fin (c.num 0)) : c.fam 0 i = 0 := by
  have h := i.2
  simp only [fam, dgr, num, hc.degs_zero] at h ⊢
  have : (i : ℕ) = 0 := by simpa using h
  simp [this]

/-- The augmentation `C₀ → 𝔽₂`. -/
noncomputable def Valid.augm : free deg (c.fam 0) ⟶ point :=
  freeLift fun i ↦ ⟨(1 : ZMod 2), by rw [hc.fam_zero, point_piece_zero]; trivial⟩

include hc in
/-- The augmentation takes `x` to the value of its coordinate on `ξ^0 = 1`. -/
theorem Valid.augm_apply (x : free deg (c.fam 0)) : hc.augm.hom x = ev x [(0, 1)] := by
  have h0 : 0 < c.num 0 := by simp [num, hc.degs_zero]
  have hu : ∀ i : Fin (c.num 0), i = ⟨0, h0⟩ := fun i ↦ Fin.ext (by
    have h := i.2
    simp only [num, hc.degs_zero] at h
    simpa using h)
  rw [Valid.augm, freeLift_apply, Finset.sum_eq_single ⟨0, h0⟩ (fun i _ h ↦ absurd (hu i) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  change aug (x ⟨0, h0⟩) • (1 : ZMod 2) = _
  rw [smul_eq_mul, mul_one, ev, sumOn_cons, sumOn_nil, add_zero, at', dite_eq_left h0, expo_one]
  rfl

include hc in
/-- The augmentation `C₀ → 𝔽₂` is surjective. -/
theorem Valid.augm_surjective : Function.Surjective hc.augm.hom := by
  intro x
  have h0 : 0 < c.num 0 := by simp [num, hc.degs_zero]
  refine ⟨algebraMap (ZMod 2) SteenrodAlgebra x • freeGenerator ⟨0, h0⟩, ?_⟩
  have e : hc.augm.hom (freeGenerator ⟨0, h0⟩) = (1 : ZMod 2) := freeLift_generator _ _
  rw [map_smul, e]
  change aug (algebraMap (ZMod 2) SteenrodAlgebra x) * (1 : ZMod 2) = x
  exact (congrArg (· * (1 : ZMod 2)) (aug.commutes x)).trans (mul_one (M := ZMod 2) x)

include hc in
/-- The augmentation vanishes on the boundaries: `ε ∘ d₀ = 0`. -/
theorem Valid.d_eps : hc.diff 0 ≫ hc.augm = 0 := by
  refine free_hom_ext fun i ↦ ?_
  change hc.augm.hom ((hc.diff 0).hom (freeGenerator i)) = 0
  rw [show (hc.diff 0).hom (freeGenerator i) = c.dgen 0 i from freeLift_generator _ i, Valid.augm,
    freeLift_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hker : c.dgen 0 i j ∈ LinearMap.ker (aug : SteenrodAlgebra →ₐ[ZMod 2] ZMod 2).toLinearMap := by
    change ((c.terms 0 i).map _).sum ∈ _
    refine list_sum_mem fun a ha ↦ ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    split_ifs with h
    · have h1 := (hc.exists_term i.2 hq).2
      have h2 := (hc.terms 0 i i.2 q hq).2.2.1 rfl
      refine LinearMap.mem_ker.2 ?_
      exact aug_eq_zero (p := (Finsupp.weight wt (expo q.2) : ℕ)) (by omega) (milnor_mem _)
    · exact zero_mem _
  change (c.dgen 0 i j : SteenrodAlgebra) • (show F2 from (1 : ZMod 2)) = 0
  rw [smul_F2, show aug (c.dgen 0 i j : SteenrodAlgebra) = 0 from hker, zero_smul]

/-- The free modules of the resolution vanish in negative degrees. -/
theorem eq_zero_of_neg {s : ℕ} {t : ℤ} (ht : t < 0) {x : free deg (c.fam s)}
    (hx : x ∈ (free deg (c.fam s)).grading.piece t) : x = 0 := by
  refine DFinsupp.ext fun j ↦ ?_
  have h := (mem_free_piece_iff deg (c.fam s) _ _).1 hx j
  rw [deg_eq_bot (by unfold fam; omega)] at h
  exact h

/-- **The resolution of `𝔽₂` that the certificate describes.** -/
noncomputable def Valid.resolution : TruncatedResolution deg point c.top where
  I s := Fin (c.num s)
  deg s := c.fam s
  d := hc.diff
  ε := hc.augm
  d_d := hc.diff_diff
  d_ε := hc.d_eps
  surjective_ε := hc.augm_surjective
  exact_ε t ht x hx h := by
    by_cases h0 : t < 0
    · exact ⟨0, by rw [map_zero, eq_zero_of_neg h0 hx]⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h0)
    refine hc.exact (by omega) hx fun r hr ↦ ?_
    by_cases hn : n = 0
    · subst hn
      obtain rfl : r = ((0, 1), [(0, 1)]) := by simpa [matrixOut] using hr
      exact (hc.augm_apply x).symm.trans h
    · simp [matrixOut, hn] at hr
  exact_d s t ht x hx h := by
    by_cases h0 : t < 0
    · exact ⟨0, by rw [map_zero, eq_zero_of_neg h0 hx]⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h0)
    refine hc.exact (by omega) hx fun r hr ↦ ?_
    obtain ⟨j, m, -, -, -, hv⟩ := hc.mem_matrix (s := s) hr
    rw [hv, h]
    exact map_zero _

end AtlasOfSpheres.ExtCertificate
