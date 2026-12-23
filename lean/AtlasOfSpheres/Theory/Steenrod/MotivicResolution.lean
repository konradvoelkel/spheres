import AtlasOfSpheres.Theory.Steenrod.SteenrodResolution
import AtlasOfSpheres.Theory.Steenrod.MotivicResolutionCheck
import AtlasOfSpheres.Theory.Steenrod.MotivicSteenrod

/-!
# A checked certificate gives a resolution over the motivic Steenrod algebra

If `c.check = true`, then the lists of `c` describe a complex of free modules over the motivic
Steenrod algebra that resolves `𝔽₂[τ]` in the degrees `≤ c.base.top`
(`ExtCertificateC.Valid.resolution`).

The proof is the classical one (`SteenrodResolution.lean`) with the powers of `τ` carried along. The
value of a free module element at a place `p = (i, a)` is the scaled coordinate `sc a (z i)`, and
the sum of the values over a list of places carries the factor `τ ^ pw p`, the weight of the place:
`evC z l = ∑ τ ^ pw p * sc p z`. With these factors a row of the matrix of `d` is the same list of
places as in the classical case (`Valid.mem_matrix`), the lists that cancel in pairs still cancel,
and a contraction that does not lower the weight of a place divides the sums by the power of `τ` it
needs (`Valid.exact`).

Differentials into a module in one degree need not vanish (a term `τ ^ e · e_j` of `d e_i` with
equal degrees is a unit times a power of `τ`), so only `d₀ ≫ ε = 0` is proved here, not the
hypothesis of `TruncatedResolution.extEquiv`.
-/

namespace AtlasOfSpheres

open DualSteenrod ExtCheck TauCeti TauCeti.GradedModuleCat CategoryTheory
open scoped TensorProduct DirectSum Polynomial

namespace MotivicSteenrod

open Classical in
/-- The coefficient of a product with a basis element, from the coproduct of the monomial. -/
theorem coeff_mul_mil {m : ℕ →₀ ℕ} {l : Places} (hl : GoodL l)
    (hs : sem l = comulAlg (mono m)) (a : MotivicSteenrod) {S : ℕ} (hS : Good S) :
    coeff m (a * mil (expo S)) =
      sumOn (fun p ↦ if p.2 = S then τ ^ mwt (expo S) * coeff (expo p.1) a else 0) l := by
  have h0 : coeff m (a * mil (expo S)) = LinearMap.mul' (ZMod 2) F2τ
      (TensorProduct.map (val a).ofConv (val (mil (expo S))).ofConv (comulAlg (mono m))) := by
    rw [coeff_def, map_mul]; rfl
  rw [h0, ← hs, sem]
  clear h0 hs
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [sumOn_cons, map_add, map_add, ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq), sumOn_cons]
    congr 1
    rw [TensorProduct.map_tmul, LinearMap.mul'_apply]
    change coeff (expo p.1) a * coeff (expo p.2) (mil (expo S)) = _
    rw [coeff_mil]
    have : expo p.2 = expo S ↔ p.2 = S := ⟨fun h ↦ by
      rw [← (hl p List.mem_cons_self).2, h, hS], fun h ↦ h ▸ rfl⟩
    by_cases h : p.2 = S
    · rw [ite_eq_left (this.2 h), ite_eq_left h, h]; ring
    · rw [ite_eq_right (mt this.1 h), ite_eq_right h]; ring

end MotivicSteenrod

namespace ExtCertificateC

open MotivicSteenrod

/-! ### Weights of codes -/

/-- `vpAux p f n` is the exponent of the prime `p` in `n`, capped at `f`. -/
theorem vpAux_eq {p : ℕ} (hp : p.Prime) (f : ℕ) : ∀ n, n ≠ 0 →
    vpAux p f n = min f (n.factorization p) := by
  induction f with
  | zero => intro n _; simp [vpAux]
  | succ f ih =>
    intro n hn
    by_cases h : p ∣ n
    · obtain ⟨q, rfl⟩ := h
      have hq : q ≠ 0 := by rintro rfl; simp at hn
      have e1 : p * q % p = 0 := Nat.mul_mod_right p q
      have e2 : p * q / p = q := Nat.mul_div_cancel_left q hp.pos
      have e3 : 0 < p * q := Nat.pos_of_ne_zero hn
      simp only [vpAux, e1, e2, e3, and_self, ite_true]
      rw [ih q hq, Nat.factorization_mul hp.ne_zero hq]
      simp [hp.factorization_self]
      omega
    · have e1 : ¬ (n % p = 0 ∧ 0 < n) := fun h' ↦ h (Nat.dvd_of_mod_eq_zero h'.1)
      simp only [vpAux, e1, ite_false]
      rw [Nat.factorization_eq_zero_of_not_dvd h]
      simp

/-- `vp p n` is the exponent of the prime `p` in `n ≠ 0`. -/
theorem vp_eq {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) : vp p n = n.factorization p := by
  rw [vp, vpAux_eq hp _ n hn]
  exact min_eq_right (Nat.factorization_lt p hn).le

/-- The motivic weight of a monomial in `ξ₁, …, ξ₄` is the sum of the weights of its four powers. -/
theorem mwt_eq_four {m : ℕ →₀ ℕ} (hm : ∀ i, m i ≠ 0 → i < 4) :
    mwt m = mwtAt 0 (m 0) + mwtAt 1 (m 1) + mwtAt 2 (m 2) + mwtAt 3 (m 3) := by
  have hs : m.support ⊆ Finset.range 4 := fun i hi ↦
    Finset.mem_range.2 (hm i (Finsupp.mem_support_iff.1 hi))
  rw [mwt_eq_sum m hs]
  simp [Finset.sum_range_succ, add_assoc]

/-- `wcode n` computes the motivic weight of the monomial with number `n`. -/
theorem wcode_eq_mwt {n : ℕ} (hn : Good n) : wcode n = mwt (expo n) := by
  have h0 : n ≠ 0 := hn.ne_zero
  have h4 : ∀ i, expo n i ≠ 0 → i < 4 := by
    intro i hi
    by_contra h
    apply hi
    simp only [expo, add_apply, Finsupp.single_apply]
    have : ¬ i = 0 := by omega
    have : ¬ i = 1 := by omega
    have : ¬ i = 2 := by omega
    have : ¬ i = 3 := by omega
    simp [*]
  rw [mwt_eq_four h4, wcode, vp_eq Nat.prime_two h0, vp_eq Nat.prime_three h0,
    vp_eq Nat.prime_five h0, vp_eq (p := 7) (by decide) h0]
  simp [expo]

/-- The weight computed from the number of a monomial in `ξ₁, …, ξ₄` is its motivic weight. -/
theorem wcode_code {m : ℕ →₀ ℕ} (hm : ∀ i, m i ≠ 0 → i < 4) : wcode (code m) = mwt m := by
  rw [wcode_eq_mwt (good_code hm), expo_code hm]

/-! ### Sums -/

/-- Sums over a list agree if the summands agree on the list. -/
theorem sumOn_congr {B : Type*} [AddCommGroup B] {f g : ℕ × ℕ → B} {l : Places}
    (h : ∀ p ∈ l, f p = g p) : sumOn f l = sumOn g l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [sumOn_cons, sumOn_cons, h p List.mem_cons_self,
      ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]

/-- Multiplying a sum over a list multiplies each summand. -/
theorem mul_sumOn {B : Type*} [CommRing B] (a : B) (f : ℕ × ℕ → B) (l : Places) :
    a * sumOn f l = sumOn (fun p ↦ a * f p) l := by
  induction l with
  | nil => simp
  | cons p l ih => rw [sumOn_cons, sumOn_cons, mul_add, ih]

/-- A common divisor of the summands divides the sum over a list. -/
theorem sumOn_dvd {B : Type*} [CommRing B] {f : ℕ × ℕ → B} {l : Places} {d : B}
    (h : ∀ p ∈ l, d ∣ f p) : d ∣ sumOn f l := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [sumOn_cons]
    exact dvd_add (h p List.mem_cons_self) (ih fun q hq ↦ h q (List.mem_cons_of_mem _ hq))

/-- The sum of `f` over `List.range n` is the sum over `Finset.range n`. -/
theorem sum_map_range' {B : Type*} [AddCommMonoid B] (f : ℕ → B) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-! ### Values in free modules -/

section Free

variable {n : ℕ} {dg : Fin n → ℤ}

/-- The scaled coordinate of an element of a free module at a place. -/
noncomputable def atC (z : free MotivicSteenrod.deg dg) (p : ℕ × ℕ) : F2τ :=
  if h : p.1 < n then sc (expo p.2) (z ⟨p.1, h⟩) else 0

/-- The element of a free module with given coordinates. -/
noncomputable def ofCoords (w : Fin n → MotivicSteenrod) : free MotivicSteenrod.deg dg :=
  (DFinsupp.equivFunOnFintype (ι := Fin n) (β := fun _ ↦ MotivicSteenrod)).symm w

/-- The coordinates of `ofCoords w` are `w`. -/
theorem ofCoords_apply (w : Fin n → MotivicSteenrod) (i : Fin n) :
    (ofCoords w : free MotivicSteenrod.deg dg) i = w i := rfl

/-- The value of a map out of a free module. -/
theorem freeLift_apply {M : GradedModuleCat.{0} MotivicSteenrod.deg}
    (x : ∀ i, M.grading.piece (dg i)) (z : free MotivicSteenrod.deg dg) :
    (freeLift x).hom z = ∑ i, z i • (x i : M) := by
  conv_lhs => rw [← DirectSum.sum_univ_of z]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact freeLift_lof x i (z i)

/-- Two elements of a free module with the same values of all coordinates on all monomials are
equal. -/
theorem free_ext {x y : free MotivicSteenrod.deg dg}
    (h : ∀ j m, coeff m (x j) = coeff m (y j)) : x = y := DFinsupp.ext fun j ↦ ext_coeff (h j)

end Free

variable (c : ExtCertificateC)

/-- The sum of the scaled coordinates over a list of places of `Cₛ`, with the factors
`τ ^ weight`. -/
noncomputable def evC (s : ℕ) {n : ℕ} {dg : Fin n → ℤ} (z : free MotivicSteenrod.deg dg)
    (l : Places) : F2τ :=
  sumOn (fun p ↦ τ ^ c.pw s p * atC z p) l

/-- `evC` turns concatenations of lists into sums. -/
theorem evC_append (s : ℕ) {n : ℕ} {dg : Fin n → ℤ} (z : free MotivicSteenrod.deg dg)
    (l l' : Places) : evC c s z (l ++ l') = evC c s z l + evC c s z l' := sumOn_append _ _ _

/-- The term of `evC` at the place of `ξ^m` on the generator `k` is `τ ^ gwt s k` times the value of
the coordinate on `ξ^m`. -/
theorem term_eq {n : ℕ} {dg : Fin n → ℤ} (z : free MotivicSteenrod.deg dg) (s : ℕ) (k : Fin n)
    {m : ℕ →₀ ℕ} (hm : ∀ i, m i ≠ 0 → i < 4) :
    τ ^ c.pw s ((k : ℕ), code m) * atC z ((k : ℕ), code m) = τ ^ c.gwt s k * coeff m (z k) := by
  simp only [atC, dite_eq_left k.2, expo_code hm, pw, wcode_code hm, pow_add, Fin.eta]
  rw [coeff_eq m]
  ring

/-- The exponent of `τ` in front of `milᵣ` in `d eᵢ`. -/
def eterm (c : ExtCertificateC) (s i : ℕ) (q : ℕ × ℕ) : ℕ :=
  c.gwt (s + 1) i - c.gwt s q.1 - wcode q.2

/-- The contribution of one generator to a row. -/
theorem sumOn_terms {n : ℕ} {dg : Fin n → ℤ} {m : ℕ →₀ ℕ} {l : Places} (hl : GoodL l)
    (hs : sem l = comulAlg (mono m)) (z : free MotivicSteenrod.deg dg) (i : Fin n) (s j : ℕ)
    (T : Places) (hT : ∀ q ∈ T, Good q.2 ∧ c.gwt s q.1 + wcode q.2 ≤ c.gwt (s + 1) i) :
    evC c (s + 1) z (T.flatMap fun q ↦ bif Nat.beq q.1 j then contract i q.2 l else []) =
      τ ^ c.gwt s j * coeff m (z i * (T.map fun q ↦
        if q.1 = j then τ ^ c.eterm s i q • mil (expo q.2) else 0).sum) := by
  induction T with
  | nil => simp [evC]
  | cons q T ih =>
    rw [List.flatMap_cons, evC_append, ih fun p hp ↦ hT p (List.mem_cons_of_mem _ hp),
      List.map_cons, List.sum_cons, mul_add, map_add, mul_add]
    congr 1
    by_cases h : q.1 = j
    · simp only [h, Nat.beq_refl, Bool.cond_true, ite_true]
      obtain ⟨hg, hw⟩ := hT q List.mem_cons_self
      rw [evC, ExtCertificate.sumOn_contract, mul_smul_comm, map_smul, smul_eq_mul,
        coeff_mul_mil hl hs _ hg, mul_sumOn, mul_sumOn]
      refine sumOn_congr fun p hp ↦ ?_
      by_cases hp2 : p.2 = q.2
      · simp only [hp2, ite_true]
        have h1 := wcode_eq_mwt (hl p hp).1
        have h2 := wcode_eq_mwt hg
        have e : c.gwt (s + 1) i = c.gwt s j + c.eterm s i q + wcode q.2 := by
          unfold eterm; subst h; omega
        simp only [atC, dite_eq_left i.2, pw, Fin.eta, e, h1, h2, pow_add]
        rw [coeff_eq (expo p.1)]
        ring
      · simp [hp2]
    · have h' : Nat.beq q.1 j = false := Bool.eq_false_iff.2 (by simpa using h)
      simp [h, h', evC]

/-! ### What the check says -/

/-- The places of a list of rows. -/
abbrev keys (L : List ((ℕ × ℕ) × Places)) : Places := L.map Prod.fst

/-- What is needed of the matrices at `Cₛ` in degree `t`: a contraction `h` that does not raise the
weight, and for each row `r` rows `L` of the next matrix at the places of `r` (as a sum modulo 2)
which add up to zero (`d d = 0`), and rows `L₀` of the matrix before, with `d H + H d = 1`. How `L`,
`L₀` and `h` are found does not matter. -/
def RowsAt (s t : ℕ) : Prop :=
  ∃ h : ℕ × ℕ → Places, (∀ q, ∀ p ∈ h q, c.pw (s + 1) q ≤ c.pw s p) ∧
    ∀ r ∈ c.base.matrix s t, ∃ L L₀ : List ((ℕ × ℕ) × Places),
      (∀ x ∈ L, x ∈ c.base.matrix (s + 1) t) ∧ (∀ x ∈ L₀, x ∈ c.base.matrixOut s t) ∧
      (∀ f : ℕ × ℕ → F2τ, sumOn f r.2 = sumOn f (keys L)) ∧
      (∀ f : ℕ × ℕ → F2τ, sumOn f (L.flatMap Prod.snd) = 0) ∧
      ∀ f : ℕ × ℕ → F2τ, sumOn f (r.1 :: ((keys L).flatMap h ++ L₀.flatMap Prod.snd)) = 0

/-- The content of `check`. -/
structure Valid : Prop where
  top_lt : c.base.top < 31
  degs_zero : c.base.degs 0 = [0]
  wts_zero : c.gwt 0 0 = 0
  le_top : ∀ s i, i < c.base.num (s + 1) → c.base.dgr (s + 1) i ≤ c.base.top
  terms : ∀ s i, i < c.base.num (s + 1) → ∀ q ∈ c.base.terms s i, q.1 < c.base.num s ∧
    c.base.dgr s q.1 ≤ c.base.dgr (s + 1) i ∧
    (s = 0 → c.base.dgr s q.1 < c.base.dgr (s + 1) i) ∧
    (∃ p ∈ table 4 (c.base.dgr (s + 1) i - c.base.dgr s q.1), p.1 = q.2) ∧
    c.gwt s q.1 + wcode q.2 ≤ c.gwt (s + 1) i
  rows : ∀ s, s < c.base.gens.length → ∀ t ≤ c.base.top, c.RowsAt s t

/-- The rows of a matrix at the places of a list. -/
def rowsOf (M : List ((ℕ × ℕ) × Places)) (l : Places) : List ((ℕ × ℕ) × Places) :=
  l.filterMap fun p ↦ (look p M).map fun x ↦ (p, x)

/-- The rows found by `rowsOf` are rows of the matrix. -/
theorem mem_of_mem_rowsOf {M : List ((ℕ × ℕ) × Places)} {l : Places} {x : (ℕ × ℕ) × Places}
    (hx : x ∈ rowsOf M l) : x ∈ M := by
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hp
  exact ExtCertificate.mem_of_look hy

/-- `subst` puts the rows found by `rowsOf` together. -/
theorem flatMap_rowsOf (M : List ((ℕ × ℕ) × Places)) (l : Places) :
    (rowsOf M l).flatMap Prod.snd = ExtCertificate.subst M l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [ExtCertificate.subst, List.flatMap_cons, ← ExtCertificate.subst, ← ih]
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

/-- `check` implies its content `Valid`. -/
theorem valid_of_check (h : c.check = true) : c.Valid := by
  unfold check at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  unfold checkTerms at h4
  unfold checkHomotopy at h5
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true, ExtCertificate.checkAt] at h4 h5 h6
  have lt {s i : ℕ} (hi : i < c.base.num (s + 1)) : s < c.base.gens.length := by
    by_contra hs
    rw [c.base.num_eq_zero (by omega)] at hi
    omega
  refine ⟨by simpa using h1, h2, (by unfold gwt; rw [h3]; rfl), fun s i hi ↦ ?_,
    fun s i hi q hq ↦ ?_,
    fun s hs t ht ↦ ⟨fun q ↦ (look q (c.base.homotopy s t)).getD [], fun q p hp ↦ ?_,
      fun r hr ↦ ?_⟩⟩
  · exact Nat.le_of_ble_eq_true (h4 s (lt hi) i hi).1
  · obtain ⟨⟨⟨⟨a, b⟩, c'⟩, ⟨p, hp, e⟩⟩, w⟩ := (h4 s (lt hi) i hi).2 q hq
    refine ⟨by simpa using a, Nat.le_of_ble_eq_true b, fun hs0 ↦ ?_, ⟨p, hp, by simpa using e⟩,
      Nat.le_of_ble_eq_true w⟩
    rcases c' with c' | c'
    · subst hs0; exact absurd c' (by simp)
    · simpa [ExtCertificate.dgr] using c'
  · cases hq : look q (c.base.homotopy s t) with
    | none => simp [hq] at hp
    | some l =>
      simp only [hq, Option.getD_some] at hp
      exact Nat.le_of_ble_eq_true
        (h5 s hs t (by omega) _ (ExtCertificate.mem_of_look hq) p hp)
  · obtain ⟨c1, c2, c3⟩ := ExtCertificate.checkRow_spec (h6 s hs t (by omega) r hr)
    have hk : keys (rowsOf (c.base.matrix (s + 1) t) r.2) = r.2 :=
      keys_rowsOf fun p hp ↦ (c1 p hp).imp fun _ h ↦ h.2
    refine ⟨rowsOf (c.base.matrix (s + 1) t) r.2,
      rowsOf (c.base.matrixOut s t) (ExtCertificate.subst (c.base.homotopyIn s t) [r.1]),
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
theorem Valid.exists_term {s i : ℕ} (hi : i < c.base.num (s + 1)) {q : ℕ × ℕ}
    (hq : q ∈ c.base.terms s i) : Good q.2 ∧
      ((Finsupp.weight wt (expo q.2) : ℕ) : ℤ) = (c.base.dgr (s + 1) i : ℤ) - c.base.dgr s q.1 := by
  obtain ⟨-, h2, -, ⟨p, hp, hpq⟩, -⟩ := hc.terms s i hi q hq
  obtain ⟨m, hm, hw, hp1, -⟩ := table_spec 4 le_rfl _ p hp
  rw [← hpq, hp1, expo_code fun j hj ↦ (hm j hj).2]
  exact ⟨good_code fun j hj ↦ (hm j hj).2, by omega⟩

/-! ### The complex -/

/-- The value `d eᵢ`. -/
noncomputable def dgen (c : ExtCertificateC) (s i : ℕ) : free MotivicSteenrod.deg (c.base.fam s) :=
  ofCoords fun j ↦ ((c.base.terms s i).map fun q ↦
    if q.1 = (j : ℕ) then τ ^ c.eterm s i q • mil (expo q.2) else 0).sum

include hc in
/-- `d eᵢ` is homogeneous of the degree of `eᵢ`. -/
theorem Valid.dgen_mem {s : ℕ} (i : Fin (c.base.num (s + 1))) :
    c.dgen s i ∈ (free MotivicSteenrod.deg (c.base.fam s)).grading.piece
      (c.base.fam (s + 1) i) := by
  refine (mem_free_piece_iff MotivicSteenrod.deg (c.base.fam s) _ _).2 fun j ↦ ?_
  change ((c.base.terms s i).map _).sum ∈ _
  refine list_sum_mem fun a ha ↦ ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
  split_ifs with h
  · have := (hc.exists_term i.2 hq).2
    have e : c.base.fam (s + 1) i - c.base.fam s j = (Finsupp.weight wt (expo q.2) : ℕ) := by
      rw [this, h]; rfl
    rw [e]
    exact Submodule.smul_mem _ _ (mil_mem _)
  · exact zero_mem _

/-- The differential. -/
noncomputable def Valid.diff (s : ℕ) :
    free MotivicSteenrod.deg (c.base.fam (s + 1)) ⟶ free MotivicSteenrod.deg (c.base.fam s) :=
  freeLift fun i ↦ ⟨c.dgen s i, hc.dgen_mem i⟩

/-- The coordinate `j` of `d z` is `∑ᵢ zᵢ · (d eᵢ)ⱼ`. -/
theorem Valid.diff_apply (s : ℕ) (z : free MotivicSteenrod.deg (c.base.fam (s + 1)))
    (j : Fin (c.base.num s)) :
    (hc.diff s).hom z j = ∑ i, z i * ((c.base.terms s i).map fun q ↦
      if q.1 = (j : ℕ) then τ ^ c.eterm s i q • mil (expo q.2) else 0).sum := by
  rw [Valid.diff, freeLift_apply]
  let e : free MotivicSteenrod.deg (c.base.fam s) →ₗ[MotivicSteenrod] MotivicSteenrod :=
    DirectSum.component MotivicSteenrod (Fin (c.base.num s)) (fun _ ↦ MotivicSteenrod) j
  change e _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  rfl

include hc in
/-- The meaning of a row of the matrix. -/
theorem Valid.mem_matrix {s t : ℕ} {r : (ℕ × ℕ) × Places} (hr : r ∈ c.base.matrix s t) :
    ∃ (j : Fin (c.base.num s)) (m : ℕ →₀ ℕ), (∀ i, m i ≠ 0 → i < 4) ∧ r.1 = (↑j, code m) ∧
      Finsupp.weight wt m + c.base.dgr s j = t ∧
        ∀ z, evC c (s + 1) z r.2 = τ ^ c.gwt s j * coeff m ((hc.diff s).hom z j) := by
  simp only [ExtCertificate.matrix, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨j, hj, hr⟩ := hr
  by_cases ht : c.base.dgr s j ≤ t
  swap
  · have : Nat.ble ((c.base.degs s).getD j 0) t = false :=
      Bool.eq_false_iff.2 fun h ↦ ht (Nat.le_of_ble_eq_true h)
    rw [this] at hr
    exact absurd hr (List.not_mem_nil)
  have : Nat.ble ((c.base.degs s).getD j 0) t = true := Nat.ble_eq_true_of_le ht
  simp only [this, Bool.cond_true, List.mem_map] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  obtain ⟨m, hm, hw, hp1, hg, hs⟩ := table_spec 4 le_rfl _ p hp
  refine ⟨⟨j, hj⟩, m, fun i hi ↦ (hm i hi).2, by rw [hp1], ?_, fun z ↦ ?_⟩
  · change _ + c.base.dgr s j = t
    have : Finsupp.weight wt m = t - c.base.dgr s j := hw
    omega
  · rw [hc.diff_apply]
    refine Eq.trans ?_ (congrArg (τ ^ c.gwt s j * ·) (map_sum (coeff m) _ _)).symm
    rw [Finset.mul_sum]
    change evC c (s + 1) z (c.base.row s j p.2) = _
    rw [ExtCertificate.row, evC, sumOn_flatMap, sum_map_range', Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact sumOn_terms c hg hs z i s j _ fun q hq ↦
      ⟨(hc.exists_term i.2 hq).1, (hc.terms s i i.2 q hq).2.2.2.2⟩

include hc in
/-- Every pair of a generator `e_j` and a monomial `ξ^m` of total degree `t ≤ top` has a row in the
matrix. -/
theorem Valid.exists_mem_matrix {s t : ℕ} (ht : t ≤ c.base.top) (j : Fin (c.base.num s))
    {m : ℕ →₀ ℕ} (hm : Finsupp.weight wt m + c.base.dgr s j = t) :
    ∃ l, (((j : ℕ), code m), l) ∈ c.base.matrix s t := by
  have hlt := hc.top_lt
  obtain ⟨l, hl⟩ := exists_mem_table 4 le_rfl (t - c.base.dgr s j) m
    (fun i hi ↦ ⟨by omega, lt_four (by omega) hi⟩) (by omega)
  refine ⟨c.base.row s j l, ?_⟩
  simp only [ExtCertificate.matrix, List.mem_flatMap, List.mem_range]
  refine ⟨j, j.2, ?_⟩
  have : Nat.ble ((c.base.degs s).getD j 0) t = true :=
    Nat.ble_eq_true_of_le (by change c.base.dgr s j ≤ t; omega)
  simp only [this, Bool.cond_true, List.mem_map]
  exact ⟨_, hl, rfl⟩

/-! ### Exactness -/

open Classical in
/-- `a / b`, when `b` divides `a`. -/
noncomputable def dq (a b : F2τ) : F2τ := if h : b ∣ a then h.choose else 0

/-- `dq a b` is the quotient `a / b` when `b` divides `a`. -/
theorem mul_dq {a b : F2τ} (h : b ∣ a) : b * dq a b = a := by
  rw [dq, dite_eq_left h]
  exact h.choose_spec.symm

/-- The coefficients of an element of degree `t` outside this degree vanish. -/
theorem coeff_eq_zero_of {s t : ℕ} {x : free MotivicSteenrod.deg (c.base.fam s)}
    (hx : x ∈ (free MotivicSteenrod.deg (c.base.fam s)).grading.piece t)
    (j : Fin (c.base.num s)) {m : ℕ →₀ ℕ}
    (hm : Finsupp.weight wt m + c.base.dgr s j ≠ t) : coeff m (x j) = 0 := by
  refine mem_deg.1 ((mem_free_piece_iff MotivicSteenrod.deg (c.base.fam s) _ _).1 hx j) m
    fun h ↦ hm ?_
  have : (Finsupp.weight wt m : ℤ) = t - c.base.dgr s j := h
  omega

/-- The values of the contraction are divisible by the power of `τ` of their place. -/
theorem dvd_evC {s : ℕ} {h : ℕ × ℕ → Places} (hh : ∀ q, ∀ p ∈ h q, c.pw (s + 1) q ≤ c.pw s p)
    {n : ℕ} {dg : Fin n → ℤ} (x : free MotivicSteenrod.deg dg) (p : ℕ × ℕ) :
    τ ^ c.pw (s + 1) p ∣ evC c s x (h p) :=
  sumOn_dvd fun q hq ↦ (pow_dvd_pow τ (hh p q hq)).mul_right _

include hc in
/-- **Exactness.** An element of `Cₛ` of degree `t ≤ top` on which the rows of the outgoing
differential vanish is a boundary. -/
theorem Valid.exact {s t : ℕ} (ht : t ≤ c.base.top)
    {x : free MotivicSteenrod.deg (c.base.fam s)}
    (hx : x ∈ (free MotivicSteenrod.deg (c.base.fam s)).grading.piece t)
    (h0 : ∀ r ∈ c.base.matrixOut s t, evC c s x r.2 = 0) :
    ∃ y, (hc.diff s).hom y = x := by
  classical
  rcases Nat.lt_or_ge s c.base.gens.length with hs | hs
  swap
  · exact ⟨0, free_ext fun j ↦ absurd (c.base.lt_length j) (not_lt.2 hs)⟩
  obtain ⟨H, hH, hrows⟩ := hc.rows s hs t ht
  let w : Fin (c.base.num (s + 1)) → MotivicSteenrod := fun k ↦
    ofSc (fun m ↦ if Finsupp.weight wt m + c.base.dgr (s + 1) k = t then
      dq (evC c s x (H ((k : ℕ), code m)))
        (τ ^ c.pw (s + 1) ((k : ℕ), code m)) else 0) t fun m hm ↦
        ite_eq_right_iff.2 fun h ↦ by omega
  have hwc (k : Fin (c.base.num (s + 1))) (m : ℕ →₀ ℕ) : sc m (w k) =
      if Finsupp.weight wt m + c.base.dgr (s + 1) k = t then
        dq (evC c s x (H ((k : ℕ), code m)))
          (τ ^ c.pw (s + 1) ((k : ℕ), code m)) else 0 := sc_ofSc _ _ _ m
  have hw : (ofCoords w : free MotivicSteenrod.deg (c.base.fam (s + 1))) ∈
      (free MotivicSteenrod.deg (c.base.fam (s + 1))).grading.piece t := by
    refine (mem_free_piece_iff MotivicSteenrod.deg (c.base.fam (s + 1)) _ _).2 fun k ↦
      mem_deg.2 fun m hm ↦ ?_
    change coeff m (w k) = 0
    rw [coeff_eq m (w k), hwc k m, ite_eq_right_iff.2 fun h ↦ absurd ?_ hm, mul_zero]
    change _ = (t : ℤ) - c.base.dgr (s + 1) k
    omega
  refine ⟨ofCoords w, free_ext fun j m ↦ ?_⟩
  by_cases hm : Finsupp.weight wt m + c.base.dgr s j = t
  swap
  · rw [coeff_eq_zero_of (map_mem (hc.diff s) hw) j hm, coeff_eq_zero_of hx j hm]
  obtain ⟨l, hl⟩ := hc.exists_mem_matrix ht j hm
  have h4 : ∀ i, m i ≠ 0 → i < 4 := fun i hi ↦ lt_four (by have := hc.top_lt; omega) hi
  obtain ⟨j', m', h4', e, -, hv⟩ := hc.mem_matrix hl
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain rfl : j = j' := Fin.ext e1
  obtain rfl : m = m' := by rw [← expo_code h4, ← expo_code h4']; exact congrArg expo e2
  refine mul_left_cancel₀ (τ_pow_ne_zero (c.gwt s j)) ?_
  rw [← hv]
  obtain ⟨L, L₀, c1, c0, c2, -, c3⟩ := hrows _ hl
  have key : τ ^ c.pw s ((j : ℕ), code m) * atC x ((j : ℕ), code m) +
      (evC c s x ((keys L).flatMap H) + evC c s x (L₀.flatMap Prod.snd)) = 0 := by
    have := c3 fun p ↦ τ ^ c.pw s p * atC x p
    rw [sumOn_cons, sumOn_append] at this
    exact this
  have k1 : evC c s x (L₀.flatMap Prod.snd) = 0 := by
    rw [evC, sumOn_flatMap]
    refine List.sum_eq_zero fun a ha ↦ ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    exact h0 r (c0 r hr)
  have k3 : evC c s x ((keys L).flatMap H) =
      evC c (s + 1) (ofCoords w : free MotivicSteenrod.deg (c.base.fam (s + 1))) l := by
    refine Eq.trans ?_ (c2 _).symm
    rw [evC, sumOn_flatMap]
    refine congrArg List.sum (List.map_congr_left fun p hp ↦ ?_)
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    obtain ⟨k, n, hn, e, hwt, -⟩ := hc.mem_matrix (c1 r hr)
    rw [e]
    change evC c s x (H ((k : ℕ), code n)) =
      τ ^ c.pw (s + 1) ((k : ℕ), code n) * atC _ ((k : ℕ), code n)
    rw [term_eq c _ (s + 1) k hn, ofCoords_apply, coeff_eq n (w k), hwc k n, ite_eq_left hwt]
    have : τ ^ c.gwt (s + 1) k * (τ ^ mwt n * dq (evC c s x (H ((k : ℕ), code n)))
        (τ ^ c.pw (s + 1) ((k : ℕ), code n))) = τ ^ c.pw (s + 1) ((k : ℕ), code n) *
          dq (evC c s x (H ((k : ℕ), code n))) (τ ^ c.pw (s + 1) ((k : ℕ), code n)) := by
      simp only [pw, wcode_code hn, pow_add]
      ring
    rw [this, mul_dq (dvd_evC hH x _)]
  rw [term_eq c x s j h4, k1, add_zero, k3] at key
  exact (CharTwo.add_eq_zero.1 key).symm

include hc in
/-- **`d ∘ d = 0`.** The coordinates of `d (d eᵢ)` are sums of the matrix that cancel in pairs. -/
theorem Valid.diff_diff (s : ℕ) : hc.diff (s + 1) ≫ hc.diff s = 0 := by
  refine free_hom_ext fun i ↦ ?_
  have hi := i.2
  have hg := freeGenerator_mem_free_piece (𝒜 := MotivicSteenrod.deg)
    (d := c.base.fam (s + 2)) i
  set g : free MotivicSteenrod.deg (c.base.fam (s + 2)) := freeGenerator i with hgdef
  have hmem := map_mem (hc.diff s) (map_mem (hc.diff (s + 1)) hg)
  change (hc.diff s).hom ((hc.diff (s + 1)).hom g) = 0
  have ht : c.base.dgr (s + 2) i ≤ c.base.top := hc.le_top (s + 1) i hi
  refine free_ext fun j m ↦ ?_
  change _ = coeff m 0
  rw [map_zero]
  by_cases hm : Finsupp.weight wt m + c.base.dgr s j = c.base.dgr (s + 2) i
  swap
  · exact coeff_eq_zero_of hmem j hm
  have hs := c.base.lt_length j
  obtain ⟨l, hl⟩ := hc.exists_mem_matrix ht j hm
  have h4 : ∀ i, m i ≠ 0 → i < 4 := fun i hi ↦ lt_four (by have := hc.top_lt; omega) hi
  obtain ⟨j', m', h4', e, -, hv⟩ := hc.mem_matrix hl
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  obtain rfl : j = j' := Fin.ext e1
  obtain rfl : m = m' := by rw [← expo_code h4, ← expo_code h4']; exact congrArg expo e2
  refine mul_left_cancel₀ (τ_pow_ne_zero (c.gwt s j)) ?_
  rw [← hv, mul_zero]
  obtain ⟨H, -, hrows⟩ := hc.rows s hs _ ht
  obtain ⟨L, -, c1, -, c2, c3, -⟩ := hrows _ hl
  refine Eq.trans (c2 _) (Eq.trans ?_ (c3 fun p ↦ τ ^ c.pw (s + 2) p * atC g p))
  rw [sumOn_flatMap, sumOn, keys, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun r hr ↦ ?_)
  obtain ⟨k, n, hn, e, -, hv'⟩ := hc.mem_matrix (c1 r hr)
  change τ ^ c.pw (s + 1) r.1 * atC _ r.1 = evC c (s + 2) g r.2
  rw [hv' g, e]
  exact term_eq c _ (s + 1) k hn

/-! ### The resolution -/

include hc in
/-- The generators of `C₀` have degree `0`. -/
theorem Valid.fam_zero (i : Fin (c.base.num 0)) : c.base.fam 0 i = 0 := by
  have h := i.2
  simp only [ExtCertificate.fam, ExtCertificate.dgr, ExtCertificate.num, hc.degs_zero] at h ⊢
  have : (i : ℕ) = 0 := by simpa using h
  simp [this]

/-- The augmentation `C₀ → 𝔽₂[τ]`. -/
noncomputable def Valid.augm : free MotivicSteenrod.deg (c.base.fam 0) ⟶ pointC :=
  freeLift fun i ↦ ⟨(1 : F2τ), by rw [hc.fam_zero, pointC_piece_zero]; trivial⟩

include hc in
/-- The augmentation takes `x` to the value of its coordinate on `ξ^0 = 1`. -/
theorem Valid.augm_apply (x : free MotivicSteenrod.deg (c.base.fam 0)) :
    hc.augm.hom x = evC c 0 x [(0, 1)] := by
  have h0 : 0 < c.base.num 0 := by simp [ExtCertificate.num, hc.degs_zero]
  have hu : ∀ i : Fin (c.base.num 0), i = ⟨0, h0⟩ := fun i ↦ Fin.ext (by
    have h := i.2
    simp only [ExtCertificate.num, hc.degs_zero] at h
    simpa using h)
  rw [Valid.augm, freeLift_apply, Finset.sum_eq_single ⟨0, h0⟩ (fun i _ h ↦ absurd (hu i) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hp : c.pw 0 (0, 1) = 0 := by
    change c.gwt 0 0 + wcode 1 = 0
    rw [hc.wts_zero]
    decide
  change aug (x ⟨0, h0⟩) • (1 : F2τ) = _
  rw [smul_eq_mul, mul_one, evC, sumOn_cons, sumOn_nil, add_zero, hp, pow_zero, one_mul]
  simp only [atC, dite_eq_left h0, expo_one]
  change coeff 0 _ = _
  rw [coeff_eq 0, mwt_zero, pow_zero, one_mul]

include hc in
/-- The augmentation `C₀ → 𝔽₂[τ]` is surjective. -/
theorem Valid.augm_surjective : Function.Surjective hc.augm.hom := by
  intro x
  have h0 : 0 < c.base.num 0 := by simp [ExtCertificate.num, hc.degs_zero]
  obtain ⟨y, hy⟩ : ∃ y : F2τ, (y : pointC.carrier) = x := ⟨x, rfl⟩
  refine ⟨algebraMap F2τ MotivicSteenrod y • freeGenerator ⟨0, h0⟩, ?_⟩
  have e : hc.augm.hom (freeGenerator ⟨0, h0⟩) = (1 : F2τ) := freeLift_generator _ _
  rw [map_smul, e, ← hy]
  change aug (algebraMap F2τ MotivicSteenrod y) * (1 : F2τ) = y
  rw [aug.commutes, mul_one]
  rfl

include hc in
/-- The augmentation vanishes on the boundaries: `ε ∘ d₀ = 0`. -/
theorem Valid.d_eps : hc.diff 0 ≫ hc.augm = 0 := by
  refine free_hom_ext fun i ↦ ?_
  change hc.augm.hom ((hc.diff 0).hom (freeGenerator i)) = 0
  rw [show (hc.diff 0).hom (freeGenerator i) = c.dgen 0 i from freeLift_generator _ i, Valid.augm,
    freeLift_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hker : c.dgen 0 i j ∈ LinearMap.ker (aug : MotivicSteenrod →ₐ[F2τ] F2τ).toLinearMap := by
    change ((c.base.terms 0 i).map _).sum ∈ _
    refine list_sum_mem fun a ha ↦ ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    split_ifs with h
    · have h1 := (hc.exists_term i.2 hq).2
      have h2 := (hc.terms 0 i i.2 q hq).2.2.1 rfl
      refine Submodule.smul_mem _ _ (LinearMap.mem_ker.2 ?_)
      exact aug_eq_zero (p := (Finsupp.weight wt (expo q.2) : ℕ)) (by omega) (mil_mem _)
    · exact zero_mem _
  change (c.dgen 0 i j : MotivicSteenrod) • (show Fτ from (1 : F2τ)) = 0
  rw [smul_Fτ, show aug (c.dgen 0 i j : MotivicSteenrod) = 0 from hker, zero_smul]

/-- The free modules of the resolution vanish in negative degrees. -/
theorem eq_zero_of_neg {s : ℕ} {t : ℤ} (ht : t < 0) {x : free MotivicSteenrod.deg (c.base.fam s)}
    (hx : x ∈ (free MotivicSteenrod.deg (c.base.fam s)).grading.piece t) : x = 0 := by
  refine DFinsupp.ext fun j ↦ ?_
  have h := (mem_free_piece_iff MotivicSteenrod.deg (c.base.fam s) _ _).1 hx j
  rw [deg_eq_bot (by unfold ExtCertificate.fam; omega)] at h
  exact h

/-- **The resolution of `𝔽₂[τ]` that the certificate describes.** -/
noncomputable def Valid.resolution : TruncatedResolution MotivicSteenrod.deg pointC c.base.top where
  I s := Fin (c.base.num s)
  deg s := c.base.fam s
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
      obtain rfl : r = ((0, 1), [(0, 1)]) := by simpa [ExtCertificate.matrixOut] using hr
      exact (hc.augm_apply x).symm.trans h
    · simp [ExtCertificate.matrixOut, hn] at hr
  exact_d s t ht x hx h := by
    by_cases h0 : t < 0
    · exact ⟨0, by rw [map_zero, eq_zero_of_neg h0 hx]⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 h0)
    refine hc.exact (by omega) hx fun r hr ↦ ?_
    obtain ⟨j, m, -, -, -, hv⟩ := hc.mem_matrix (s := s) hr
    rw [hv, h]
    simp

end ExtCertificateC

end AtlasOfSpheres
