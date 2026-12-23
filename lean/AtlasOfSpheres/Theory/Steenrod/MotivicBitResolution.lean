import AtlasOfSpheres.Theory.Steenrod.MotivicBitLemmas

/-!
# The fast check is sound

A certificate in numbers (`BitCertificate`) that passes `BitCertificate.check` describes a
resolution over the motivic Steenrod algebra: `BitCertificate.valid_of_check` gives the hypothesis
`Valid` of `MotivicResolution.lean` for the generators and differentials of the certificate
(`BitCertificate.toCert`).
-/

namespace AtlasOfSpheres

open ExtCheck DualSteenrod BitCheck ExtCertificateC
open ExtCertificate (keys)
open scoped TensorProduct

namespace BitCheck

section bridge

variable {B : Type*} [AddCommGroup B] [Module (ZMod 2) B]

/-- The linear map on `A_* ⊗ A_*` with given values on the pairs of monomials. -/
noncomputable def lam (F : ℕ × ℕ → B) : DualSteenrod ⊗[ZMod 2] DualSteenrod →ₗ[ZMod 2] B :=
  (monoBasis.tensorProduct monoBasis).constr (ZMod 2) fun x ↦ F (code x.1, code x.2)

theorem lam_tmul (F : ℕ × ℕ → B) {a b : ℕ} (ha : Good a) (hb : Good b) :
    lam F (φ a ⊗ₜ φ b) = F (a, b) := by
  rw [φ, φ, ← monoBasis_apply, ← monoBasis_apply, ← Module.Basis.tensorProduct_apply, lam, Module.Basis.constr_basis, ha, hb]

/-- Two ways to write a coproduct, by a list and by a number, give the same sums. -/
theorem sumOn_eq_bsum (F : ℕ × ℕ → B) {l : Places} (hl : GoodL l) {e : Exps} (he : edeg e ≤ 30)
    (hs : sem l = comulAlg (φ (ecode e))) :
    sumOn F l = bsum (fun b ↦ F (ecode (fac₁ (edeg e) b), ecode (fac₂ b))) (cop e) := by
  have h1 : lam F (sem l) = sumOn F l := by
    clear hs
    induction l with
    | nil => simp [sem]
    | cons p l ih =>
      have := ih fun q hq ↦ hl q (List.mem_cons_of_mem _ hq)
      rw [sem] at this ⊢
      rw [sumOn_cons, sumOn_cons, map_add, this,
        lam_tmul F (hl p List.mem_cons_self).1 (hl p List.mem_cons_self).2]
  rw [← h1, hs, ← (cop_spec he).2, bsum, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs
  · exact lam_tmul F (good_ecode _) (good_ecode _)
  · exact map_zero _

end bridge

theorem eqList_iff {l l' : List ℕ} (h : eqList l l' = true) : l = l' := by
  induction l generalizing l' with
  | nil => cases l' <;> simp_all [eqList]
  | cons a l ih =>
    cases l' with
    | nil => simp [eqList] at h
    | cons b l' =>
      simp only [eqList, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, ih h.2]

theorem nodup_of_distinct {l : List ℕ} (h : distinct l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    simp only [distinct, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨fun ha ↦ ?_, ih h.2⟩
    have := h.1 a ha
    simp at this

theorem codes_eq (k t : ℕ) : codes k t = (table k t).map Prod.fst := by
  induction k generalizing t with
  | zero => by_cases h : t = 0 <;> simp [codes, table, h, beq_false]
  | succ k ih => simp [codes, table, List.map_flatMap, ih, List.map_map, Function.comp_def]

end BitCheck

namespace BitCertificate

variable (c : BitCertificate)

/-- The terms of `d eᵢ`, collected from the generators at which they occur. -/
def termsOf (s i : ℕ) : Places :=
  (List.range (c.gen s).length).flatMap fun j ↦
    ((c.gn s j).2.2.filter fun q ↦ Nat.beq q.1 i).map fun q ↦ (j, ecode (exps q.2.1 q.2.2))

/-- The generators and differentials of the certificate, as in `ExtCertificateC`. The contraction
is left out there. -/
def toCert : ExtCertificateC where
  base :=
    { top := c.top
      gens := c.gens.map fun l ↦ l.map fun g ↦ g.1
      diff := (List.range c.gens.length).map fun s ↦
        (List.range (c.gen (s + 1)).length).map fun i ↦ c.termsOf s i
      contraction := [] }
  wts := c.gens.map fun l ↦ l.map fun g ↦ g.2.1

theorem getD_map' {α β : Type*} (f : α → β) (l : List α) (n : ℕ) (d : α) :
    (l.map f).getD n (f d) = f (l.getD n d) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[n]? <;> rfl

theorem getD_getElem {α : Type*} (l : List α) (d : α) {n : ℕ} (hn : n < l.length) :
    l.getD n d = l[n] := by simp [List.getD_eq_getElem?_getD, hn]

theorem degs_toCert (s : ℕ) : c.toCert.base.degs s = (c.gen s).map fun g ↦ g.1 :=
  getD_map' (fun l : List BitGenerator ↦ l.map fun g : BitGenerator ↦ g.1) c.gens s []

theorem num_toCert (s : ℕ) : c.toCert.base.num s = (c.gen s).length := by
  rw [ExtCertificate.num, degs_toCert, List.length_map]

theorem dgr_toCert (s j : ℕ) : c.toCert.base.dgr s j = (c.gn s j).1 := by
  rw [ExtCertificate.dgr, degs_toCert]
  exact getD_map' (fun g : BitGenerator ↦ g.1) (c.gen s) j (0, 0, [])

theorem gwt_toCert (s j : ℕ) : c.toCert.gwt s j = (c.gn s j).2.1 := by
  have h : c.toCert.wts.getD s [] = (c.gen s).map fun g ↦ g.2.1 :=
    getD_map' (fun l : List BitGenerator ↦ l.map fun g : BitGenerator ↦ g.2.1) c.gens s []
  rw [ExtCertificateC.gwt, h]
  exact getD_map' (fun g : BitGenerator ↦ g.2.1) (c.gen s) j (0, 0, [])

theorem terms_toCert {s i : ℕ} (hs : s < c.gens.length) (hi : i < (c.gen (s + 1)).length) :
    c.toCert.base.terms s i = c.termsOf s i := by
  simp [ExtCertificate.terms, toCert, List.getD_eq_getElem?_getD, hs, hi]

/-- The place with the number `k`, as in `ExtCertificateC`. -/
def key (s t k : ℕ) : ℕ × ℕ :=
  let p := (c.places s t).getD k (0, (0, 0, []), (0, 0, 0, 0))
  (p.1, ecode p.2.2)

/-- What the check says about one place. -/
structure PlaceAt (s t k j : ℕ) (e : Exps) : Prop where
  lt : j < (c.gen s).length
  le : (c.gn s j).1 ≤ t
  deg : edeg e = t - (c.gn s j).1
  key_eq : c.key s t k = (j, ecode e)
  chk : c.checkPlace s t k j (c.gn s j) e (field (get c.dims (s + 1) t) (get c.rows s t) k) = true

variable {c}

section

variable (h : c.check = true)

include h

theorem check_top : c.top ≤ 30 := by
  simp only [check, Bool.and_eq_true] at h
  have := h.1.1.1.1.1.1
  simp at this
  omega

theorem check_monos {u : ℕ} (hu : u ≤ c.top) :
    (c.monos.getD u []).map ecode = (table 4 u).map Prod.fst ∧
      ((c.monos.getD u []).map ecode).Nodup := by
  simp only [check, checkMonos, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := h.1.1.2 u (by omega)
  exact ⟨(eqList_iff this.1).trans (codes_eq 4 u), nodup_of_distinct this.2⟩

theorem check_term {s j : ℕ} (hs : s < c.gens.length) (hj : j < (c.gen s).length)
    {q : ℕ × ℕ × ℕ} (hq : q ∈ (c.gn s j).2.2) :
    q.1 < (c.gen (s + 1)).length ∧ (c.gn (s + 1) q.1).1 = (c.gn s j).1 + q.2.1 ∧
      (s = 0 → 0 < q.2.1) ∧ q.2.2 < 165 ∧ sdeg q.2.2 ≤ q.2.1 ∧
        (c.gn s j).2.1 + eweight (exps q.2.1 q.2.2) ≤ (c.gn (s + 1) q.1).2.1 := by
  simp only [check, checkTerms, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  have hg : c.gn s j ∈ c.gen s := by
    rw [gn, getD_getElem _ _ hj]; exact List.getElem_mem hj
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := (h.1.2 s hs _ hg).2 q hq
  refine ⟨by simpa using h1, by simpa using h2, fun h0 ↦ ?_, by simpa using h4,
    Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6⟩
  subst h0
  simpa using h3

theorem check_deg {s j : ℕ} (hj : j < (c.gen s).length) : (c.gn s j).1 ≤ c.top := by
  have hs : s < c.gens.length := by
    by_contra hs
    simp [gen, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hs)] at hj
  simp only [check, checkTerms, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hg : c.gn s j ∈ c.gen s := by
    rw [gn, getD_getElem _ _ hj]; exact List.getElem_mem hj
  exact Nat.le_of_ble_eq_true (h.1.2 s hs _ hg).1

theorem mem_places {s t : ℕ} (ht : t ≤ c.top) {p : ℕ × BitGenerator × Exps}
    (hp : p ∈ c.places s t) : p.1 < (c.gen s).length ∧ p.2.1 = c.gn s p.1 ∧ (c.gn s p.1).1 ≤ t ∧
      edeg p.2.2 = t - (c.gn s p.1).1 := by
  simp only [places, List.mem_flatMap, List.mem_range] at hp
  obtain ⟨j, hj, hp⟩ := hp
  by_cases hd : (c.gn s j).1 ≤ t
  swap
  · rw [placesOn, show Nat.ble (c.gn s j).1 t = false from
      Bool.eq_false_iff.2 fun h ↦ hd (Nat.le_of_ble_eq_true h)] at hp
    exact absurd hp List.not_mem_nil
  rw [placesOn, Nat.ble_eq_true_of_le hd, Bool.cond_true, List.mem_map] at hp
  obtain ⟨e, he, rfl⟩ := hp
  refine ⟨hj, rfl, hd, ?_⟩
  have h1 := List.mem_map_of_mem (f := ecode) he
  rw [(check_monos h (u := t - (c.gn s j).1) (by omega)).1] at h1
  obtain ⟨x, hx, hx1⟩ := List.mem_map.1 h1
  obtain ⟨m, hm, hw, hc, -⟩ := table_spec 4 le_rfl _ x hx
  rw [← hw, ← expo_code fun i hi ↦ (hm i hi).2, ← hc, hx1, expo_ecode, weight_efun]

theorem dims_eq {s t : ℕ} (hs : s ≤ c.gens.length + 1) (ht : t ≤ c.top) :
    (c.places s t).length = get c.dims s t := by
  simp only [check, checkAt, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  simpa using (h.2 s (by omega) t (by omega)).1

theorem placeAt {s t k : ℕ} (hs : s ≤ c.gens.length + 1) (ht : t ≤ c.top)
    (hk : k < get c.dims s t) : ∃ j e, c.PlaceAt s t k j e := by
  have hk' : k < (c.places s t).length := by rwa [dims_eq h hs ht]
  obtain ⟨h1, h2, h3, h4⟩ := mem_places h ht (List.getElem_mem hk')
  refine ⟨_, _, h1, h3, h4, by rw [key, getD_getElem _ _ hk'], ?_⟩
  simp only [check, checkAt, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have := allFrom_spec _ _ (h.2 s (by omega) t (by omega)).2 k hk'
  rw [Nat.zero_add] at this
  rw [← h2]
  exact this

theorem key_inj {s t k k' : ℕ} (hs : s ≤ c.gens.length + 1) (ht : t ≤ c.top)
    (hk : k < get c.dims s t) (hk' : k' < get c.dims s t) (e : c.key s t k = c.key s t k') :
    k = k' := by
  have hn : ((c.places s t).map fun p ↦ (p.1, ecode p.2.2)).Nodup := by
    rw [places, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun j _ ↦ ?_, List.Nodup.pairwise_of_forall_ne List.nodup_range fun j _ j' _ hne ↦ ?_⟩
    · rw [placesOn]
      cases hd : Nat.ble (c.gn s j).1 t with
      | false => simp
      | true =>
        have := (check_monos h (u := t - (c.gn s j).1) (by omega)).2
        have h2 := this.map (f := fun x ↦ (j, x)) fun a b hab ↦ (Prod.ext_iff.1 hab).2
        rw [List.map_map] at h2
        rw [Bool.cond_true, List.map_map]
        exact h2
    · intro x hx hx'
      have key (j : ℕ) (hx : x ∈ (placesOn c t j (c.gn s j)).map fun p ↦ (p.1, ecode p.2.2)) :
          x.1 = j := by
        rw [placesOn] at hx
        cases hd : Nat.ble (c.gn s j).1 t <;> simp [hd] at hx
        obtain ⟨_, _, _, _, _, rfl⟩ := hx
        rfl
      exact hne ((key j hx).symm.trans (key j' hx'))
  rw [← dims_eq h hs ht] at hk hk'
  refine (List.Nodup.getElem_inj_iff hn (hi := by simpa using hk) (hj := by simpa using hk')).1 ?_
  simpa [key, List.getD_eq_getElem?_getD, hk, hk'] using e

/-- The rows of the matrices of `toCert` and the numbers of the places. -/
theorem mem_matrix {s t : ℕ} (hs : s ≤ c.gens.length + 1) (ht : t ≤ c.top)
    {r : (ℕ × ℕ) × Places} (hr : r ∈ c.toCert.base.matrix s t) :
    ∃ k j e l, k < get c.dims s t ∧ c.PlaceAt s t k j e ∧ r = ((j, ecode e), c.toCert.base.row s j l) ∧
      GoodL l ∧ sem l = comulAlg (φ (ecode e)) := by
  simp only [ExtCertificate.matrix, List.mem_flatMap, List.mem_range] at hr
  obtain ⟨j, hj, hr⟩ := hr
  change j < c.toCert.base.num s at hj
  change r ∈ bif Nat.ble (c.toCert.base.dgr s j) t then
    (table 4 (t - c.toCert.base.dgr s j)).map _ else [] at hr
  rw [num_toCert] at hj
  rw [dgr_toCert] at hr
  by_cases hd : (c.gn s j).1 ≤ t
  swap
  · rw [show Nat.ble (c.gn s j).1 t = false from
      Bool.eq_false_iff.2 fun h ↦ hd (Nat.le_of_ble_eq_true h)] at hr
    exact absurd hr List.not_mem_nil
  rw [Nat.ble_eq_true_of_le hd, Bool.cond_true, List.mem_map] at hr
  obtain ⟨p, hp, rfl⟩ := hr
  have h1 := List.mem_map_of_mem (f := Prod.fst) hp
  rw [← (check_monos h (u := t - (c.gn s j).1) (by omega)).1] at h1
  obtain ⟨e, he, he1⟩ := List.mem_map.1 h1
  obtain ⟨m, hm, hw, hc, hg, hsem⟩ := table_spec 4 le_rfl _ p hp
  have hmem : (j, c.gn s j, e) ∈ c.places s t := by
    simp only [places, List.mem_flatMap, List.mem_range]
    refine ⟨j, hj, ?_⟩
    rw [placesOn, Nat.ble_eq_true_of_le hd, Bool.cond_true]
    exact List.mem_map_of_mem (f := fun e ↦ (j, c.gn s j, e)) he
  obtain ⟨k, hk, hk1⟩ := List.getElem_of_mem hmem
  have hk' : k < get c.dims s t := by rwa [← dims_eq h hs ht]
  obtain ⟨j', e', hP⟩ := placeAt h hs ht hk'
  have hkey : c.key s t k = (j, ecode e) := by rw [key, getD_getElem _ _ hk, hk1]
  obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 (hP.key_eq.symm.trans hkey)
  obtain rfl := ecode_injective h2
  refine ⟨k, _, _, p.2, hk', hP, by rw [he1], hg, ?_⟩
  rw [hsem, φ, he1, hc, expo_code fun i hi ↦ (hm i hi).2]

theorem exists_row {s t k : ℕ} (hs : s ≤ c.gens.length + 1) (ht : t ≤ c.top)
    (hk : k < get c.dims s t) :
    ∃ l, (c.key s t k, l) ∈ c.toCert.base.matrix s t := by
  obtain ⟨j, e, hP⟩ := placeAt h hs ht hk
  have htop := check_top h
  have hle := hP.le
  obtain ⟨l, hl⟩ := exists_mem_table 4 le_rfl (t - (c.gn s j).1) (efun e)
    (fun i hi ↦ ⟨by omega, efun_ne hi⟩) (by rw [weight_efun, hP.deg])
  refine ⟨c.toCert.base.row s j l, ?_⟩
  simp only [ExtCertificate.matrix, List.mem_flatMap, List.mem_range]
  refine ⟨j, by change j < c.toCert.base.num s; rw [num_toCert]; exact hP.lt, ?_⟩
  change _ ∈ bif Nat.ble (c.toCert.base.dgr s j) t then
    (table 4 (t - c.toCert.base.dgr s j)).map _ else []
  rw [dgr_toCert, Nat.ble_eq_true_of_le hle, Bool.cond_true, List.mem_map]
  exact ⟨_, hl, by rw [hP.key_eq, code_efun]⟩

/-! ### Rows -/

omit h in
/-- The sum over the bits of `dense`. -/
theorem bsum_dense {B : Type*} [AddCommGroup B] [Module (ZMod 2) B] (g : ℕ → B) (X : ℕ)
    (l : List (ℕ × ℕ × ℕ)) : bsum g (dense X l) =
      (l.map fun q ↦ bsum (fun b ↦ g (b + 165 * q.1)) (field 165 X (q.2.1 + 31 * q.2.2))).sum := by
  induction l with
  | nil => simp [dense]
  | cons q l ih => rw [dense, bsum_xor, ih, bsum_shiftLeft, List.map_cons, List.sum_cons]

omit h in
/-- The sum over a row, collected by generators. -/
theorem sumOn_row {B : Type*} [AddCommGroup B] (f : ℕ × ℕ → B) {s j : ℕ}
    (hs : s < c.gens.length) (hj : j < (c.gen s).length)
    (hi : ∀ q ∈ (c.gn s j).2.2, q.1 < (c.gen (s + 1)).length) (l : Places) :
    sumOn f (c.toCert.base.row s j l) = ((c.gn s j).2.2.map fun q ↦
      sumOn f (contract q.1 (ecode (exps q.2.1 q.2.2)) l)).sum := by
  change sumOn f ((List.range (c.toCert.base.num (s + 1))).flatMap _) = _
  rw [num_toCert, sumOn_flatMap]
  have e1 (i : ℕ) (hi' : i ∈ List.range (c.gen (s + 1)).length) :
      sumOn f ((c.toCert.base.terms s i).flatMap fun q ↦
        bif Nat.beq q.1 j then contract i q.2 l else []) =
      ((c.gn s j).2.2.map fun q ↦ if q.1 = i then
        sumOn f (contract q.1 (ecode (exps q.2.1 q.2.2)) l) else 0).sum := by
    rw [terms_toCert c hs (List.mem_range.1 hi'), termsOf, List.flatMap_assoc, sumOn_flatMap,
      sum_map_range', Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj)]
    · induction (c.gn s j).2.2 with
      | nil => rfl
      | cons q T ih =>
        by_cases hq : q.1 = i
        · subst hq
          simp_all
        · simp_all
    · intro j' _ hne
      rw [sumOn_flatMap]
      refine List.sum_eq_zero fun a ha ↦ ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      obtain ⟨q', -, rfl⟩ := List.mem_map.1 hq
      have : Nat.beq j' j = false := Bool.eq_false_iff.2 (by simpa using hne)
      simp [this]
  rw [List.map_congr_left e1]
  clear e1
  revert hi
  induction (c.gn s j).2.2 with
  | nil => simp
  | cons q T ih =>
    intro hi
    simp only [List.map_cons, List.sum_cons]
    rw [List.sum_map_add, ih fun p hp ↦ hi p (List.mem_cons_of_mem _ hp), sum_map_range',
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.2 (hi q List.mem_cons_self))]

/-- **The rows of the certificate are the rows of the differentials.** -/
theorem sumOn_matrix {B : Type*} [AddCommGroup B] [Module (ZMod 2) B] (f : ℕ × ℕ → B) {s t k : ℕ}
    (hs : s ≤ c.gens.length) (ht : t ≤ c.top) (hk : k < get c.dims s t) {l : Places}
    (hr : (c.key s t k, l) ∈ c.toCert.base.matrix s t) :
    sumOn f l = bsum (fun b ↦ f (c.key (s + 1) t b))
      (field (get c.dims (s + 1) t) (get c.rows s t) k) := by
  have htop := check_top h
  obtain ⟨k', j, e, l₀, hk', hP, hrow, hg, hsem⟩ := mem_matrix h (by omega) ht hr
  obtain ⟨hkey, rfl⟩ := Prod.ext_iff.1 hrow
  obtain rfl := key_inj h (by omega) ht hk hk' (hkey.trans hP.key_eq.symm)
  have hs' : s < c.gens.length := by
    by_contra hs'
    have := hP.lt
    simp [gen, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hs')] at this
  have hT (q) (hq : q ∈ (c.gn s j).2.2) := check_term h hs' hP.lt hq
  have he : edeg e ≤ 30 := by have := hP.deg; omega
  -- the function on numbers `165 i + slot`
  let g : ℕ → B := fun x ↦ f (x / 165, ecode (exps (t - (c.gn (s + 1) (x / 165)).1) (x % 165)))
  have hchk := hP.chk
  simp only [checkPlace, Bool.and_eq_true] at hchk
  have h1 := bsum_slotsZero g _ _ _ hchk.1.1.2
  have h2 : bsum (fun b ↦ g (field 16 (get c.slots (s + 1) t) b))
      (field (get c.dims (s + 1) t) (get c.rows s t) k) =
      bsum (fun b ↦ f (c.key (s + 1) t b)) (field (get c.dims (s + 1) t) (get c.rows s t) k) := by
    refine bsum_congr fun b hb ↦ ?_
    obtain ⟨i, e', hQ⟩ := placeAt h (s := s + 1) (by omega) ht (lt_of_testBit_field hb)
    have hq := hQ.chk
    simp only [checkPlace, Bool.and_eq_true] at hq
    have hq1 : field 16 (get c.slots (s + 1) t) b = 165 * i + slot e' := by
      simpa using hq.1.1.1.1
    have he' : edeg e' ≤ 30 := by have := hQ.deg; omega
    have := slot_lt he'
    simp only [g]
    rw [hq1, show (165 * i + slot e') / 165 = i by omega,
      show (165 * i + slot e') % 165 = slot e' by omega, ← hQ.deg, exps_slot he', hQ.key_eq]
  rw [← h2]
  refine Eq.trans ?_ (eq_neg_of_add_eq_zero_left h1 |>.trans
    (neg_eq_of_add_eq_zero_left (add_self_zero _)))
  rw [sumOn_row f hs' hP.lt fun q hq ↦ (hT q hq).1, bsum_dense]
  refine congrArg List.sum (List.map_congr_left fun q hq ↦ ?_)
  obtain ⟨i, v, p⟩ := q
  obtain ⟨hi, hd, -, hp, hv, -⟩ := hT _ hq
  simp only at hi hd hp hv ⊢
  have hv30 : v ≤ 30 := by have := check_deg h hi; omega
  rw [ExtCertificate.sumOn_contract, sumOn_eq_bsum _ hg he hsem, bsum_field]
  refine bsum_congr fun b hb ↦ ?_
  obtain ⟨o1, o2, o3⟩ := (cop_spec he).1 b hb
  have hiff : ecode (fac₂ b) = ecode (exps v p) ↔
      165 * (v + 31 * p) ≤ b ∧ b < 165 * (v + 31 * p) + 165 := by
    constructor
    · intro hh
      obtain ⟨a1, a2⟩ := exps_inj o3 hv (ecode_injective hh)
      unfold vd at a1
      omega
    · intro hh
      have a1 : vd b = v := by unfold vd; omega
      have a2 : b / 5115 = p := by omega
      rw [fac₂, a1, a2]
  by_cases hb2 : ecode (fac₂ b) = ecode (exps v p)
  · obtain ⟨a1, a2⟩ := exps_inj o3 hv (ecode_injective hb2)
    have a3 := hiff.1 hb2
    simp only [hb2, ite_true, a3, and_self, g]
    have a4 : (b - 165 * (v + 31 * p) + 165 * i) / 165 = i := by omega
    have a5 : (b - 165 * (v + 31 * p) + 165 * i) % 165 = b % 165 := by omega
    rw [a4, a5, hd, fac₁, a1, hP.deg, Nat.sub_sub]
  · simp only [hb2, ite_false]
    rw [ite_eq_right (mt hiff.2 hb2)]

/-! ### The contraction -/

open Classical in
/-- The contraction of the certificate. -/
noncomputable def htp (c : BitCertificate) (s t : ℕ) (q : ℕ × ℕ) : Places :=
  if hq : ∃ b < get c.dims (s + 1) t, c.key (s + 1) t b = q then
    (bits (field (get c.dims s t) (get c.contr s t) hq.choose)).map (c.key s t) else []

theorem htp_key {s t b : ℕ} (hs : s ≤ c.gens.length) (ht : t ≤ c.top)
    (hb : b < get c.dims (s + 1) t) : htp c s t (c.key (s + 1) t b) =
      (bits (field (get c.dims s t) (get c.contr s t) b)).map (c.key s t) := by
  have hq : ∃ b' < get c.dims (s + 1) t, c.key (s + 1) t b' = c.key (s + 1) t b := ⟨b, hb, rfl⟩
  rw [htp, dite_eq_left hq,
    key_inj h (by omega) ht hq.choose_spec.1 hb hq.choose_spec.2]

theorem pw_key {s t k : ℕ} (hs : s ≤ c.gens.length + 1) (ht : t ≤ c.top)
    (hk : k < get c.dims s t) : c.toCert.pw s (c.key s t k) = field 8 (get c.weights s t) k := by
  obtain ⟨j, e, hP⟩ := placeAt h hs ht hk
  have hq := hP.chk
  simp only [checkPlace, Bool.and_eq_true] at hq
  have : field 8 (get c.weights s t) k = (c.gn s j).2.1 + eweight e := by simpa using hq.1.1.1.2
  rw [this, hP.key_eq, pw, gwt_toCert, wcode_ecode]

omit h in
theorem sumOn_bits {B : Type*} [AddCommGroup B] (f : ℕ × ℕ → B) (g : ℕ → Places) (m : ℕ) :
    sumOn f ((bits m).flatMap g) = bsum (fun b ↦ sumOn f (g b)) m := by
  rw [sumOn_flatMap, sum_bits]

omit h in
theorem sumOn_map_bits {B : Type*} [AddCommGroup B] (f : ℕ × ℕ → B) (g : ℕ → ℕ × ℕ) (m : ℕ) :
    sumOn f ((bits m).map g) = bsum (fun b ↦ f (g b)) m := by
  rw [sumOn, List.map_map, ← sum_bits]
  rfl

theorem rowsAt {s t : ℕ} (hs : s < c.gens.length) (ht : t ≤ c.top) : c.toCert.RowsAt s t := by
  refine ⟨htp c s t, fun q p hp ↦ ?_, fun r hr ↦ ?_⟩
  · by_cases hq : ∃ b < get c.dims (s + 1) t, c.key (s + 1) t b = q
    swap
    · rw [htp, dite_eq_right hq] at hp
      exact absurd hp List.not_mem_nil
    obtain ⟨b, hb, rfl⟩ := hq
    rw [htp_key h hs.le ht hb, List.mem_map] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    have ha' := mem_bits.1 ha
    obtain ⟨j, e, hP⟩ := placeAt h (s := s + 1) (by omega) ht hb
    have hq := hP.chk
    simp only [checkPlace, Bool.and_eq_true] at hq
    have h1 := le_of_weightsGe _ _ hq.2.1 ha'
    rw [pw_key h (s := s) (by omega) ht (lt_of_testBit_field ha'), hP.key_eq, pw, gwt_toCert,
      wcode_ecode]
    exact h1
  obtain ⟨k, j, e, l, hk, hP, rfl, -, -⟩ := mem_matrix h (by omega) ht hr
  rw [← hP.key_eq] at hr
  set m := field (get c.dims (s + 1) t) (get c.rows s t) k with hm
  have hbit (b : ℕ) (hb : m.testBit b = true) : b < get c.dims (s + 1) t := lt_of_testBit_field hb
  choose! R hR using fun b ↦ exists_row h (s := s + 1) (t := t) (k := b) (by omega) ht
  choose! R' hR' using fun b ↦ exists_row h (s := s) (t := t) (k := b) (by omega) ht
  have hchk := hP.chk
  rw [← hm] at hchk
  simp only [checkPlace, Bool.and_eq_true] at hchk
  -- the part `H d` of the last sum
  have hHd (f : ℕ × ℕ → F2τ) : sumOn f ((keys ((bits m).map fun b ↦
      (c.key (s + 1) t b, R b))).flatMap (htp c s t)) = bsum (fun b ↦
        bsum (fun a ↦ f (c.key s t a)) (field (get c.dims s t) (get c.contr s t) b)) m := by
    rw [keys, List.map_map, List.flatMap_map, sumOn_bits]
    refine bsum_congr fun b hb ↦ ?_
    change sumOn f (htp c s t (c.key (s + 1) t b)) = _
    rw [htp_key h hs.le ht (hbit b hb), sumOn_map_bits]
  have hmem (x) (hx : x ∈ (bits m).map fun b ↦ (c.key (s + 1) t b, R b)) :
      x ∈ c.toCert.base.matrix (s + 1) t := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact hR b (hbit b (mem_bits.1 hb))
  have h1 (f : ℕ × ℕ → F2τ) : sumOn f (c.toCert.base.row s j l) =
      sumOn f (keys ((bits m).map fun b ↦ (c.key (s + 1) t b, R b))) := by
    rw [sumOn_matrix h f hs.le ht hk hr, keys, List.map_map, ← sumOn_map_bits]
    rfl
  have h2 (f : ℕ × ℕ → F2τ) :
      sumOn f (((bits m).map fun b ↦ (c.key (s + 1) t b, R b)).flatMap Prod.snd) = 0 := by
    rw [List.flatMap_map, sumOn_bits, bsum_congr fun b hb ↦
      sumOn_matrix h f (s := s + 1) hs ht (hbit b hb) (hR b (hbit b hb))]
    have := bsum_combZero (fun b ↦ f (c.key (s + 2) t b)) _ _ _ hchk.1.2
    rwa [bsum_zero, zero_add] at this
  cases s with
  | zero =>
    refine ⟨_, c.toCert.base.matrixOut 0 t, hmem, fun x hx ↦ hx, h1, h2, fun f ↦ ?_⟩
    have h3 := bsum_combZero (fun b ↦ f (c.key 0 t b)) _ _ _ hchk.2
    rw [sumOn_cons, sumOn_append, hHd]
    by_cases ht0 : t = 0
    · subst ht0
      have h0 := hP.lt
      have h5 : (c.gen 0).length = 1 := by
        simp only [check, Bool.and_eq_true] at h
        simpa using h.1.1.1.1.1.2
      obtain rfl : j = 0 := by omega
      have he : e = (0, 0, 0, 0) := by
        have := hP.deg
        obtain ⟨a, b, c', d⟩ := e
        simp only [edeg] at this
        simp only [Prod.mk.injEq]
        omega
      subst he
      simp only [Nat.beq_refl, Bool.cond_true, bsum_zero, zero_add] at h3
      rw [h3, zero_add]
      simp only [ExtCertificate.matrixOut, Nat.beq_refl, Bool.cond_true]
      simp [ecode, add_self_zero]
    · rw [beq_false ht0, Bool.cond_false, bsum_bit, hP.key_eq] at h3
      simp only [ExtCertificate.matrixOut, beq_false ht0, Bool.cond_false]
      simpa using h3
  | succ s =>
    have hchk2 := hchk.2
    simp only [Bool.and_eq_true] at hchk2
    replace hchk2 := hchk2.2
    split at hchk2
    · exact absurd hchk2 (by simp)
    rename_i acc hacc
    choose! R₀ hR₀ using fun b ↦ exists_row h (s := s) (t := t) (k := b) (by omega) ht
    set n := field (get c.dims s t) (get c.contr s t) k with hn
    refine ⟨_, (bits n).map fun b ↦ (c.key s t b, R₀ b), hmem, fun x hx ↦ ?_, h1, h2, fun f ↦ ?_⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact hR₀ b (lt_of_testBit_field (mem_bits.1 hb))
    have h3 := bsum_combZero (fun b ↦ f (c.key (s + 1) t b)) _ _ _ hchk2
    rw [bsum_comb _ _ _ _ _ hacc, bsum_bit, hP.key_eq] at h3
    rw [sumOn_cons, sumOn_append, hHd, List.flatMap_map, sumOn_bits, bsum_congr fun b hb ↦
      sumOn_matrix h f (s := s) (by omega) ht (lt_of_testBit_field hb)
        (hR₀ b (lt_of_testBit_field hb)), ← h3]
    abel

/-- **The fast check is sound.** -/
theorem valid_of_check : c.toCert.Valid := by
  have hlen (s i : ℕ) (hi : i < (c.gen s).length) : s < c.gens.length := by
    by_contra hs
    simp [gen, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hs)] at hi
  have h' := h
  simp only [check, Bool.and_eq_true] at h'
  have l1 : (c.gen 0).length = 1 := by simpa using h'.1.1.1.1.1.2
  have l2 : (c.gn 0 0).1 = 0 := by simpa using h'.1.1.1.1.2
  have l3 : (c.gn 0 0).2.1 = 0 := by simpa using h'.1.1.1.2
  refine ⟨?_, ?_, ?_, fun s i hi ↦ ?_, fun s i hi q hq ↦ ?_, fun s hs t ht ↦ ?_⟩
  · have := check_top h
    change c.top < 31
    omega
  · rw [degs_toCert]
    obtain ⟨g, hg⟩ := List.length_eq_one_iff.1 l1
    rw [gn, hg] at l2
    rw [hg]
    simpa using l2
  · rw [gwt_toCert, l3]
  · rw [num_toCert] at hi
    rw [dgr_toCert]
    exact check_deg h hi
  · rw [num_toCert] at hi
    have hs : s < c.gens.length := by have := hlen _ _ hi; omega
    rw [terms_toCert c hs hi, termsOf, List.mem_flatMap] at hq
    obtain ⟨j, hj, hq⟩ := hq
    obtain ⟨⟨i', v, p⟩, hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨hq1, hq2⟩ := List.mem_filter.1 hq'
    obtain rfl : i' = i := by simpa using hq2
    have hj' := List.mem_range.1 hj
    obtain ⟨-, hd, h0, -, hp, hw⟩ := check_term h hs hj' hq1
    simp only at hd h0 hp hw
    rw [num_toCert, dgr_toCert, dgr_toCert, gwt_toCert, gwt_toCert, wcode_ecode]
    refine ⟨hj', by simp only; omega, fun hs0 ↦ by have := h0 hs0; simp only; omega, ?_, hw⟩
    obtain ⟨l, hl⟩ := exists_mem_table 4 le_rfl v (efun (exps v p))
      (fun i hi ↦ ⟨by omega, efun_ne hi⟩) (by rw [weight_efun, edeg_exps hp])
    exact ⟨_, by simp only; rwa [hd, Nat.add_sub_cancel_left], code_efun _⟩
  · exact rowsAt h (by simpa [toCert] using hs) ht

end

end BitCertificate

end AtlasOfSpheres
