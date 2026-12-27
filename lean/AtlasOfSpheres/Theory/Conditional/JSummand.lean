import AtlasOfSpheres.Theory.Conditional.GroupInvariants
import AtlasOfSpheres.Theory.Conditional.TopCell

/-!
# Conditional: a stem in which the image of $`J` is a direct summand

In a stem $`8k - 1` or $`8k + 3` the classes of the highest filtrations form the 2-primary image of
$`J`, a cyclic group, and Adams's $`e`-invariant splits it off. The readers of `Reader.lean` and
`TopCell.lean` allow only one tower of multiplications by $`2`. With the $`e`-invariant as a further
hypothesis the tower of the image of $`J` does not count, and one more tower is allowed.

* `nonempty_addEquiv_of_retraction`: *a subgroup on which a homomorphism to $`\mathbb{Z}/m` is
  bijective splits off.*
* `JTable`, `JTable.Splitting`, `JTable.Hypotheses`: the lists, with the filtration in which the
  image of $`J` begins, and that they are right for a group.
* `JTable.exists_addEquiv`: *the image of $`J` splits off*, with the order of the complement.
* `JTable.nonempty_addEquiv`: *the group* is
  $`((\mathbb{Z}/2)^r \oplus \mathbb{Z}/2^{h + 1}) \oplus \mathbb{Z}/2^k`, for $`h` doubles in one tower
  outside the image of $`J`, which has order $`2^k`.

## Generality

Any stem, any lists; the prime is $`2`. Of the $`e`-invariant only this is used: it is a homomorphism
to a cyclic group of the right order and not zero on the element of the highest filtration. That it
is injective on the image of $`J` is proved (`JTable.e_injective`).

## References

* J. F. Adams, _On the groups $`J(X)`, IV_, Theorems 1.5 and 1.6.
* D. C. Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd ed., Theorem 3.4.16.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem

/-- *A subgroup on which a homomorphism is bijective splits off.* -/
theorem nonempty_addEquiv_of_retraction {G C : Type*} [AddCommGroup G] [AddCommGroup C]
    (e : G →+ C) (J : AddSubgroup G) (h : Function.Bijective (e.comp J.subtype)) :
    Nonempty (G ≃+ e.ker × C) := by
  let i : J ≃+ C := AddEquiv.ofBijective _ h
  have hi : ∀ c, e (i.symm c : G) = c := fun c ↦ i.apply_symm_apply c
  let f : e.ker × C →+ G := e.ker.subtype.coprod (J.subtype.comp i.symm.toAddMonoidHom)
  have hf : ∀ x, f x = (x.1 : G) + (i.symm x.2 : G) := fun _ ↦ rfl
  refine ⟨(AddEquiv.ofBijective f ⟨?_, fun x ↦ ?_⟩).symm⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, ha⟩, c⟩ hx
    rw [hf] at hx
    have h1 : c = 0 := by
      have h2 := congrArg e hx
      rwa [map_add, hi, (AddMonoidHom.mem_ker).1 ha, zero_add, map_zero] at h2
    subst h1
    refine Prod.ext (Subtype.ext ?_) rfl
    simpa using hx
  · refine ⟨(⟨x - i.symm (e x), ?_⟩, e x), ?_⟩
    · rw [AddMonoidHom.mem_ker, map_sub, hi, sub_self]
    · rw [hf]
      exact sub_add_cancel _ _

/-- A subgroup of order $`2^{n + 1}` with an element $`z` such that $`2^nz \neq 0` is cyclic, and a
homomorphism that is not zero on $`2^nz` is injective on it. -/
theorem eq_zero_of_top {G C : Type*} [AddCommGroup G] [AddCommGroup C] {e : G →+ C}
    {A : AddSubgroup G} {n : ℕ} (hA : Nat.card A = 2 ^ (n + 1)) {z : G} (hz : z ∈ A)
    (h : 2 ^ n • z ≠ 0) (he : e (2 ^ n • z) = 0 → 2 ^ n • z = 0) :
    ∀ y ∈ A, e y = 0 → y = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hzero : 2 ^ (n + 1) • z = 0 := by
    have h1 := card_nsmul_eq_zero' (x := (⟨z, hz⟩ : A))
    rw [hA] at h1
    exact congrArg Subtype.val h1
  have ho : addOrderOf z = 2 ^ (n + 1) := addOrderOf_eq_prime_pow h hzero
  have hez : addOrderOf (e z) = 2 ^ (n + 1) := by
    refine addOrderOf_eq_prime_pow (fun h1 ↦ h (he ?_)) ?_
    · rw [map_nsmul, h1]
    · rw [← map_nsmul, hzero, map_zero]
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; positivity)
  have hgen : AddSubgroup.zmultiples z = A :=
    AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le_of_mem hz)
      (by rw [hA, Nat.card_zmultiples, ho])
  intro y hy hy0
  rw [← hgen] at hy
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
  rw [map_zsmul, ← addOrderOf_dvd_iff_zsmul_eq_zero, hez] at hy0
  rwa [← addOrderOf_dvd_iff_zsmul_eq_zero, ho]

/-- *A tower that fills a stage of the filtration.* A homomorphism that is not zero on the elements of
the last filtration is injective on the stage.

Proof: let $`z` be the element at the bottom. Then $`2^{n + 1}z` is in the last filtration and not
zero, so `eq_zero_of_top` applies. -/
theorem FiniteFiltration.Tower.eq_zero_of_top {G C : Type*} [AddCommGroup G] [AddCommGroup C]
    {F : FiniteFiltration G} {L : List (ℤ × ℤ)} (t : F.Tower L) (hL : FiniteFiltration.IsTower L)
    (h2 : ∀ s, ∀ x ∈ F.stage s, 2 • x ∈ F.stage (s + 1)) {n : ℕ} (hlen : L.length = n + 1) {a : ℤ}
    (ha : ∀ hk : 0 < L.length, L[0].1 = a) (hcard : Nat.card (F.stage a) = 2 ^ (n + 2))
    {e : G →+ C} (he : ∀ y ∈ F.stage (a + (n + 1 : ℕ)), e y = 0 → y = 0) :
    ∀ y ∈ F.stage a, e y = 0 → y = 0 := by
  have hpos : 0 < L.length := by lia
  have hmem : t.z 0 ∈ F.stage a := ha hpos ▸ t.mem 0 hpos
  have hne := t.pow_nsmul_ne_zero hL (List.length_pos_iff.1 hpos) h2
  rw [hlen] at hne
  have hup : ∀ k : ℕ, 2 ^ k • t.z 0 ∈ F.stage (a + k) := by
    intro k
    induction k with
    | zero => simpa using hmem
    | succ k ih =>
      have h1 := h2 _ _ ih
      rw [pow_succ, mul_nsmul]
      convert h1 using 2
      push_cast
      ring
  exact Conditional.eq_zero_of_top hcard hmem hne (he _ (hup (n + 1)))

/-- *The lists for a stem with the image of $`J`.* The doubles are those outside the image. -/
structure JTable extends TopCellTable where
  /-- The filtration in which the image of $`J` begins. -/
  start : ℕ
  /-- The number of its classes. -/
  length : ℕ

namespace JTable

variable (T : JTable)

/-- *The lines make sense, and the image of $`J` has the length that the lines say.* -/
def SoundJ : Prop :=
  T.Sound ∧ T.start ≤ 200 ∧ 2 ≤ T.length ∧
    T.permanents = T.rows.countP (fun x ↦ x.2 = .permanent ∧ x.1 < (T.start : ℤ)) + T.length

instance : Decidable T.SoundJ := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- *The lists fit together*; `decide` checks it. -/
def Fits : Prop :=
  T.SoundJ ∧ T.permanents = T.lifted + (T.doubles.length + (T.length - 1)) ∧
    ∀ d ∈ T.doubles, d.1 + d.2 + 1 ≤ (T.start : ℤ)

instance : Decidable T.Fits := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Every class between the filtration $`s` and the image of $`J` comes from the top cell. -/
def LiftsAbove (s : ℤ) : Prop :=
  ∀ x ∈ T.rows, x.2 = .permanent → s < x.1 → x.1 < (T.start : ℤ) → x.1 ∈ T.lifts

instance (s : ℤ) : Decidable (T.LiftsAbove s) := inferInstanceAs (Decidable (∀ _ ∈ _, _))

/-- *The doubles form one tower*: each row begins where the one before it ends. All rows but the
first have jump $`1`, or everything above their source comes from the top cell. -/
def IsTower : Prop :=
  T.doubles.IsChain fun x y ↦ y.1 = x.1 + x.2 ∧ (y.2 = 1 ∨ T.LiftsAbove y.1)

instance : Decidable T.IsTower := inferInstanceAs (Decidable (List.IsChain _ _))

/-- The multiplications by $`2` in the image of $`J`: from each filtration to the next. -/
def steps : List (ℤ × ℤ) :=
  (List.range (T.length - 1)).map fun k : ℕ ↦ ((T.start : ℤ) + (k : ℤ), 1)

lemma isTower_steps : FiniteFiltration.IsTower T.steps := by
  refine List.isChain_iff_getElem.2 fun k hk ↦ ?_
  simp only [steps, List.getElem_map, List.getElem_range, and_true]
  push_cast
  ring

/-- *The lines and the filtrations from the top cell are right for the group $`G`*, and so are the
multiplications by $`2` in the image of $`J`; the $`e`-invariant is not zero at its top. -/
structure Splitting (G : Type*) [AddCommGroup G] extends T.toTopCellTable.Lifts G where
  /-- The $`e`-invariant (standard). -/
  e : S.Group →+ ZMod (2 ^ T.length)
  /-- *The $`e`-invariant is not zero on the element of the highest filtration* (standard). -/
  e_top : ∀ y ∈ (filtration finite_S).stage (T.start + T.length - 1), e y = 0 → y = 0
  /-- *The multiplications by $`2` in the image of $`J`* (table). -/
  jTower : (filtration finite_S).Tower T.steps

/-- *All lists are right for the group $`G`.* -/
structure Hypotheses (G : Type*) [AddCommGroup G] extends T.Splitting G where
  /-- *The multiplications by $`2`* outside the image of $`J` (table). -/
  tower : (filtration finite_S).Tower T.doubles

variable {T} {G : Type*} [AddCommGroup G]

/-- The order of the image of $`J`. -/
lemma card_stage (h : T.SoundJ) (H : T.Splitting G) :
    Nat.card ((filtration H.finite_S).stage T.start) = 2 ^ T.length := by
  have h1 := (filtration H.finite_S).card_eq_prod_mul ⊤ T.start
  rw [AddSubgroup.card_top, TopCellTable.card_eq h.1 H.toLifts, top_inf_eq, h.2.2.2,
    pow_add] at h1
  have h2 : ∏ s ∈ Finset.range T.start, Nat.card ((filtration H.finite_S).classes ⊤ s) =
      2 ^ T.rows.countP (fun x ↦ x.2 = .permanent ∧ x.1 < (T.start : ℤ)) := by
    rw [← TopCellTable.prod_count h.1 (· < (T.start : ℤ)), ← Finset.prod_subset
      (Finset.range_subset_range.2 h.2.1)]
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      rw [ite_eq_left (by exact_mod_cast Finset.mem_range.1 hs), FiniteFiltration.classes_top,
        AddSubgroup.card_top, TopCellTable.card_gr h.1 H.toLifts]
    · intro s _ hs
      rw [ite_eq_right (by simpa using hs)]
  rw [h2] at h1
  exact (Nat.eq_of_mul_eq_mul_left (by positivity) h1).symm

/-- Where every class comes from the top cell, the doubles lie in the image of $`J`.

Proof: go up through the filtration. An element is an element from the top cell, which is killed by
$`2`, and an element of higher filtration. -/
lemma two_nsmul_mem (h : T.SoundJ) (H : T.Splitting G) {s : ℤ} (hs : T.LiftsAbove s) :
    ∀ g ∈ (filtration H.finite_S).stage (s + 1),
      2 • g ∈ (filtration H.finite_S).stage T.start := by
  have key : ∀ (k : ℕ) (t : ℤ), s < t → (T.start : ℤ) ≤ t + k →
      ∀ g ∈ (filtration H.finite_S).stage t, 2 • g ∈ (filtration H.finite_S).stage T.start := by
    intro k
    induction k with
    | zero =>
      intro t _ h2 g hg
      exact AddSubgroup.nsmul_mem _ ((filtration H.finite_S).antitone (by simpa using h2) hg) 2
    | succ k ih =>
      intro t h1 h2 g hg
      by_cases h3 : (T.start : ℤ) ≤ t
      · exact AddSubgroup.nsmul_mem _ ((filtration H.finite_S).antitone h3 hg) 2
      by_cases h4 : t ∈ T.lifts
      · obtain ⟨x, hx⟩ := H.lifts t h4 g hg
        have h5 := ih (t + 1) (by lia) (by push_cast at h2; lia) _ hx
        rwa [nsmul_sub, H.two_q, sub_zero] at h5
      · refine ih (t + 1) (by lia) (by push_cast at h2; lia) g ?_
        have h5 : Nat.card ((filtration H.finite_S).Gr t) = 1 := by
          rw [TopCellTable.card_gr h.1 H.toLifts, List.count_eq_zero.2 fun hx ↦
            h4 (hs _ hx rfl h1 (by lia)), pow_zero]
        refine (FiniteFiltration.stage_eq _ (by lia) fun s h6 h7 ↦ ?_).le hg
        obtain rfl : s = t := by lia
        exact h5
  exact fun g hg ↦ key (T.start - s).toNat (s + 1) (by lia) (by lia) g hg

/-- *The $`e`-invariant is injective on the image of $`J`.*

Proof: let $`z` be the element at the bottom of the tower and $`2^k` the order of the image of
$`J`. Then $`2^{k - 1}z` is in the highest filtration and not zero, so $`z` has order $`2^k` and
generates, and $`e(z)` has order $`2^k` too. -/
lemma e_injective (h : T.SoundJ) (H : T.Splitting G) :
    ∀ y ∈ (filtration H.finite_S).stage T.start, H.e y = 0 → y = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, T.length = n + 2 := ⟨T.length - 2, by have := h.2.2.1; lia⟩
  have hcard := card_stage h H
  have htop := H.e_top
  have hlen : T.steps.length = n + 1 := by
    rw [steps, List.length_map, List.length_range, hn]
    rfl
  have hfirst : ∀ hk : 0 < T.steps.length, T.steps[0].1 = T.start := fun hk ↦ by simp [steps]
  rw [hn] at hcard
  have hs : (T.start : ℤ) + T.length - 1 = T.start + (n + 1 : ℕ) := by lia
  rw [hs] at htop
  exact H.jTower.eq_zero_of_top T.isTower_steps H.raises hlen hfirst hcard htop

/-- The $`e`-invariant is bijective on the image of $`J`. -/
lemma bijective_e (h : T.SoundJ) (H : T.Splitting G) : Function.Bijective
    (H.e.comp ((filtration H.finite_S).stage T.start).subtype) := by
  have hinj : Function.Injective
      (H.e.comp ((filtration H.finite_S).stage T.start).subtype) := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy ↦ Subtype.ext (e_injective h H y y.2 hy)
  have : Finite ((filtration H.finite_S).stage T.start) :=
    Nat.finite_of_card_ne_zero (by rw [card_stage h H]; positivity)
  exact (Nat.bijective_iff_injective_and_card _).2
    ⟨hinj, (card_stage h H).trans (Nat.card_zmod _).symm⟩

/-- *The kernel of the $`e`-invariant*: a complement of the image of $`J`, its order, and a bound for
the number of its multiples of $`2`. -/
lemma complement (h : T.SoundJ) (H : T.Splitting G) {n m : ℕ}
    (hn : T.permanents = n + T.length) (hm : T.permanents = T.lifted + (m + (T.length - 1))) :
    Nonempty (H.S.Group ≃+ H.e.ker × ZMod (2 ^ T.length)) ∧ Nat.card H.e.ker = 2 ^ n ∧
      Nat.card (multiples H.e.ker 2) ≤ 2 ^ m := by
  have hG := TopCellTable.card_eq h.1 H.toLifts
  have : Finite H.S.Group := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  obtain ⟨f⟩ := nonempty_addEquiv_of_retraction H.e _ (bijective_e h H)
  refine ⟨⟨f⟩, ?_, ?_⟩
  · have h2 := Nat.card_congr f.toEquiv
    rw [Nat.card_prod, Nat.card_zmod, hG, hn, pow_add] at h2
    exact (Nat.eq_of_mul_eq_mul_right (by positivity) h2).symm
  · have h4 := TopCellTable.card_multiples_le h.1 hm H.toLifts
    have h5 := card_multiples_zmod Nat.prime_two T.length 1
    rw [pow_one] at h5
    rw [card_multiples_congr f, card_multiples_prod, h5, pow_add] at h4
    exact Nat.le_of_mul_le_mul_right h4 (by positivity)

/-- *The image of $`J` splits off*, and the order of the complement is known. Here $`m` is the number
of the classes outside the image of $`J` and the listed filtrations. -/
theorem exists_addEquiv (h : T.SoundJ) {n m : ℕ} (hn : T.permanents = n + T.length)
    (hm : T.permanents = T.lifted + (m + (T.length - 1))) (H : T.Splitting G) :
    ∃ (K : Type) (_ : AddCommGroup K), Nonempty (G ≃+ K × ZMod (2 ^ T.length)) ∧
      Nat.card K = 2 ^ n ∧ Nat.card (multiples K 2) ≤ 2 ^ m := by
  obtain ⟨⟨f⟩, h1, h2⟩ := complement h H hn hm
  exact ⟨H.e.ker, inferInstance, ⟨H.equiv.symm.trans f⟩, h1, h2⟩

/-- *The reader for one tower and the image of $`J`.* -/
theorem nonempty_addEquiv (h : T.Fits) (ht : T.IsTower)
    (h0 : T.doubles ≠ []) {r : ℕ} (hr : T.permanents = r + T.doubles.length + 1 + T.length)
    (H : T.Hypotheses G) :
    Nonempty (G ≃+ ((Fin r → ZMod 2) × ZMod (2 ^ (T.doubles.length + 1))) ×
      ZMod (2 ^ T.length)) := by
  have hG := TopCellTable.card_eq h.1.1 H.toLifts
  have : Finite H.S.Group := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  have hbij := bijective_e h.1 H.toSplitting
  obtain ⟨⟨f⟩, h1, h3⟩ := complement h.1 H.toSplitting (n := r + T.doubles.length + 1) hr h.2.1
  -- the tower in the complement
  have hlink : T.doubles.IsChain fun x y ↦ y.1 = x.1 + x.2 ∧
      ∀ g ∈ (filtration H.finite_S).stage (y.1 + 1),
        2 • g ∈ (filtration H.finite_S).stage (y.1 + y.2 + 1) :=
    List.isChain_iff_getElem.2 fun k hk ↦ by
      obtain ⟨h7, h8⟩ := List.isChain_iff_getElem.1 ht k hk
      refine ⟨h7, fun g hg ↦ ?_⟩
      obtain h8 | h8 := h8
      · rw [h8]
        exact H.raises _ g hg
      · exact (filtration H.finite_S).antitone (h.2.2 _ (List.getElem_mem _))
          (two_nsmul_mem h.1 H.toSplitting h8 g hg)
  have hz := H.tower.pow_nsmul_not_mem hlink h0
  set z := H.tower.z 0
  obtain ⟨j, hj⟩ := hbij.2 (H.e z)
  have hx : z - (j : H.S.Group) ∈ H.e.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact hj.symm
  have h6 : 2 ^ T.doubles.length • (⟨_, hx⟩ : H.e.ker) ≠ 0 := fun h7 ↦ hz <| by
    have h8 : 2 ^ T.doubles.length • (z - (j : H.S.Group)) = 0 := congrArg Subtype.val h7
    rw [nsmul_sub, sub_eq_zero] at h8
    rw [h8]
    exact (filtration H.finite_S).antitone (h.2.2 _ (List.getLast_mem h0))
      (AddSubgroup.nsmul_mem _ j.2 _)
  obtain ⟨g⟩ := nonempty_addEquiv_of_tower h1 h3 h6
  exact ⟨H.equiv.symm.trans (f.trans (g.prodCongr (AddEquiv.refl _)))⟩

end JTable

end AtlasOfSpheres.Conditional
