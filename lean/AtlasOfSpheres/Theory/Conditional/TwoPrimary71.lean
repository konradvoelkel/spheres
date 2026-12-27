import AtlasOfSpheres.Theory.Conditional.JSummandModel
import AtlasOfSpheres.Theory.Conditional.WholeStems

/-!
# Conditional: the stem 71

*Conditional.* The hypotheses are not proved in Lean, so nothing here proves the stem.

Outside the image of $`J` the multiplications by $`2` form two towers, $`4 \to 6` and
$`13 \to 14 \to 15`, so the reader of `JSummand.lean` does not apply. The rows alone do not exclude
that four times an element of filtration $`4` is an element of filtration $`15`. A printed argument
does: there is an element on $`h_6c_0`, in $`\langle \varepsilon, 2, \theta_5 \rangle`, whose double
is $`\eta\varepsilon\theta_5`, and $`2\eta = 0`.

* `Stem71Two`: the hypotheses.
* `twoPrimary_stableStem_71`: *the 2-primary stem is
  $`((\mathbb{Z}/2)^5 \oplus \mathbb{Z}/4 \oplus \mathbb{Z}/8) \oplus \mathbb{Z}/16`.*
* `stableStem_71`: the whole stem, with the odd part as a hypothesis.
* `exists_model_stem71Two`: the hypotheses do not contradict each other.

*The deduction.* The image of $`J` splits off. For the complement $`K` the table gives
$`|K| = 2^{10}` and $`|2K| \leq 2^3`. The long tower gives $`w` with $`4w \neq 0`, and the element
$`b` on $`h_6c_0` has $`2b` outside $`\langle 2w \rangle`, since $`2w` lies in filtration $`14`. So
$`2K = \langle 2w \rangle \oplus \langle 2b \rangle` has type $`(4, 2)`.

## References

* D. C. Isaksen, G. Wang, Z. Xu, _Stable homotopy groups of spheres: from dimension 0 to 90_,
  arXiv 2001.04511v3, Lemmas 7.26 and 7.27.
* R. Burklund, D. C. Isaksen, Z. Xu, _Classical stable homotopy groups of spheres via
  $`\mathbb{F}_2`-synthetic methods_, §1.2.
* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem StemTable

/-- The lists for the stem $`71`. All lines are lines of the table. The list `doubles` has the
longer tower only; the other double is a field of `Stem71Two`. -/
def jTable71 : JTable where
  stem := 71
  rows := [(3, .permanent), (4, .permanent), (5, .supports 5), (6, .permanent), (6, .supports 2),
    (7, .permanent), (9, .permanent), (10, .hit 2), (11, .permanent), (12, .hit 2),
    (12, .permanent), (13, .hit 4), (13, .permanent), (13, .supports 2), (14, .permanent),
    (14, .supports 2), (15, .permanent), (15, .supports 4), (16, .supports 4), (19, .supports 4),
    (20, .hit 2), (22, .hit 4), (25, .hit 4), (28, .supports 4), (29, .hit 2), (30, .hit 2),
    (31, .supports 2), (32, .supports 2), (33, .hit 4), (33, .permanent), (34, .permanent),
    (35, .permanent), (36, .permanent)]
  lifts := [3, 6, 7, 9, 11, 12, 15, 36]
  doubles := [(13, 1), (14, 1)]
  start := 33
  length := 4

/-- *The hypotheses for the stem $`71` at $`2`.* None is proved in Lean. -/
structure Stem71Two (G : Type*) [AddCommGroup G] extends jTable71.Hypotheses G where
  /-- An element on $`h_6c_0`, in the bracket $`\langle \varepsilon, 2, \theta_5 \rangle`. -/
  b : S.Group
  /-- *Its double is not in filtration $`7`* (table and print): it is $`\eta\varepsilon\theta_5`, in
  filtration $`6`. -/
  two_b : 2 • b ∉ (filtration finite_S).stage 7
  /-- *Four times the element is zero* (print), since $`2\eta = 0`. -/
  four_b : 4 • b = 0

/-- *The group theory.* A group of order $`2^{10}` with at most $`8` multiples of $`2`, an element
$`w` with $`4w \neq 0`, and an element $`b` with $`4b = 0` such that $`2b` is no multiple of
$`2w`. -/
theorem nonempty_addEquiv_of_two_towers {K : Type*} [AddCommGroup K] (hK : Nat.card K = 2 ^ 10)
    (hle : Nat.card (multiples K 2) ≤ 2 ^ 3) {w b : K} (hw : 4 • w ≠ 0) (hb : 4 • b = 0)
    (hbw : 2 • b ∉ AddSubgroup.zmultiples (2 • w)) :
    Nonempty (K ≃+ (Fin 5 → ZMod (2 ^ 1)) × (Fin 1 → ZMod (2 ^ 2)) × (Fin 1 → ZMod (2 ^ 3))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; positivity)
  have h4 : ∀ x : K, 4 • x = 2 • 2 • x := fun x ↦ by rw [← mul_nsmul]
  let W := AddSubgroup.zmultiples (2 • w)
  have hWle : W ≤ multiples K 2 := AddSubgroup.zmultiples_le_of_mem ⟨w, rfl⟩
  -- orders are powers of 2
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
    ((AddSubgroup.card_addSubgroup_dvd_card (multiples K 2)).trans (dvd_of_eq hK))
  obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
    ((AddSubgroup.card_addSubgroup_dvd_card W).trans (dvd_of_eq hK))
  have hm3 : m ≤ 3 := (Nat.pow_le_pow_iff_right (by lia)).1 (hm ▸ hle)
  have hlt : n < m := by
    refine (Nat.pow_lt_pow_iff_right (a := 2) (by lia)).1 (hn ▸ hm ▸ ?_)
    refine lt_of_le_of_ne (AddSubgroup.card_le_of_le hWle) fun h ↦ hbw ?_
    have h1 : W = multiples K 2 := AddSubgroup.eq_of_le_of_card_ge hWle h.ge
    exact h1.ge ⟨b, rfl⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt2
    have h1 : 2 • 2 • w = 0 := by
      have h2 : addOrderOf (2 • w) ∣ 2 := by
        rw [← Nat.card_zmultiples]
        exact hn ▸ pow_dvd_pow 2 (by lia : n ≤ 1)
      exact addOrderOf_dvd_iff_nsmul_eq_zero.1 h2
    exact hw ((h4 w).trans h1)
  obtain rfl : n = 2 := by lia
  obtain rfl : m = 3 := by lia
  -- every double is a multiple of `2w`, up to `2b`
  have hidx : ∀ x : K, 2 • x ∈ W ∨ 2 • x - 2 • b ∈ W := by
    intro x
    by_contra hx
    obtain ⟨hx1, hx2⟩ := not_or.1 hx
    let f : W ⊕ W ⊕ W → multiples K 2 := Sum.elim (fun u ↦ ⟨u, hWle u.2⟩)
      (Sum.elim (fun u ↦ ⟨2 • b + u, add_mem ⟨b, rfl⟩ (hWle u.2)⟩)
        fun u ↦ ⟨2 • x + u, add_mem ⟨x, rfl⟩ (hWle u.2)⟩)
    have hf : Function.Injective f := by
      rintro (u | u | u) (v | v | v) huv <;> have h1 := congrArg Subtype.val huv <;>
        simp only [f, Sum.elim_inl, Sum.elim_inr] at h1
      · exact congrArg _ (Subtype.ext h1)
      · exact absurd ((add_mem_cancel_right v.2).1 (h1 ▸ u.2)) hbw
      · exact absurd ((add_mem_cancel_right v.2).1 (h1 ▸ u.2)) hx1
      · exact absurd ((add_mem_cancel_right u.2).1 (h1.symm ▸ v.2)) hbw
      · exact congrArg _ (congrArg _ (Subtype.ext (add_left_cancel h1)))
      · refine absurd ?_ hx2
        rw [show 2 • x - 2 • b = u - v from sub_eq_sub_iff_add_eq_add.2 (by
          rw [← h1, add_comm])]
        exact sub_mem u.2 v.2
      · exact absurd ((add_mem_cancel_right u.2).1 (h1.symm ▸ v.2)) hx1
      · refine absurd ?_ hx2
        rw [show 2 • x - 2 • b = v - u from sub_eq_sub_iff_add_eq_add.2 (by
          rw [h1, add_comm])]
        exact sub_mem v.2 u.2
      · exact congrArg _ (congrArg _ (Subtype.ext (add_left_cancel h1)))
    have h1 := Nat.card_le_card_of_injective f hf
    rw [Nat.card_sum, Nat.card_sum, hn, hm] at h1
    lia
  have hWo : ∀ u ∈ W, 4 • u = 0 := fun u hu ↦ by
    have h1 := card_nsmul_eq_zero' (x := (⟨u, hu⟩ : W))
    rw [hn] at h1
    exact congrArg Subtype.val h1
  have hfour : ∀ x : K, 4 • x ∈ AddSubgroup.zmultiples (4 • w) := by
    have key : ∀ u ∈ W, 2 • u ∈ AddSubgroup.zmultiples (4 • w) := fun u hu ↦ by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hu
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
      rw [h4 w, smul_comm]
    intro x
    obtain h1 | h1 := hidx x
    · exact h4 x ▸ key _ h1
    · have h2 := key _ h1
      rwa [nsmul_sub, ← h4, ← h4, hb, sub_zero] at h2
  have h8w : 2 • 4 • w = 0 := by
    have h1 := hWo _ (AddSubgroup.mem_zmultiples (2 • w))
    rwa [smul_comm] at h1
  refine nonempty_addEquiv_of_three_layers (p := 2) hK hm ?_ fun x ↦ ?_
  · have h1 : multiples K (2 ^ 2) = AddSubgroup.zmultiples (4 • w) := by
      refine le_antisymm ?_ (AddSubgroup.zmultiples_le_of_mem ⟨w, rfl⟩)
      rintro _ ⟨x, rfl⟩
      exact hfour x
    rw [h1, Nat.card_zmultiples]
    exact addOrderOf_eq_prime h8w hw
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hfour x)
    rw [show 2 ^ 3 = 4 * 2 from rfl, mul_nsmul, ← hk, smul_comm, h8w, smul_zero]

/-- *The group, from the hypotheses.* -/
theorem Stem71Two.nonempty_addEquiv {G : Type*} [AddCommGroup G] (H : Stem71Two G) :
    Nonempty (G ≃+ ((Fin 5 → ZMod (2 ^ 1)) × (Fin 1 → ZMod (2 ^ 2)) × (Fin 1 → ZMod (2 ^ 3))) ×
      ZMod 16) := by
  have hs : jTable71.SoundJ := by decide +kernel
  obtain ⟨⟨f⟩, h1, h2⟩ := JTable.complement hs H.toSplitting (n := 10) (m := 3)
    (by decide +kernel) (by decide +kernel)
  have hbij := JTable.bijective_e hs H.toSplitting
  have hsub : ∀ y : H.S.Group, ∃ j ∈ (filtration H.finite_S).stage 33, y - j ∈ H.e.ker := by
    intro y
    obtain ⟨j, hj⟩ := hbij.2 (H.e y)
    refine ⟨j, j.2, ?_⟩
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact hj.symm
  have hz := H.tower.pow_nsmul_not_mem (by
    refine List.isChain_iff_getElem.2 fun k hk ↦ ?_
    obtain rfl : k = 0 := by
      change k + 1 < 2 at hk
      lia
    exact ⟨rfl, H.raises _⟩) (by decide)
  have hz13 := H.tower.mem 0 (by decide)
  set z := H.tower.z 0
  obtain ⟨j, hj, hw⟩ := hsub z
  obtain ⟨i, hi, hb⟩ := hsub H.b
  have hanti := (filtration H.finite_S).antitone
  have hw4 : 4 • (⟨_, hw⟩ : H.e.ker) ≠ 0 := fun h0 ↦ hz <| by
    have h3 : 4 • (z - j) = 0 := congrArg Subtype.val h0
    rw [nsmul_sub, sub_eq_zero] at h3
    exact (congrArg (· ∈ _) h3).mpr (hanti (by decide) (AddSubgroup.nsmul_mem _ hj 4))
  have hb4 : 4 • (⟨_, hb⟩ : H.e.ker) = 0 := Subtype.ext <| by
    have h3 : 4 • (H.b - i) ∈ (filtration H.finite_S).stage 33 := by
      rw [nsmul_sub, H.four_b]
      exact sub_mem (zero_mem _) (AddSubgroup.nsmul_mem _ hi 4)
    exact JTable.e_injective hs H.toSplitting _ h3 (AddSubgroup.nsmul_mem _ hb 4)
  have hbw : 2 • (⟨_, hb⟩ : H.e.ker) ∉
      AddSubgroup.zmultiples (2 • (⟨_, hw⟩ : H.e.ker)) := fun h0 ↦ H.two_b <| by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 h0
    have h3 : k • 2 • (z - j) = 2 • (H.b - i) := congrArg Subtype.val hk
    have h4 : 2 • (z - j) ∈ (filtration H.finite_S).stage 7 :=
      hanti (by lia) (H.raises 13 _ (sub_mem hz13 (hanti (by lia) hj)))
    have h5 : 2 • (H.b - i) ∈ (filtration H.finite_S).stage 7 :=
      (congrArg (· ∈ _) h3).mp (AddSubgroup.zsmul_mem _ h4 k)
    rw [nsmul_sub] at h5
    simpa using add_mem h5 (AddSubgroup.nsmul_mem _ (hanti (by lia : (7 : ℤ) ≤ 33) hi) 2)
  obtain ⟨g⟩ := nonempty_addEquiv_of_two_towers h1 h2 hw4 hb4 hbw
  exact ⟨H.equiv.symm.trans (f.trans (g.prodCongr (AddEquiv.refl _)))⟩

/-- *Conditional*: the 2-primary stem $`71`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_71 (H : Stem71Two (TwoPrimaryStem 71)) :
    Nonempty (TwoPrimaryStem 71 ≃+
      ((Fin 5 → ZMod (2 ^ 1)) × (Fin 1 → ZMod (2 ^ 2)) × (Fin 1 → ZMod (2 ^ 3))) × ZMod 16) :=
  H.nonempty_addEquiv

/-- The summands in the order of the atlas. -/
def reorder71 {A B C D E : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] : ((A × B × C) × D) × E ≃+ A × B × C × D × E where
  toFun x := (x.1.1.1, x.1.1.2.1, x.1.1.2.2, x.1.2, x.2)
  invFun x := (((x.1, x.2.1, x.2.2.1), x.2.2.2.1), x.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- *Conditional: the whole stem $`71`*, the statement of `classical_stable_pi_71_lwx`. -/
theorem stableStem_71 (h : HasOddPart (StableStem 71)
      (ZMod 27 × ZMod 5 × ZMod 7 × ZMod 13 × ZMod 19 × ZMod 37))
    (H : Stem71Two (TwoPrimaryStem 71)) :
    Nonempty (StableStem 71 ≃+ (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × ZMod 8 ×
      ZMod 16 × ZMod 27 × ZMod 5 × ZMod 7 × ZMod 13 × ZMod 19 × ZMod 37) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_71 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 5) (A := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  let f4 : (Fin 1 → ZMod (2 ^ 2)) ≃+ ZMod 4 := AddEquiv.piUnique _
  let f8 : (Fin 1 → ZMod (2 ^ 3)) ≃+ ZMod 8 := AddEquiv.piUnique _
  exact ⟨e.trans ((((f.prodCongr (f4.prodCongr f8)).prodCongr (AddEquiv.refl _)).prodCongr
    (AddEquiv.refl _)).trans reorder71)⟩

/-! ## A model -/

/-- The chains of the model. -/
def modelChains71 : List (List ℤ × ℤ) :=
  [([13, 14, 15], 0), ([4, 6], 0), ([3], 0), ([7], 0), ([9], 0), ([11], 0), ([12], 0),
    ([33, 34, 35, 36], 0)]

lemma chainsFit71 : jTable71.ChainsFit modelChains71 ⟨7, by decide⟩ where
  ok := by decide +kernel
  alive := by decide +kernel
  late := by decide +kernel
  perm := by decide +kernel
  split := by decide +kernel
  coord := by decide +kernel
  source := by decide +kernel
  target := by decide +kernel
  image := by decide +kernel
  below_start := by decide +kernel

/-- *The hypotheses do not contradict each other.* The model is not the Adams spectral
sequence. -/
theorem exists_model_stem71Two :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (Stem71Two G) := by
  obtain ⟨H, f, hf⟩ := JTable.exists_model_group chainsFit71
  have h4 : 4 • unit modelChains71 (1, 0) = 0 := by decide +kernel
  refine ⟨Model modelChains71, inferInstance, ⟨{
    toHypotheses := H
    b := f (unit modelChains71 (1, 0))
    two_b := fun h1 ↦ ?_
    four_b := by rw [← map_nsmul, h4, map_zero] }⟩⟩
  rw [← map_nsmul, hf, two_nsmul_unit] at h1
  exact unit_not_mem chainsFit71.ok (t := 6) (by decide +kernel) h1

end AtlasOfSpheres.Conditional
