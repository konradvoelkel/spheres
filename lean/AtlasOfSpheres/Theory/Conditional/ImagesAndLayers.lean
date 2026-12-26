import AtlasOfSpheres.Theory.Conditional.PageOrders

/-!
# The order of an image, and groups with elements of order $`p^2`

Two steps on finite abelian groups for stems that are not elementary.

* `FiniteFiltration.card_eq_prod`: the order of the group is the product of the orders of the
  quotients.
* `FiniteFiltration.prod_le_card`: a lower bound for the order of a subgroup, from the classes of
  its elements in the quotients.
* `nonempty_addEquiv_of_two_layers`: a group $`G` of order $`p^{n + 2k}` with $`p^2G = 0` and
  $`|pG| = p^k` is $`(\mathbb{Z}/p)^n \oplus (\mathbb{Z}/p^2)^k`.
* `four_nsmul_eq_zero`: the argument that excludes an element of order 8 in the stem 110.
* `Reading`: how a row about the map $`i \colon S \to S/2` is read. The row and "the class is not
  hit in $`S/2`" are two separate fields.

## Generality

Any abelian group and any prime, except `four_nsmul_eq_zero`, which has the shape of its use in
`TwoPrimary110.lean`.
-/

namespace AtlasOfSpheres.Conditional

variable {G : Type*} [AddCommGroup G]

namespace FiniteFiltration

variable (F : FiniteFiltration G)

/-- The classes in $`F^s/F^{s+1}` of the elements of a subgroup $`K` that lie in $`F^s`. -/
def classes (K : AddSubgroup G) (s : ℤ) : AddSubgroup (F.Gr s) :=
  (K.addSubgroupOf (F.stage s)).map (QuotientAddGroup.mk' _)

/-- *$`|K \cap F^s| = |K \cap F^{s+1}| \cdot |\text{classes of } K|`.* -/
theorem card_inf_step (K : AddSubgroup G) (s : ℤ) :
    Nat.card (K ⊓ F.stage s : AddSubgroup G) =
      Nat.card (K ⊓ F.stage (s + 1) : AddSubgroup G) * Nat.card (F.classes K s) := by
  let f : K.addSubgroupOf (F.stage s) →+ F.Gr s :=
    (QuotientAddGroup.mk' _).comp (AddSubgroup.subtype _)
  have h := StemSpectralSequence.card_ker_mul_card_range f
  have h1 : f.range = F.classes K s := by
    rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype]
    rfl
  have h2 : Nat.card (K.addSubgroupOf (F.stage s)) =
      Nat.card (K ⊓ F.stage s : AddSubgroup G) := by
    rw [← AddSubgroup.inf_addSubgroupOf_right]
    exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe inf_le_right).toEquiv
  have h3 : Nat.card f.ker = Nat.card (K ⊓ F.stage (s + 1) : AddSubgroup G) :=
    Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.1.1, x.1.2, by
          exact (QuotientAddGroup.eq_zero_iff x.1.1).1 (AddMonoidHom.mem_ker.1 x.2)⟩
        invFun := fun x ↦ ⟨⟨⟨x.1, F.antitone (by lia) x.2.2⟩, x.2.1⟩, by
          rw [AddMonoidHom.mem_ker]
          exact (QuotientAddGroup.eq_zero_iff _).2 x.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← h2, ← h, h1, h3]

/-- The product of the numbers of classes in the filtrations below $`N`, times what is left. -/
lemma card_eq_prod_mul (K : AddSubgroup G) (N : ℕ) :
    Nat.card K = (∏ s ∈ Finset.range N, Nat.card (F.classes K s)) *
      Nat.card (K ⊓ F.stage N : AddSubgroup G) := by
  induction N with
  | zero => simp [F.stage_zero]
  | succ N ih =>
    rw [ih, F.card_inf_step K N, Finset.prod_range_succ, Nat.cast_succ]
    ring

/-- All classes come from the whole group. -/
lemma classes_top (s : ℤ) : F.classes ⊤ s = ⊤ := by
  rw [classes, AddSubgroup.top_addSubgroupOf, ← AddMonoidHom.range_eq_map]
  exact AddMonoidHom.range_eq_top.2 (QuotientAddGroup.mk'_surjective _)

/-- *The order of the group is the product of the orders of the quotients.* -/
theorem card_eq_prod {N : ℕ} (hN : F.stage N = ⊥) :
    Nat.card G = ∏ s ∈ Finset.range N, Nat.card (F.Gr s) := by
  have h := F.card_eq_prod_mul ⊤ N
  rw [hN, inf_bot_eq, AddSubgroup.card_bot, mul_one, AddSubgroup.card_top] at h
  rw [h]
  exact Finset.prod_congr rfl fun s _ ↦ by rw [F.classes_top, AddSubgroup.card_top]

/-- *A lower bound for the order of a finite subgroup $`K`*: if $`K` has at least $`m_s` classes in
each filtration $`s < N`, then $`|K| \geq \prod m_s`. -/
theorem prod_le_card (K : AddSubgroup G) [Finite K] {N : ℕ} {m : ℕ → ℕ}
    (h : ∀ s < N, m s ≤ Nat.card (F.classes K s)) : ∏ s ∈ Finset.range N, m s ≤ Nat.card K := by
  have : Finite (K ⊓ F.stage N : AddSubgroup G) :=
    Finite.of_injective _ (AddSubgroup.inclusion_injective inf_le_left)
  rw [F.card_eq_prod_mul K N]
  exact (Finset.prod_le_prod fun s hs ↦ h s (Finset.mem_range.1 hs)).trans
    (Nat.le_mul_of_pos_right _ Nat.card_pos)

end FiniteFiltration

/-- *How a row about $`i \colon \pi_n(S) \to \pi_n(S/2)` is read*, in the filtration $`t` of
$`\pi_n(S/2)`: from $`m` rows with independent targets, $`2^m` classes of elements $`i(y)`.

The rows are `R` and `row`: they speak of permanent cycles of $`E_2(S/2)`, and such a class may
be hit by a differential. That it is not hit is the field `not_hit`, from another table. The first
check of the stem 86 took the rows alone for a statement about homotopy. -/
structure Reading {P : Type*} [AddCommGroup P] (D : FiniteFiltration P) (K : AddSubgroup P)
    (t : ℤ) (m : ℕ) where
  /-- The permanent cycles of $`E_2(S/2)` in the filtration $`t`. -/
  Z : Type
  [groupZ : AddCommGroup Z]
  /-- The class of a permanent cycle in $`F^t/F^{t+1}`; it is zero if and only if it is hit. -/
  symbol : Z →+ D.Gr t
  /-- The span of the targets of the rows. -/
  R : AddSubgroup Z
  /-- The targets are independent. -/
  card_R : Nat.card R = 2 ^ m
  /-- *The rows.* A target is the class of an element of $`K`, the image of $`i`. -/
  row : ∀ b ∈ R, symbol b ∈ D.classes K t
  /-- *The other table.* No target but zero is hit by a differential of $`S/2`. -/
  not_hit : ∀ b ∈ R, symbol b = 0 → b = 0

/-- The lower bound that a reading gives. -/
theorem Reading.le_card {P : Type*} [AddCommGroup P] {D : FiniteFiltration P} {K : AddSubgroup P}
    [Finite K] {t : ℤ} {m : ℕ} (h : Reading D K t m) : 2 ^ m ≤ Nat.card (D.classes K t) := by
  let _ := h.groupZ
  have : Finite (K.addSubgroupOf (D.stage t)) :=
    Finite.of_injective (fun x ↦ (⟨x.1.1, x.2⟩ : K)) fun x y hxy ↦
      Subtype.ext (Subtype.ext (Subtype.mk.inj hxy))
  have : Finite (D.classes K t) := Set.Finite.image _ (Set.toFinite _)
  rw [← h.card_R]
  refine Nat.card_le_card_of_injective
    (fun b : h.R ↦ (⟨h.symbol b, h.row b b.2⟩ : D.classes K t)) fun a b hab ↦ ?_
  have h1 : h.symbol (a - b : h.R) = 0 := by
    rw [AddSubgroup.coe_sub, map_sub, sub_eq_zero]
    exact congrArg Subtype.val hab
  exact sub_eq_zero.1 (Subtype.ext (h.not_hit _ (a - b).2 h1))

/-- The subgroup $`pG`. -/
abbrev multiples (G : Type*) [AddCommGroup G] (p : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom (α := G) p).range

/-- Elements $`x_1, \dots, x_k` such that $`px_1, \dots, px_k` is a basis of $`pG`. -/
lemma exists_basis_multiples {p k : ℕ} [Fact p.Prime] [Finite G]
    (h2 : ∀ x : G, p ^ 2 • x = 0) (hk : Nat.card (multiples G p) = p ^ k) :
    ∃ x : Fin k → G, ∀ a : Fin k → ℕ, p • ∑ i, a i • x i = 0 → ∀ i, p ∣ a i := by
  obtain ⟨e⟩ := nonempty_addEquiv_of_card hk fun y ↦ by
    obtain ⟨_, x, rfl⟩ := y
    exact Subtype.ext (by
      change p • p • x = 0
      rw [← mul_nsmul', ← pow_two, h2])
  choose x hx using fun i ↦ (e.symm (Pi.single i 1)).2
  refine ⟨x, fun a ha i ↦ ?_⟩
  have h1 : ∑ j, a j • e.symm (Pi.single j 1) = 0 := by
    apply Subtype.ext
    rw [AddSubgroup.val_finsetSum, AddSubgroup.coe_zero, ← ha, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [AddSubgroup.coe_nsmul, ← hx j, smul_comm]
    rfl
  have h3 := congrFun (congrArg e h1) i
  simp only [map_sum, map_nsmul, AddEquiv.apply_symm_apply, Finset.sum_apply, Pi.smul_apply,
    map_zero, Pi.zero_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at h3
  rw [nsmul_one] at h3
  exact (ZMod.natCast_eq_zero_iff _ _).1 h3

/-- A subgroup of a group killed by $`p` has a complement. -/
lemma exists_complement {p n k : ℕ} [Fact p.Prime] [Module (ZMod p) G] (V : AddSubgroup G)
    (hV : Nat.card V = p ^ k) (hG : Nat.card G = p ^ (n + k)) :
    ∃ W : AddSubgroup G, Disjoint V W ∧ Nat.card W = p ^ n := by
  obtain ⟨W, hW⟩ := (AddSubgroup.toZModSubmodule p V).exists_isCompl
  refine ⟨W.toAddSubgroup, ?_, ?_⟩
  · rw [AddSubgroup.disjoint_def]
    exact fun {x} h1 h2 ↦ Submodule.disjoint_def.1 hW.disjoint x h1 h2
  · have h := Nat.card_congr (Submodule.prodEquivOfIsCompl _ W hW).toEquiv
    rw [Nat.card_prod, show Nat.card (AddSubgroup.toZModSubmodule p V) = p ^ k from hV, hG,
      pow_add, mul_comm] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos k) h

/-- *Groups with two layers.* If $`|G| = p^{n + 2k}`, $`p^2G = 0` and $`|pG| = p^k`, then
$`G \cong (\mathbb{Z}/p)^n \oplus (\mathbb{Z}/p^2)^k`.

Proof: choose $`x_i` with $`px_i` a basis of $`pG`, and a complement $`W` of $`pG` in the elements
killed by $`p`. The map $`W \oplus (\mathbb{Z}/p^2)^k \to G` is injective, and the orders agree. -/
theorem nonempty_addEquiv_of_two_layers {p n k : ℕ} [Fact p.Prime]
    (hcard : Nat.card G = p ^ (n + 2 * k)) (h2 : ∀ x : G, p ^ 2 • x = 0)
    (hk : Nat.card (multiples G p) = p ^ k) :
    Nonempty (G ≃+ (Fin n → ZMod p) × (Fin k → ZMod (p ^ 2))) := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨x, hx⟩ := exists_basis_multiples h2 hk
  have hle : multiples G p ≤ killedBy G p := by
    rintro _ ⟨y, rfl⟩
    change p • p • y = 0
    rw [← mul_nsmul', ← pow_two, h2]
  have cK : Nat.card (killedBy G p) = p ^ (n + k) := by
    have h := StemSpectralSequence.card_ker_mul_card_range (nsmulAddMonoidHom (α := G) p)
    rw [hk, hcard, show n + 2 * k = (n + k) + k by ring, pow_add p (n + k) k] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) h
  let _ : Module (ZMod p) (killedBy G p) := AddCommGroup.zmodModule fun y ↦ Subtype.ext y.2
  -- a complement of `pG` in the elements killed by `p`
  obtain ⟨W, hW, cW⟩ := exists_complement (p := p) ((multiples G p).addSubgroupOf (killedBy G p))
    ((Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv).trans hk) cK
  obtain ⟨eW⟩ := nonempty_addEquiv_of_card cW fun w ↦ Subtype.ext (Subtype.ext w.1.2)
  -- the map
  have hl : ∀ i, zmultiplesHom G (x i) ((p ^ 2 : ℕ) : ℤ) = 0 := fun i ↦ by
    rw [zmultiplesHom_apply, natCast_zsmul, h2]
  let g : (Fin k → ZMod (p ^ 2)) →+ G :=
    ∑ i, (ZMod.lift (p ^ 2) ⟨zmultiplesHom G (x i), hl i⟩).comp
      (Pi.evalAddMonoidHom _ i)
  have hg : ∀ a : Fin k → ℕ, g (fun i ↦ (a i : ZMod (p ^ 2))) = ∑ i, a i • x i := fun a ↦ by
    simp only [g, sum_apply, AddMonoidHom.comp_apply,
      Pi.evalAddMonoidHom_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := ZMod.lift_coe (p ^ 2) ⟨zmultiplesHom G (x i), hl i⟩ (a i : ℤ)
    rwa [Int.cast_natCast, zmultiplesHom_apply, natCast_zsmul] at this
  let f : W × (Fin k → ZMod (p ^ 2)) →+ G :=
    ((killedBy G p).subtype.comp W.subtype).coprod g
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, b⟩ h
    obtain ⟨a, rfl⟩ : ∃ a : Fin k → ℕ, b = fun i ↦ (a i : ZMod (p ^ 2)) :=
      ⟨fun i ↦ (b i).val, funext fun i ↦ (ZMod.natCast_zmod_val _).symm⟩
    have h : (w.1.1 : G) + ∑ i, a i • x i = 0 := by rw [← hg]; exact h
    have hwp : p • w.1.1 = 0 := w.1.2
    have h3 := hx a (by
      have := congrArg (p • ·) h
      simpa only [smul_add, hwp, zero_add, smul_zero] using this)
    choose c hc using h3
    -- the sum lies in `pG`, so the part in `W` is zero
    have h4 : w = 0 := by
      have hV : w.1.1 ∈ multiples G p := by
        rw [eq_neg_of_add_eq_zero_left h]
        refine neg_mem ⟨∑ i, c i • x i, ?_⟩
        rw [nsmulAddMonoidHom_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hc i, mul_nsmul']
      exact Subtype.ext (AddSubgroup.disjoint_def.1 hW (x := w.1) hV w.2)
    subst h4
    have h5 : p • ∑ i, c i • x i = 0 := by
      rw [← h, Finset.smul_sum, show ((0 : W).1.1 : G) = 0 from rfl, zero_add]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hc i, mul_nsmul']
    refine Prod.ext rfl (funext fun i ↦ ?_)
    obtain ⟨d, hd⟩ := hx c h5 i
    exact (ZMod.natCast_eq_zero_iff _ _).2 ⟨d, by rw [hc i, hd]; ring⟩
  have hcard' : Nat.card (W × (Fin k → ZMod (p ^ 2))) = Nat.card G := by
    rw [Nat.card_prod, cW, Nat.card_fun, Nat.card_zmod, Nat.card_fin, hcard, pow_add, pow_mul]
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have : Finite (W × (Fin k → ZMod (p ^ 2))) := inferInstance
  exact ⟨((AddEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2
    ⟨hf, hcard'⟩)).symm).trans (eW.prodCongr (.refl _))⟩

/-- *No element of order 8.* Let $`|2G|` be at most $`4`, and let $`c = 2z` be an element with
$`2c = 0` and $`h(c) \neq 0` for a map $`h` to a group killed by $`4`. Then $`4G = 0`.

Proof: if $`4g \neq 0`, then $`2G` is cyclic of order $`4` with generator $`2g`, and its element
$`c` of order $`2` is $`4g`; so $`h(c) = 4h(g) = 0`. -/
theorem four_nsmul_eq_zero [Finite G] (h2 : Nat.card (multiples G 2) ≤ 4) {c z : G}
    (hz : 2 • z = c) (hc : 2 • c = 0) {T : Type*} [AddCommGroup T] (h : G →+ T)
    (hT : ∀ t : T, 4 • t = 0) (hh : h c ≠ 0) (g : G) : 4 • g = 0 := by
  by_contra hg
  have h4 : 2 • 2 • g = 4 • g := by rw [← mul_nsmul']
  have hle : AddSubgroup.zmultiples (2 • g) ≤ multiples G 2 :=
    AddSubgroup.zmultiples_le_of_mem ⟨g, rfl⟩
  have hdvd := AddSubgroup.card_dvd_of_le hle
  rw [Nat.card_zmultiples] at hdvd
  have hpos : 0 < Nat.card (multiples G 2) := Nat.card_pos
  have hno : ¬ addOrderOf (2 • g) ∣ 2 := fun hd ↦
    hg (h4 ▸ addOrderOf_dvd_iff_nsmul_eq_zero.1 hd)
  have ho : addOrderOf (2 • g) = Nat.card (multiples G 2) ∧ (addOrderOf (2 • g) = 3 ∨
      addOrderOf (2 • g) = 4) := by
    have := Nat.le_of_dvd hpos hdvd
    generalize addOrderOf (2 • g) = a at *
    generalize Nat.card (multiples G 2) = b at *
    interval_cases b <;> interval_cases a <;> simp_all
  have heq : AddSubgroup.zmultiples (2 • g) = multiples G 2 :=
    AddSubgroup.eq_of_le_of_card_ge hle (by rw [Nat.card_zmultiples, ho.1])
  have hmem : c ∈ AddSubgroup.zmultiples (2 • g) := heq ▸ ⟨z, hz⟩
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
  have hm : (addOrderOf (2 • g) : ℤ) ∣ 2 * m := by
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, mul_zsmul]
    exact_mod_cast hc
  rcases ho.2 with h3 | h3 <;> rw [h3] at hm
  · refine hh ?_
    obtain ⟨q, rfl⟩ : (3 : ℤ) ∣ m := by lia
    have h0 := addOrderOf_nsmul_eq_zero (2 • g)
    rw [h3] at h0
    rw [mul_comm, mul_zsmul, show (3 : ℤ) • 2 • g = 0 by exact_mod_cast h0, smul_zero, map_zero]
  · refine hh ?_
    obtain ⟨q, rfl⟩ : (2 : ℤ) ∣ m := by lia
    rw [mul_comm, mul_zsmul, show (2 : ℤ) • 2 • g = 4 • g by exact_mod_cast h4, map_zsmul,
      map_nsmul, hT, smul_zero]

end AtlasOfSpheres.Conditional
