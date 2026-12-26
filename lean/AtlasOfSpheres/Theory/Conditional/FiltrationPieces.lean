import AtlasOfSpheres.Theory.Conditional.FilteredGroups

/-!
# Filtered groups to build models from

Products of filtered groups and the orders of their quotients, a group $`\mathbb{Z}/2` in one
filtration, and the condition that $`2` raises the filtration (`FiniteFiltration.Doubling`). The
models in `TwoPrimary110Model.lean` and `ReaderModel.lean` are products of such pieces.

## Generality

Any abelian groups; `card_gr_pi` is for finite groups and a finite product.
-/

namespace AtlasOfSpheres.Conditional

namespace FiniteFiltration

/-- Twice an element of $`F^s` lies in $`F^{s+1}`: the quotients are killed by $`2`. -/
def Doubling {G : Type*} [AddCommGroup G] (F : FiniteFiltration G) : Prop :=
  ∀ s, ∀ g ∈ F.stage s, 2 • g ∈ F.stage (s + 1)

lemma Doubling.gr {G : Type*} [AddCommGroup G] {F : FiniteFiltration G} (h : F.Doubling) (s : ℤ)
    (g : F.Gr s) : 2 • g = 0 := by
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective g
  exact (QuotientAddGroup.eq_zero_iff _).2 (h s g g.2)

/-- The orders of the quotients from the orders of the stages. -/
lemma card_gr_of_card_stage {G : Type*} [AddCommGroup G] [Finite G] (F : FiniteFiltration G)
    {s : ℤ} {m : ℕ} (h : Nat.card (F.stage s) = m * Nat.card (F.stage (s + 1))) :
    Nat.card (F.Gr s) = m :=
  Nat.eq_of_mul_eq_mul_right Nat.card_pos ((F.card_step s).symm.trans h)

/-- The filtration of a product. -/
def prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] (F : FiniteFiltration G)
    (F' : FiniteFiltration H) : FiniteFiltration (G × H) where
  stage s := (F.stage s).prod (F'.stage s)
  antitone _ _ h := AddSubgroup.prod_mono (F.antitone h) (F'.antitone h)
  stage_zero := by rw [F.stage_zero, F'.stage_zero, AddSubgroup.top_prod_top]
  exists_stage_eq_bot := by
    obtain ⟨N, hN⟩ := F.exists_stage_eq_bot
    obtain ⟨M, hM⟩ := F'.exists_stage_eq_bot
    refine ⟨max N M, ?_⟩
    have h1 := F.antitone (le_max_left N M)
    have h2 := F'.antitone (le_max_right N M)
    rw [hN] at h1
    rw [hM] at h2
    rw [le_bot_iff.1 h1, le_bot_iff.1 h2, AddSubgroup.bot_prod_bot]

lemma card_gr_prod {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Finite G] [Finite H]
    (F : FiniteFiltration G) (F' : FiniteFiltration H) (s : ℤ) :
    Nat.card ((F.prod F').Gr s) = Nat.card (F.Gr s) * Nat.card (F'.Gr s) := by
  have h : ∀ s, Nat.card ((F.prod F').stage s) =
      Nat.card (F.stage s) * Nat.card (F'.stage s) := fun s ↦ by
    rw [← Nat.card_prod]
    exact Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv
  apply card_gr_of_card_stage
  rw [h, h, F.card_step s, F'.card_step s]
  ring

/-- The filtration of a finite product. -/
def pi {ι : Type*} [Finite ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (F : ∀ i, FiniteFiltration (G i)) : FiniteFiltration (∀ i, G i) where
  stage s := AddSubgroup.pi Set.univ fun i ↦ (F i).stage s
  antitone _ _ h _ hx i hi := (F i).antitone h (hx i hi)
  stage_zero := by
    refine (AddSubgroup.eq_top_iff' _).2 fun x i _ ↦ ?_
    change x i ∈ (F i).stage 0
    rw [(F i).stage_zero]
    trivial
  exists_stage_eq_bot := by
    have := Fintype.ofFinite ι
    choose N hN using fun i ↦ (F i).exists_stage_eq_bot
    obtain ⟨M, hM⟩ := (Set.finite_range N).bddAbove
    refine ⟨M, (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦ funext fun i ↦ ?_⟩
    have h := (F i).antitone (hM ⟨i, rfl⟩) (hx i trivial)
    rwa [hN, AddSubgroup.mem_bot] at h

lemma card_gr_pi {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    [∀ i, Finite (G i)] (F : ∀ i, FiniteFiltration (G i)) (s : ℤ) :
    Nat.card ((pi F).Gr s) = ∏ i, Nat.card ((F i).Gr s) := by
  have h : ∀ s, Nat.card ((pi F).stage s) = ∏ i, Nat.card ((F i).stage s) := fun s ↦ by
    rw [← Nat.card_pi]
    exact Nat.card_congr (Equiv.Set.univPi fun i ↦ ((F i).stage s : Set (G i)))
  apply card_gr_of_card_stage
  rw [h, h, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (F i).card_step s

/-- The group $`\mathbb{Z}/2` in the filtration $`a`. -/
def oneStep {a : ℤ} (ha : 0 ≤ a) : FiniteFiltration (ZMod 2) := twoStep ⊥ ha (lt_add_one a)

lemma card_gr_oneStep {a : ℤ} (ha : 0 ≤ a) (s : ℤ) :
    Nat.card ((oneStep ha).Gr s) = if s = a then 2 else 1 := by
  rw [oneStep, card_gr_twoStep, AddSubgroup.index_bot, Nat.card_zmod, AddSubgroup.card_bot,
    ite_self]

lemma doubling_oneStep {a : ℤ} (ha : 0 ≤ a) : (oneStep ha).Doubling := fun s g _ ↦ by
  rw [show 2 • g = 0 from ZModModule.char_nsmul_eq_zero 2 g]
  exact zero_mem _

end FiniteFiltration

end AtlasOfSpheres.Conditional
