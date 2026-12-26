import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# A finite filtration: the order of the group, and when there is no hidden extension

The last step of every computation of a stable stem is a question about abelian groups: the limit
page gives the quotients of a finite filtration of the group, and the group is wanted. This file has
that step, for any abelian group.

* `FiniteFiltration`: a decreasing filtration, indexed by $`\mathbb{Z}`, that begins with the whole
  group in $`0` and ends with zero.
* `FiniteFiltration.card_step`: the order of a stage is the order of the quotient times the order of
  the next stage; `FiniteFiltration.stage_eq` jumps over quotients that are trivial.
* `nonempty_addEquiv_of_card`: a group of order $`p^n` killed by $`p` is $`(\mathbb{Z}/p)^n`.
* `killed_of_one`, `killed_of_two`: a group is killed by $`p` if a subgroup is and enough elements
  of order $`p` lie outside it.

The order alone does not give the group. `exists_filtration_zmod_nine` is the control: the group
$`\mathbb{Z}/9` has a filtration with the same two quotients $`\mathbb{Z}/3`, and this happens in
nature, in the 3-primary stem 75 outside the image of $`J` (Ravenel, _Complex cobordism and stable
homotopy groups of spheres_, 2nd ed., Table A3.4, p. 369: $`3x_{75} = \alpha_1\beta_1^2\beta_2^2`).

## Generality

Any abelian group and any prime. The atlas would use $`p = 3` in the stems 109 and 110
(`ThreePrimary.lean`).
-/

namespace AtlasOfSpheres.Conditional

variable {G : Type*} [AddCommGroup G]

/-- A *finite decreasing filtration* $`G = F^0 \supseteq F^1 \supseteq \dots \supseteq F^N = 0` of
an abelian group by subgroups, indexed by $`\mathbb{Z}`. -/
@[ext]
structure FiniteFiltration (G : Type*) [AddCommGroup G] where
  /-- The stage $`F^s`. -/
  stage : ℤ → AddSubgroup G
  /-- The stages decrease. -/
  antitone : Antitone stage
  /-- The filtration begins with the whole group. -/
  stage_zero : stage 0 = ⊤
  /-- It ends with zero. -/
  exists_stage_eq_bot : ∃ N, stage N = ⊥

namespace FiniteFiltration

variable (F : FiniteFiltration G)

/-- The quotient $`F^s/F^{s+1}`. -/
abbrev Gr (s : ℤ) : Type _ := F.stage s ⧸ (F.stage (s + 1)).addSubgroupOf (F.stage s)

/-- *$`|F^s| = |F^s/F^{s+1}| \cdot |F^{s+1}|`.* -/
theorem card_step (s : ℤ) :
    Nat.card (F.stage s) = Nat.card (F.Gr s) * Nat.card (F.stage (s + 1)) := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    ((F.stage (s + 1)).addSubgroupOf (F.stage s))]
  exact congrArg _ (Nat.card_congr
    (AddSubgroup.addSubgroupOfEquivOfLe (F.antitone (by lia : s ≤ s + 1))).toEquiv)

/-- A trivial quotient: the two stages agree. -/
lemma stage_succ_eq {s : ℤ} (h : Nat.card (F.Gr s) = 1) : F.stage (s + 1) = F.stage s := by
  refine le_antisymm (F.antitone (by lia)) ?_
  exact AddSubgroup.addSubgroupOf_eq_top.1 (AddSubgroup.index_eq_one.1 h)

/-- *If all quotients from $`a` to $`b - 1` are trivial, then $`F^a = F^b`.* -/
theorem stage_eq {a b : ℤ} (hab : a ≤ b) (h : ∀ s, a ≤ s → s < b → Nat.card (F.Gr s) = 1) :
    F.stage a = F.stage b := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by lia⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih (by lia) fun s h1 h2 ↦ h s h1 (by lia), Nat.cast_succ, ← add_assoc,
      F.stage_succ_eq (h (a + k) (by lia) (by lia))]

/-- If all quotients from $`a` on are trivial, then $`F^a = 0`. -/
theorem stage_eq_bot {a : ℤ} (h : ∀ s, a ≤ s → Nat.card (F.Gr s) = 1) : F.stage a = ⊥ := by
  obtain ⟨N, hN⟩ := F.exists_stage_eq_bot
  rcases le_total a N with h1 | h1
  · rw [F.stage_eq h1 fun s hs _ ↦ h s hs, hN]
  · exact le_bot_iff.1 (hN ▸ F.antitone h1)

/-- The first stage has the order of the group. -/
lemma card_stage_zero : Nat.card (F.stage 0) = Nat.card G := by
  rw [F.stage_zero, AddSubgroup.card_top]

end FiniteFiltration

/-- A vector space with $`p^n` elements over the field with $`p` elements is $`(\mathbb{Z}/p)^n`. -/
lemma nonempty_linearEquiv_of_card {p n : ℕ} [Fact p.Prime] [Finite G] [Module (ZMod p) G]
    (hcard : Nat.card G = p ^ n) : Nonempty (G ≃ₗ[ZMod p] (Fin n → ZMod p)) := by
  have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := G)
  rw [hcard, Nat.card_zmod] at h1
  have h2 : Module.finrank (ZMod p) G = Module.finrank (ZMod p) (Fin n → ZMod p) := by
    rw [Module.finrank_fin_fun]
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h1).symm
  exact ⟨LinearEquiv.ofFinrankEq G (Fin n → ZMod p) h2⟩

/-- *An abelian group of order $`p^n` that is killed by $`p` is $`(\mathbb{Z}/p)^n`.* -/
theorem nonempty_addEquiv_of_card {p n : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ n)
    (hp : ∀ x : G, p • x = 0) : Nonempty (G ≃+ (Fin n → ZMod p)) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  let _ : Module (ZMod p) G := AddCommGroup.zmodModule hp
  exact (nonempty_linearEquiv_of_card hcard).map LinearEquiv.toAddEquiv

/-- In a group of order $`p^n` the order of a strictly larger subgroup is at least $`p` times
larger. -/
lemma mul_card_le_of_lt {p n : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ n)
    {H K : AddSubgroup G} (h : H < K) : p * Nat.card H ≤ Nat.card K := by
  have hp : p.Prime := Fact.out
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hp.ne_zero)
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow hp).1 (hcard ▸ AddSubgroup.card_addSubgroup_dvd_card H)
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow hp).1 (hcard ▸ AddSubgroup.card_addSubgroup_dvd_card K)
  have hlt : Nat.card H < Nat.card K :=
    Set.Finite.card_lt_card (Set.toFinite (K : Set G)) (SetLike.coe_ssubset_coe.2 h)
  rw [ha, hb] at hlt ⊢
  rw [← pow_succ']
  exact Nat.pow_le_pow_right hp.pos ((Nat.pow_lt_pow_iff_right hp.one_lt).1 hlt)

/-- The elements killed by $`p`. -/
abbrev killedBy (G : Type*) [AddCommGroup G] (p : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom (α := G) p).ker

/-- *One element suffices for two layers.* In a group of order $`p^2` let $`H \neq 0` be a subgroup
killed by $`p`. If some element of order $`p` lies outside $`H`, then $`p` kills the group. -/
theorem killed_of_one {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 2) {H : AddSubgroup G}
    (hH : Nat.card H = p) {x : G} (hx : p • x = 0) (hxH : x ∉ H) (y : G) : p • y = 0 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have h1 : H ≤ killedBy G p := fun z hz ↦ by
    have := card_nsmul_eq_zero' (x := (⟨z, hz⟩ : H))
    rw [hH] at this
    exact congrArg Subtype.val this
  have h2 := mul_card_le_of_lt hcard (lt_of_le_of_ne h1 fun h ↦ hxH (h ▸ hx))
  have h3 : killedBy G p = ⊤ := AddSubgroup.eq_top_of_le_card _ (by
    rw [hcard, pow_two]
    rwa [hH] at h2)
  exact (h3 ▸ AddSubgroup.mem_top y : y ∈ killedBy G p)

/-- *Two elements for a layer of order $`p^2`.* In a group of order $`p^3` let $`H` be a subgroup of
order $`p`. If $`p` kills $`x` and $`y`, and $`x \notin H`, $`y \notin H + \langle x\rangle`, then
$`p` kills the group. -/
theorem killed_of_two {p : ℕ} [Fact p.Prime] (hcard : Nat.card G = p ^ 3) {H : AddSubgroup G}
    (hH : Nat.card H = p) {x y : G} (hx : p • x = 0) (hy : p • y = 0) (hxH : x ∉ H)
    (hyH : y ∉ H ⊔ AddSubgroup.zmultiples x) (z : G) : p • z = 0 := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have h1 : H ≤ killedBy G p := fun z hz ↦ by
    have := card_nsmul_eq_zero' (x := (⟨z, hz⟩ : H))
    rw [hH] at this
    exact congrArg Subtype.val this
  have h2 : H ⊔ AddSubgroup.zmultiples x ≤ killedBy G p :=
    sup_le h1 (AddSubgroup.zmultiples_le_of_mem hx)
  have h3 := mul_card_le_of_lt hcard (lt_of_le_of_ne h2 fun h ↦ hyH (h ▸ hy))
  have h4 := mul_card_le_of_lt hcard (lt_of_le_of_ne (le_sup_left : H ≤ H ⊔ .zmultiples x)
    fun h ↦ hxH (h ▸ (le_sup_right : _ ≤ H ⊔ .zmultiples x) (AddSubgroup.mem_zmultiples x)))
  have h5 : killedBy G p = ⊤ := AddSubgroup.eq_top_of_le_card _ (by
    rw [hcard]
    calc p ^ 3 = p * (p * p) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left p (hH ▸ h4)).trans h3)
  exact (h5 ▸ AddSubgroup.mem_top z : z ∈ killedBy G p)

/-- The filtration $`G \supseteq T \supseteq 0` with its two steps in the filtrations $`a < b`. -/
def twoStep (T : AddSubgroup G) {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) : FiniteFiltration G where
  stage s := if s ≤ a then ⊤ else if s ≤ b then T else ⊥
  antitone s t hst := by
    beta_reduce
    split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | lia
  stage_zero := ite_eq_left ha
  exists_stage_eq_bot := ⟨b + 1, by
    rw [ite_eq_right (by lia), ite_eq_right (by lia)]⟩

/-- The orders of its quotients. -/
lemma card_gr_twoStep [Finite G] (T : AddSubgroup G) {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) (s : ℤ) :
    Nat.card ((twoStep T ha hab).Gr s) =
      if s = a then T.index else if s = b then Nat.card T else 1 := by
  have h := (twoStep T ha hab).card_step s
  have hc : ∀ s, Nat.card ((twoStep T ha hab).stage s) =
      if s ≤ a then Nat.card G else if s ≤ b then Nat.card T else 1 := fun s ↦ by
    simp only [twoStep]
    split_ifs
    · exact AddSubgroup.card_top
    · rfl
    · exact AddSubgroup.card_bot
  have hG : 0 < Nat.card G := Nat.card_pos
  have hT : 0 < Nat.card T := Nat.card_pos
  rw [hc, hc] at h
  split_ifs at h ⊢ <;> first
    | lia
    | exact (Nat.eq_of_mul_eq_mul_right hG (by rw [one_mul]; exact h)).symm
    | exact (Nat.eq_of_mul_eq_mul_right hT (by rw [one_mul]; exact h)).symm
    | exact Nat.eq_of_mul_eq_mul_right hT (h.symm.trans T.index_mul_card.symm)

/-- The subgroup of order $`3` in $`\mathbb{Z}/9`. -/
abbrev threeInNine : AddSubgroup (ZMod 9) := AddSubgroup.zmultiples 3

lemma card_threeInNine : Nat.card threeInNine = 3 := by
  rw [Nat.card_zmultiples]
  exact addOrderOf_eq_prime (by decide) (by decide)

lemma index_threeInNine : threeInNine.index = 3 :=
  Nat.eq_of_mul_eq_mul_right (show 0 < 3 by lia) (by
    have h := threeInNine.index_mul_card
    rwa [card_threeInNine, Nat.card_zmod] at h)

/-- $`\mathbb{Z}/9` is not $`(\mathbb{Z}/3)^2`. -/
lemma isEmpty_zmod_nine_addEquiv : IsEmpty (ZMod 9 ≃+ (Fin 2 → ZMod 3)) := ⟨fun e ↦ by
  have h : (3 : ZMod 9) = 0 := by
    apply e.injective
    have : e 3 = 3 • e 1 := by rw [← map_nsmul]; rfl
    rw [this, map_zero]
    funext i
    exact ZModModule.char_nsmul_eq_zero 3 _
  exact absurd h (by decide)⟩

/-- *The control: the quotients do not determine the group.* For all $`a < b` with $`0 \leq a` there
is a filtration of $`\mathbb{Z}/9` with quotients of order $`3` in $`a` and $`b` and trivial ones
elsewhere, and $`\mathbb{Z}/9` is not $`(\mathbb{Z}/3)^2`. -/
theorem exists_filtration_zmod_nine {a b : ℤ} (ha : 0 ≤ a) (hab : a < b) :
    (∃ F : FiniteFiltration (ZMod 9), ∀ s,
      Nat.card (F.Gr s) = if s = a ∨ s = b then 3 else 1) ∧
    IsEmpty (ZMod 9 ≃+ (Fin 2 → ZMod 3)) := by
  refine ⟨⟨twoStep threeInNine ha hab, fun s ↦ ?_⟩, isEmpty_zmod_nine_addEquiv⟩
  rw [card_gr_twoStep, card_threeInNine, index_threeInNine]
  split_ifs <;> first | rfl | lia

end AtlasOfSpheres.Conditional
