import AtlasOfSpheres.Theory.Conditional.RowsModel
import AtlasOfSpheres.Theory.Conditional.TwoPrimary110

/-!
# The hypotheses for the stem 110 at 2 do not contradict each other

Two models for the hypotheses of `TwoPrimary110.lean`.

* `exists_model_twoPrimary_110`: a spectral sequence and a group with all the properties. So the
  hypotheses do not contradict each other.
* `exists_model_order_eight`: another group, with an element of order 8, that has all the
  properties except `TmfDetection`. So the rows of the tables do not give the stem 110, and the
  argument with $`\mathit{tmf}` is needed.

The models are built from the table; they are _not_ the Adams spectral sequence, and nothing here
says that the hypotheses are true.

## Generality

The construction is for the filtrations of this stem. `FiniteFiltration.prod` and
`FiniteFiltration.pi` are general.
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

open FiniteFiltration

/-! ## Eight classes that carry no extension -/

/-- The group $`(\mathbb{Z}/2)^8` with one class in each of the filtrations $`w_i`. -/
def eight (w : Fin 8 → ℕ) : FiniteFiltration (Fin 8 → ZMod 2) :=
  FiniteFiltration.pi fun i ↦ oneStep (Int.natCast_nonneg (w i))

lemma card_gr_eight (w : Fin 8 → ℕ) (s : ℤ) :
    Nat.card ((eight w).Gr s) = ∏ i, if s = w i then 2 else 1 := by
  rw [eight, card_gr_pi]
  exact Finset.prod_congr rfl fun i _ ↦ card_gr_oneStep _ s

lemma doubling_eight (w : Fin 8 → ℕ) : (eight w).Doubling :=
  fun s g hg i hi ↦ doubling_oneStep _ s (g i) (hg i hi)

/-- The filtrations of the eight classes in $`\pi_{110}(S)`. -/
abbrev weights : Fin 8 → ℕ := ![6, 8, 9, 10, 15, 16, 16, 17]

/-- The filtrations of their images in $`\pi_{110}(S/2)`: the last one jumps by $`1`. -/
abbrev weights' : Fin 8 → ℕ := ![6, 8, 9, 10, 15, 16, 16, 18]

/-! ## The four classes with the extensions -/

/-- A group of order $`16` with one class in each of the filtrations 10, 11, 18 and 22, a map $`i`
to $`(\mathbb{Z}/2)^2` that is exact, and the two doubles. -/
structure Core (Q : Type) [AddCommGroup Q] where
  /-- The stage $`F^{11}`. -/
  A : AddSubgroup Q
  /-- The stage $`F^{18}`. -/
  B : AddSubgroup Q
  /-- The stage $`F^{22}`. -/
  C : AddSubgroup Q
  hBA : B ≤ A
  hCB : C ≤ B
  card_top : Nat.card Q = 16
  card_A : Nat.card A = 8
  card_B : Nat.card B = 4
  card_C : Nat.card C = 2
  double_top : ∀ x : Q, 2 • x ∈ A
  double_A : ∀ x ∈ A, 2 • x ∈ B
  double_B : ∀ x ∈ B, 2 • x ∈ C
  double_C : ∀ x ∈ C, 2 • x = 0
  /-- The map $`i`. -/
  i : Q →+ ZMod 2 × ZMod 2
  surjective : Function.Surjective i
  exact : ∀ y, i y = 0 ↔ ∃ z, 2 • z = y
  from_ten : ∃ z : Q, 2 • z ∉ B
  from_eighteen : ∃ z ∈ B, 2 • z ≠ 0

namespace Core

variable {Q : Type} [AddCommGroup Q] (K : Core Q)

/-- The filtration. -/
def filtration : FiniteFiltration Q where
  stage s := if s ≤ 10 then ⊤ else if s ≤ 11 then K.A else if s ≤ 18 then K.B else
    if s ≤ 22 then K.C else ⊥
  antitone s t hst := by
    have h1 := K.hBA
    have h2 := K.hCB
    beta_reduce
    split_ifs <;> first
      | exact le_rfl | exact le_top | exact bot_le | exact h1 | exact h2 | exact h2.trans h1 | lia
  stage_zero := ite_eq_left (by lia)
  exists_stage_eq_bot := ⟨23, rfl⟩

lemma card_gr (s : ℤ) : Nat.card (K.filtration.Gr s) =
    if s = 10 ∨ s = 11 ∨ s = 18 ∨ s = 22 then 2 else 1 := by
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [K.card_top]; decide)
  have h : ∀ s, Nat.card (K.filtration.stage s) = if s ≤ 10 then 16 else if s ≤ 11 then 8 else
      if s ≤ 18 then 4 else if s ≤ 22 then 2 else 1 := fun s ↦ by
    simp only [filtration]
    split_ifs
    · rw [AddSubgroup.card_top, K.card_top]
    · exact K.card_A
    · exact K.card_B
    · exact K.card_C
    · exact AddSubgroup.card_bot
  apply card_gr_of_card_stage
  rw [h, h]
  split_ifs <;> lia

lemma doubling : K.filtration.Doubling := fun s g hg ↦ by
  simp only [filtration] at hg ⊢
  split_ifs at hg ⊢ <;> first
    | trivial
    | lia
    | exact K.double_top g
    | exact K.double_A g hg
    | exact K.double_B g hg
    | exact K.hCB (K.double_B g hg)
    | (rw [K.double_C g hg]; exact zero_mem _)
    | (rw [AddSubgroup.mem_bot.1 hg, smul_zero]; exact zero_mem _)

/-! ## The stem of the model -/

/-- The group of the model. -/
abbrev Stem (_ : Core Q) : Type := (Fin 8 → ZMod 2) × Q

/-- Its filtration has the orders of the permanent rows. -/
lemma card_gr_stem (s : ℤ) : Nat.card (((eight weights).prod K.filtration).Gr s) =
    2 ^ rows110.count (s, .permanent) := by
  have : Finite Q := Nat.finite_of_card_ne_zero (by rw [K.card_top]; decide)
  rw [card_gr_prod, card_gr_eight, K.card_gr]
  by_cases hs : s ∈ Finset.Icc (6 : ℤ) 22
  · revert s
    decide +kernel
  · rw [Finset.mem_Icc] at hs
    have h1 : rows110.count (s, .permanent) = 0 := List.count_eq_zero.2 fun hx ↦ by
      have : ∀ x ∈ rows110, x.2 = .permanent → 6 ≤ x.1 ∧ x.1 ≤ 22 := by decide +kernel
      exact hs (this _ hx rfl)
    rw [h1, ite_eq_right (by lia), mul_one, pow_zero]
    refine Finset.prod_eq_one fun i _ ↦ ite_eq_right ?_
    have : ∀ i, 6 ≤ weights i ∧ weights i ≤ 17 := by decide
    have := this i
    lia

/-- The rows of the table converge to the group of the model. -/
noncomputable def convergesTo : ConvergesTo (rowsModel 110 rows110) 110 K.Stem :=
  convergesToRowsModel alive_two_rows110 permanent_of_alive_six_rows110
    ((eight weights).prod K.filtration)
    (Doubling.gr fun s g hg ↦ ⟨doubling_eight _ s g.1 hg.1, K.doubling s g.2 hg.2⟩) K.card_gr_stem

/-- The two doubles in the model. -/
lemma doubles : Doubles K.convergesTo where
  from_ten := by
    obtain ⟨z, hz⟩ := K.from_ten
    refine ⟨(0, z), ⟨zero_mem _, trivial⟩, ⟨?_, K.double_top z⟩, fun h ↦ hz h.2⟩
    rw [Prod.smul_fst, smul_zero]
    exact zero_mem _
  from_eighteen := by
    obtain ⟨z, hB, hz⟩ := K.from_eighteen
    refine ⟨(0, z), ⟨zero_mem _, hB⟩, ⟨?_, K.double_B z hB⟩, fun h ↦ hz h.2⟩
    rw [Prod.smul_fst, smul_zero]
    exact zero_mem _

/-- The filtration of $`\pi_{110}(S/2)` in the model. -/
def cofibreFiltration : FiniteFiltration ((Fin 8 → ZMod 2) × (ZMod 2 × ZMod 2)) :=
  (eight weights').prod ((oneStep (a := 10) (by lia)).prod (oneStep (a := 18) (by lia)))

lemma card_gr_cofibre (t : ℕ) : Nat.card (cofibreFiltration.Gr t) = 2 ^ targets110 t := by
  rw [cofibreFiltration, card_gr_prod, card_gr_prod, card_gr_eight, card_gr_oneStep,
    card_gr_oneStep]
  by_cases ht : t < 19
  · revert t
    decide +kernel
  · have h1 : targets110 t = 0 := List.countP_eq_zero.2 fun x hx ↦ by
      have : ∀ x ∈ imageRows110, x.1 + x.2 ≤ 18 := by decide
      have := this x hx
      simp only [decide_eq_true_eq]
      lia
    rw [h1, ite_eq_right (by lia), ite_eq_right (by lia), mul_one, mul_one, pow_zero]
    refine Finset.prod_eq_one fun i _ ↦ ite_eq_right ?_
    have : ∀ i, weights' i ≤ 18 := by decide
    have := this i
    lia

/-- The cofibre of $`2` in the model. -/
def cofibreRows : CofibreRows K.Stem where
  P := (Fin 8 → ZMod 2) × (ZMod 2 × ZMod 2)
  D := cofibreFiltration
  i := (AddMonoidHom.id _).prodMap K.i
  exact y := by
    have h0 : ∀ z : Fin 8 → ZMod 2, 2 • z = 0 := fun z ↦
      funext fun i ↦ ZModModule.char_nsmul_eq_zero 2 (z i)
    constructor
    · intro h
      obtain ⟨z, hz⟩ := (K.exact y.2).1 (congrArg Prod.snd h)
      exact ⟨(0, z), Prod.ext ((h0 _).trans (congrArg Prod.fst h).symm) hz⟩
    · rintro ⟨z, rfl⟩
      exact Prod.ext (h0 z.1) ((K.exact _).2 ⟨z.2, rfl⟩)
  reading t := by
    have hr : ((AddMonoidHom.id (Fin 8 → ZMod 2)).prodMap K.i).range = ⊤ :=
      AddMonoidHom.range_eq_top.2 (Function.surjective_id.prodMap K.surjective)
    rw [hr]
    exact ⟨{
      Z := cofibreFiltration.Gr t
      symbol := AddMonoidHom.id _
      R := ⊤
      card_R := by rw [AddSubgroup.card_top, card_gr_cofibre]
      row := fun b _ ↦ by rw [classes_top]; trivial
      not_hit := fun _ _ h ↦ h }⟩

end Core

/-- A subgroup of a finite group given by the list of its elements. -/
def listed {Q : Type} [AddCommGroup Q] (S : Finset Q) (h0 : 0 ∈ S)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hn : ∀ x ∈ S, -x ∈ S) : AddSubgroup Q where
  carrier := S
  zero_mem' := h0
  add_mem' {x y} hx hy := ha x hx y hy
  neg_mem' {x} hx := hn x hx

instance {Q : Type} [AddCommGroup Q] [DecidableEq Q] (S : Finset Q) (h0 : 0 ∈ S)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hn : ∀ x ∈ S, -x ∈ S) :
    DecidablePred (· ∈ listed S h0 ha hn) := fun x ↦ inferInstanceAs (Decidable (x ∈ S))

lemma card_listed {Q : Type} [AddCommGroup Q] (S : Finset Q) (h0 : 0 ∈ S)
    (ha : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hn : ∀ x ∈ S, -x ∈ S) :
    Nat.card (listed S h0 ha hn) = S.card :=
  Nat.card_eq_card_toFinset (S : Set Q) |>.trans (by simp)

/-- The four classes in $`(\mathbb{Z}/4)^2`. -/
def coreFour : Core (ZMod 4 × ZMod 4) where
  A := listed (Finset.univ.filter fun x ↦ 2 * x.1 = 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  B := listed (Finset.univ.filter fun x ↦ x.1 = 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  C := listed (Finset.univ.filter fun x ↦ x.1 = 0 ∧ 2 * x.2 = 0) (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
  hBA := fun x ↦ by revert x; decide +kernel
  hCB := fun x ↦ by revert x; decide +kernel
  card_top := by rw [Nat.card_eq_fintype_card]; rfl
  card_A := (card_listed _ _ _ _).trans (by decide +kernel)
  card_B := (card_listed _ _ _ _).trans (by decide +kernel)
  card_C := (card_listed _ _ _ _).trans (by decide +kernel)
  double_top := by decide +kernel
  double_A := by decide +kernel
  double_B := by decide +kernel
  double_C := by decide +kernel
  i := ((ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom).prodMap
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  surjective := by decide +kernel
  exact := by decide +kernel
  from_ten := by decide +kernel
  from_eighteen := by decide +kernel

/-- The four classes in $`\mathbb{Z}/8 \oplus \mathbb{Z}/2`, with $`x = (1, 0)` in filtration 10 and
$`w = (2, 1)` in filtration 18: here $`2w = 4x`. -/
def coreEight : Core (ZMod 8 × ZMod 2) where
  A := listed (Finset.univ.filter fun x ↦ 4 * x.1 = 0) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  B := listed {0, (2, 1), (4, 0), (6, 1)} (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  C := listed {0, (4, 0)} (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  hBA := fun x ↦ by revert x; decide +kernel
  hCB := fun x ↦ by revert x; decide +kernel
  card_top := by rw [Nat.card_eq_fintype_card]; rfl
  card_A := (card_listed _ _ _ _).trans (by decide +kernel)
  card_B := (card_listed _ _ _ _).trans (by decide +kernel)
  card_C := (card_listed _ _ _ _).trans (by decide +kernel)
  double_top := by decide +kernel
  double_A := by decide +kernel
  double_B := by decide +kernel
  double_C := by decide +kernel
  i := ((ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).toAddMonoidHom).prodMap (AddMonoidHom.id _)
  surjective := by decide +kernel
  exact := by decide +kernel
  from_ten := by decide +kernel
  from_eighteen := by decide +kernel

/-- *The hypotheses for the stem 110 at 2 are consistent*: a spectral sequence with the 68 rows
converges to a group that has the doubles, the rows of $`S/2` and the detection. -/
theorem exists_model_twoPrimary_110 :
    ∃ (E : StemSpectralSequence) (G : Type) (_ : AddCommGroup G) (C : ConvergesTo E 110 G),
      HasRows E 110 rows110 ∧ Doubles C ∧ Nonempty (CofibreRows G) ∧ Nonempty (TmfDetection C) :=
  ⟨_, _, _, coreFour.convergesTo, hasRows_rowsModel _ _ alive_two_rows110, coreFour.doubles,
    ⟨coreFour.cofibreRows⟩,
    ⟨{ T := ZMod 4
       h := (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)
       four_nsmul := by decide
       detects := ⟨(0, (0, 2)), ⟨zero_mem _, 
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, by decide⟩ : (0, 2) ∈ coreFour.C)⟩, by decide⟩ }⟩⟩

/-- *Without the detection in $`\mathit{tmf}` the rows do not give the group*: the same rows, the
doubles and the rows of $`S/2` hold for a group with an element of order 8. -/
theorem exists_model_order_eight :
    ∃ (E : StemSpectralSequence) (G : Type) (_ : AddCommGroup G) (C : ConvergesTo E 110 G),
      HasRows E 110 rows110 ∧ Doubles C ∧ Nonempty (CofibreRows G) ∧ ∃ g : G, 4 • g ≠ 0 :=
  ⟨_, _, _, coreEight.convergesTo, hasRows_rowsModel _ _ alive_two_rows110, coreEight.doubles,
    ⟨coreEight.cofibreRows⟩, (0, (1, 0)), fun h ↦
      absurd (congrArg Prod.snd h) (by decide : 4 • ((1, 0) : ZMod 8 × ZMod 2) ≠ 0)⟩

end AtlasOfSpheres.Conditional
