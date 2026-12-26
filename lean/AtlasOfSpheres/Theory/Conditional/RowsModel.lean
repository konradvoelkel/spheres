import AtlasOfSpheres.Theory.Conditional.ModelPieces
import AtlasOfSpheres.Theory.Conditional.Rows

/-!
# Every table of rows has a model

For every finite list of rows and every stem there is a spectral sequence for which the list is
right (`exists_hasRows`): a direct sum with one piece for each row. So `HasRows` never contradicts
itself, and a wrong row in a table is not noticed by Lean.

## Generality

Any list whose differentials have length at least $`2`, and any stem.
-/

namespace AtlasOfSpheres.Conditional

open CategoryTheory Limits

noncomputable section

/-- The group $`\mathbb{Z}/2` as an object. -/
abbrev Z2 : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)

namespace StemSpectralSequence

/-- The projections of `addEquiv` are those of the direct sum. -/
lemma addEquiv_diff (E E' : StemSpectralSequence) {r : ℤ} (hr : 2 ≤ r) (x y : ℤ × ℤ)
    (g : (E.add E').group r x) :
    addEquiv E E' r y hr ((E.add E').diff r x y hr g) =
      (E.diff r x y hr (addEquiv E E' r x hr g).1,
        E'.diff r x y hr (addEquiv E E' r x hr g).2) := by
  have h1 : ∀ (z : ℤ × ℤ) (a : (E.add E').group r z), (addEquiv E E' r z hr a).1 =
      ((biprod.fst : E.page r hr ⊞ E'.page r hr ⟶ _).f z).hom a := fun z a ↦ by
    change ((((HomologicalComplex.eval _ _ z).mapBiprod (E.page r hr) (E'.page r hr)).hom ≫
      (AddCommGrpCat.biprodIsoProd _ _).hom) ≫ AddCommGrpCat.ofHom (AddMonoidHom.fst _ _)).hom a = _
    have h0 : ∀ A B : AddCommGrpCat.{0}, (AddCommGrpCat.biprodIsoProd A B).hom ≫
        AddCommGrpCat.ofHom (AddMonoidHom.fst A B) = biprod.fst := fun A B ↦ by
      rw [← AddCommGrpCat.biprodIsoProd_inv_comp_fst, Iso.hom_inv_id_assoc]
    rw [Category.assoc, h0]
    congr 2
    exact biprod.lift_fst _ _
  have h2 : ∀ (z : ℤ × ℤ) (a : (E.add E').group r z), (addEquiv E E' r z hr a).2 =
      ((biprod.snd : E.page r hr ⊞ E'.page r hr ⟶ _).f z).hom a := fun z a ↦ by
    change ((((HomologicalComplex.eval _ _ z).mapBiprod (E.page r hr) (E'.page r hr)).hom ≫
      (AddCommGrpCat.biprodIsoProd _ _).hom) ≫ AddCommGrpCat.ofHom (AddMonoidHom.snd _ _)).hom a = _
    have h0 : ∀ A B : AddCommGrpCat.{0}, (AddCommGrpCat.biprodIsoProd A B).hom ≫
        AddCommGrpCat.ofHom (AddMonoidHom.snd A B) = biprod.snd := fun A B ↦ by
      rw [← AddCommGrpCat.biprodIsoProd_inv_comp_snd, Iso.hom_inv_id_assoc]
    rw [Category.assoc, h0]
    congr 2
    exact biprod.lift_snd _ _
  refine Prod.ext ?_ ?_
  · rw [h1, h1]
    exact congrArg (fun f ↦ f.hom g)
      ((biprod.fst : E.page r hr ⊞ E'.page r hr ⟶ E.page r hr).comm x y).symm
  · rw [h2, h2]
    exact congrArg (fun f ↦ f.hom g)
      ((biprod.snd : E.page r hr ⊞ E'.page r hr ⟶ E'.page r hr).comm x y).symm

/-- The image of a differential of a direct sum. -/
lemma card_range_add (E E' : StemSpectralSequence) {r : ℤ} (hr : 2 ≤ r) (x y : ℤ × ℤ) :
    Nat.card ((E.add E').diff r x y).range =
      Nat.card (E.diff r x y).range * Nat.card (E'.diff r x y).range := by
  rw [← Nat.card_prod]
  refine Nat.card_congr (((addEquiv E E' r y hr).toEquiv.subtypeEquiv fun g ↦ ?_).trans
    (AddSubgroup.prodEquiv (E.diff r x y).range (E'.diff r x y).range).toEquiv)
  constructor
  · rintro ⟨a, rfl⟩
    exact AddSubgroup.mem_prod.2 ⟨⟨_, (congrArg Prod.fst (addEquiv_diff E E' hr x y a)).symm⟩,
      ⟨_, (congrArg Prod.snd (addEquiv_diff E E' hr x y a)).symm⟩⟩
  · intro h
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := AddSubgroup.mem_prod.1 h
    refine ⟨(addEquiv E E' r x hr).symm (a, b), (addEquiv E E' r y hr).injective ?_⟩
    rw [addEquiv_diff, AddEquiv.apply_symm_apply]
    exact Prod.ext ha hb

/-- A differential from or to a trivial group has a trivial image. -/
lemma card_range_eq_one {E : StemSpectralSequence} {r : ℤ} (hr : 2 ≤ r) {x y : ℤ × ℤ}
    (h : Nat.card (E.group r x) = 1 ∨ Nat.card (E.group r y) = 1) :
    Nat.card (E.diff r x y).range = 1 := by
  rw [eq_zero_of_card_eq_one (E.diff r x y) h, AddMonoidHom.range_zero, AddSubgroup.card_bot]

/-- The image of the differentials of a pair: all of the target at one place, zero elsewhere. -/
lemma card_range_pair (A : AddCommGrpCat.{0}) (x : ℤ × ℤ) {r₀ r : ℤ} (hr : 2 ≤ r) {k y : ℤ × ℤ}
    (hy : k + (-1, r) = y) :
    Nat.card ((pair A x r₀).diff r k y).range = if r = r₀ ∧ k = x then Nat.card A else 1 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have h1 := card_next (E := pair A k r) hr (w := k - (-1, r)) (sub_add_cancel _ _) hy
    rw [card_pair_of_lt A k (by lia) (by lia), card_range_eq_one hr (.inl ?_), mul_one] at h1
    · have h2 := card_ker_mul_card_range ((pair A k r).diff r k y)
      rw [← h1, one_mul, card_pair A k hr le_rfl, ite_eq_left (.inl rfl)] at h2
      exact h2
    · rw [card_pair A k hr le_rfl, ite_eq_right]
      simp [Prod.ext_iff]
  · rcases lt_or_ge r₀ r with h1 | h1
    · exact card_range_eq_one hr (.inl (card_pair_of_lt A x hr h1 _))
    · subst hy
      by_cases h2 : k = x
      · subst h2
        refine card_range_eq_one hr (.inr ?_)
        rw [card_pair A k hr h1, ite_eq_right]
        simp only [and_true] at h
        simp [Prod.ext_iff, h]
      · by_cases h3 : k = x + (-1, r₀)
        · subst h3
          refine card_range_eq_one hr (.inr ?_)
          rw [card_pair A x hr h1, ite_eq_right]
          simp [Prod.ext_iff]
          lia
        · refine card_range_eq_one hr (.inl ?_)
          rw [card_pair A x hr h1, ite_eq_right (by tauto)]

end StemSpectralSequence

open StemSpectralSequence

/-- The groups with $`\mathbb{Z}/2` at one place. -/
def single (x k : ℤ × ℤ) : AddCommGrpCat.{0} := if k = x then Z2 else AddCommGrpCat.of PUnit

lemma card_single (x k : ℤ × ℤ) : Nat.card (single x k) = if k = x then 2 else 1 := by
  rw [single]
  split_ifs
  · exact Nat.card_zmod 2
  · exact Nat.card_unique

/-- The piece of the model for one row in the stem $`n`. -/
def rowPiece (n : ℤ) : Row → StemSpectralSequence
  | (s, .permanent) => constant (single (n, s))
  | (s, .hit r) => pair Z2 (n + 1, s - r) r
  | (s, .supports r) => pair Z2 (n, s) r

/-- The model for a list of rows. -/
def rowsModel (n : ℤ) (L : List Row) : StemSpectralSequence :=
  L.foldr (fun x E ↦ (rowPiece n x).add E) (constant fun _ ↦ AddCommGrpCat.of PUnit)

/-- The image of a differential of a sequence without differentials. -/
lemma card_range_constant (X : ℤ × ℤ → AddCommGrpCat.{0}) {r : ℤ} (hr : 2 ≤ r) (x y : ℤ × ℤ) :
    Nat.card ((constant X).diff r x y).range = 1 := by
  rw [show (constant X).diff r x y = 0 from rfl, AddMonoidHom.range_zero, AddSubgroup.card_bot]

/-- One row is right for its piece. -/
lemma hasRows_rowPiece (n : ℤ) (x : Row) (hx : x.2.Alive 2) : HasRows (rowPiece n x) n [x] := by
  have hZ : Nat.card Z2 = 2 := Nat.card_zmod 2
  obtain ⟨t, f⟩ := x
  rcases f with _ | u | u
  · refine ⟨fun s ↦ (card_single _ _).trans ?_,
      fun r hr s ↦ (card_range_constant _ hr _ _).trans ?_,
      fun r hr s ↦ (card_range_constant _ hr _ _).trans ?_⟩
    · by_cases h : t = s <;> simp [h, eq_comm]
    · simp
    · simp
  · have hu : 2 ≤ u := hx u rfl
    refine ⟨fun s ↦ (card_pair Z2 _ le_rfl hu _).trans ?_,
      fun r hr s ↦ (card_range_pair Z2 _ hr (by ext <;> simp [sub_eq_add_neg])).trans ?_,
      fun r hr s ↦ (card_range_pair Z2 _ hr (by ext <;> simp)).trans ?_⟩
    · by_cases h : t = s <;> simp [h, Prod.ext_iff, eq_comm]
    · simp [Prod.ext_iff]
    · by_cases h : u = r
      · subst h
        by_cases h1 : t = s <;> simp [h1, eq_comm]
      · simp [h, Ne.symm h]
  · have hu : 2 ≤ u := hx u rfl
    refine ⟨fun s ↦ (card_pair Z2 _ le_rfl hu _).trans ?_,
      fun r hr s ↦ (card_range_pair Z2 _ hr (by ext <;> simp [sub_eq_add_neg])).trans ?_,
      fun r hr s ↦ (card_range_pair Z2 _ hr (by ext <;> simp)).trans ?_⟩
    · by_cases h : t = s <;> simp [h, Prod.ext_iff, eq_comm]
    · by_cases h : u = r
      · subst h
        by_cases h1 : t = s <;> simp [h1, eq_comm]
      · simp [h, Ne.symm h]
    · simp [Prod.ext_iff]

/-- The rows of a direct sum are the rows of both parts. -/
lemma HasRows.add {E E' : StemSpectralSequence} {n : ℤ} {L L' : List Row} (h : HasRows E n L)
    (h' : HasRows E' n L') : HasRows (E.add E') n (L ++ L') where
  card_two s := by rw [card_add _ _ le_rfl, h.card_two, h'.card_two, List.countP_append, pow_add]
  card_out r hr s := by
    rw [card_range_add _ _ hr, h.card_out r hr, h'.card_out r hr, List.count_append, pow_add]
  card_in r hr s := by
    rw [card_range_add _ _ hr, h.card_in r hr, h'.card_in r hr, List.count_append, pow_add]

/-- *The model has the rows.* -/
theorem hasRows_rowsModel (n : ℤ) (L : List Row) (hL : ∀ x ∈ L, x.2.Alive 2) :
    HasRows (rowsModel n L) n L := by
  induction L with
  | nil => exact ⟨fun _ ↦ Nat.card_unique (α := PUnit), fun _ hr _ ↦ card_range_constant _ hr _ _,
      fun _ hr _ ↦ card_range_constant _ hr _ _⟩
  | cons x L ih =>
    exact (hasRows_rowPiece n x (hL x (by simp))).add (ih fun y hy ↦ hL y (by simp [hy]))

lemma killedBy_constant {p : ℕ} {X : ℤ × ℤ → AddCommGrpCat.{0}}
    (h : ∀ k (g : X k), p • g = 0) : (constant X).KilledBy p := fun _ _ k g ↦ h k g

/-- The groups of the model are killed by $`2`. -/
lemma killedBy_rowsModel (n : ℤ) (L : List Row) : (rowsModel n L).KilledBy 2 := by
  induction L with
  | nil => exact killedBy_constant fun _ _ ↦ rfl
  | cons x L ih =>
    refine KilledBy.add ?_ ih
    obtain ⟨t, f⟩ := x
    rcases f with _ | u | u
    · refine killedBy_constant fun k g ↦ ?_
      have h : Nat.card (single (n, t) k) ∣ 2 := by
        rw [card_single]
        split_ifs <;> norm_num
      obtain ⟨m, hm⟩ := h
      rw [hm, mul_comm, mul_nsmul', card_nsmul_eq_zero', nsmul_zero]
    all_goals exact Nat.card_zmod 2 ▸ killedBy_pair Z2 _ _

/-- *Every table of rows has a model.* -/
theorem exists_hasRows (n : ℤ) (L : List Row) (hL : ∀ x ∈ L, x.2.Alive 2) :
    ∃ E, HasRows E n L := ⟨_, hasRows_rowsModel n L hL⟩

/-- The model converges to every group with a finite filtration whose quotients are killed by $`2`
and have the orders of the permanent rows. -/
def convergesToRowsModel {n : ℤ} {L : List Row} (hL : ∀ x ∈ L, x.2.Alive 2) {b : ℤ}
    (hb : ∀ x ∈ L, x.2.Alive b → x.2 = .permanent) {G : Type*} [AddCommGroup G]
    (F : FiniteFiltration G) (h2 : ∀ s (g : F.Gr s), 2 • g = 0)
    (h : ∀ s, Nat.card (F.Gr s) = 2 ^ L.count (s, .permanent)) :
    ConvergesTo (rowsModel n L) n G where
  toFiniteFiltration := F
  gr_equiv s := ⟨b, fun r hr hbr ↦ by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨e⟩ := nonempty_addEquiv_of_card (h s) (h2 s)
    obtain ⟨e'⟩ := nonempty_addEquiv_of_card
      ((hasRows_rowsModel n L hL).card_late hL hb hr hbr s) (killedBy_rowsModel n L r hr (n, s))
    exact ⟨e.trans e'.symm⟩⟩

end

end AtlasOfSpheres.Conditional
