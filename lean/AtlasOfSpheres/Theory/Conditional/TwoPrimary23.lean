import AtlasOfSpheres.Theory.Conditional.JSummandModel
import AtlasOfSpheres.Theory.Conditional.MapModel
import AtlasOfSpheres.Theory.Conditional.WholeStems

/-!
# Conditional: the stem 23

*Conditional.* The hypotheses are not proved in Lean, so nothing here proves the stem.

The image of $`J` is a cyclic group of order $`16` here and begins in filtration $`9`. The class
$`Ph_1d_0` lies in the same filtration, so the reader of `JSummand.lean` does not apply. It is
twice a class of filtration $`6`, a hidden extension.

* `Stem23Two`: the hypotheses.
* `twoPrimary_stableStem_23`: *the 2-primary stem is
  $`(\mathbb{Z}/2 \oplus \mathbb{Z}/8) \oplus \mathbb{Z}/16`.*
* `stableStem_23`: the whole stem, with the odd part as a hypothesis.
* `exists_model_stem23Two`: the hypotheses do not contradict each other.

*The deduction.* Let $`z` generate the image of $`J`. The $`e`-invariant splits off a cyclic group
of order $`16`. There is an element $`x` such that $`4x` has filtration exactly $`9`. All multiples
of $`4z` have filtration at least $`11`, so $`4x` is not one of them, and the complement has an
element of order $`8`.

## References

* D. C. Isaksen, G. Wang, Z. Xu, _Stable homotopy groups of spheres: from dimension 0 to 90_,
  arXiv 2001.04511v3, Table 15.
* J. F. Adams, _On the groups $`J(X)`, IV_, Theorem 1.6.
* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem StemTable

/-- The lists for the stem $`23`. All lines are lines of the table; the target of the second double
is from print. The rows for $`S \to S/2` are those with a named target. -/
def table23 : StemTable where
  stem := 23
  rows := [(4, .permanent), (5, .permanent), (6, .permanent), (7, .supports 2), (8, .supports 2),
    (9, .permanent), (9, .permanent), (10, .permanent), (11, .permanent), (12, .permanent)]
  image := [(4, 0), (5, 0), (9, 1)]
  doubles := [(9, 1), (10, 1), (11, 1), (5, 1), (6, 3)]

/-- *The group theory.* Let $`z` have order $`2^{n + 1}`, and let $`e` be a homomorphism to
$`\mathbb{Z}/2^{n + 1}` that is not zero on $`2^nz`. Then $`\langle z \rangle` splits off. If
moreover $`2^hx` is no multiple of $`2^hz`, then the complement has an element of order
$`2^{h + 1}`. -/
theorem nonempty_addEquiv_of_two_elements {G : Type*} [AddCommGroup G] {r h n : ℕ}
    (hG : Nat.card G = 2 ^ (r + h + 1 + (n + 1))) (hle : Nat.card (multiples G 2) ≤ 2 ^ (h + n))
    (e : G →+ ZMod (2 ^ (n + 1))) {z x : G} (hz0 : 2 ^ (n + 1) • z = 0)
    (hz : e (2 ^ n • z) ≠ 0) (hx : ∀ y ∈ AddSubgroup.zmultiples z, 2 ^ h • x ≠ 2 ^ h • y) :
    Nonempty (G ≃+ ((Fin r → ZMod 2) × ZMod (2 ^ (h + 1))) × ZMod (2 ^ (n + 1))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  have hne : 2 ^ n • z ≠ 0 := fun h1 ↦ hz (by rw [h1, map_zero])
  have hJ : Nat.card (AddSubgroup.zmultiples z) = 2 ^ (n + 1) := by
    rw [Nat.card_zmultiples, addOrderOf_eq_prime_pow hne hz0]
  -- the summand
  have hinj : Function.Injective (e.comp (AddSubgroup.zmultiples z).subtype) := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy ↦ Subtype.ext (eq_zero_of_top hJ (AddSubgroup.mem_zmultiples z) hne
      (fun h1 ↦ absurd h1 hz) y y.2 hy)
  have hbij := (Nat.bijective_iff_injective_and_card _).2 ⟨hinj, hJ.trans (Nat.card_zmod _).symm⟩
  obtain ⟨f⟩ := nonempty_addEquiv_of_retraction e _ hbij
  -- the complement
  have h1 : Nat.card e.ker = 2 ^ (r + h + 1) := by
    have h2 := Nat.card_congr f.toEquiv
    rw [Nat.card_prod, Nat.card_zmod, hG, pow_add _ (r + h + 1)] at h2
    exact (Nat.eq_of_mul_eq_mul_right (by positivity) h2).symm
  have h3 : Nat.card (multiples e.ker 2) ≤ 2 ^ h := by
    have h5 := card_multiples_zmod Nat.prime_two (n + 1) 1
    rw [pow_one, Nat.add_sub_cancel] at h5
    rw [card_multiples_congr f, card_multiples_prod, h5, pow_add 2 h n] at hle
    exact Nat.le_of_mul_le_mul_right hle (by positivity)
  obtain ⟨j, hj⟩ := hbij.2 (e x)
  have hk : x - (j : G) ∈ e.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact hj.symm
  have h6 : 2 ^ h • (⟨_, hk⟩ : e.ker) ≠ 0 := fun h7 ↦ hx j j.2 <| by
    have h8 : 2 ^ h • (x - (j : G)) = 0 := congrArg Subtype.val h7
    rwa [nsmul_sub, sub_eq_zero] at h8
  obtain ⟨g⟩ := nonempty_addEquiv_of_tower h1 h3 h6
  exact ⟨f.trans (g.prodCongr (AddEquiv.refl _))⟩

/-- *The hypotheses for the stem $`23` at $`2`.* None is proved in Lean. -/
structure Stem23Two (G : Type*) [AddCommGroup G] where
  /-- The map $`S \to S/2`, its exactness and its rows (standard; two tables). -/
  map : CofibreMap 23 table23.image G
  /-- The lines of the stem (table). -/
  rows : HasRows map.X.E 23 table23.rows
  /-- $`2` raises the filtration (standard). -/
  raises : ∀ s, ∀ x ∈ (filtration map.finite_X).stage s,
    2 • x ∈ (filtration map.finite_X).stage (s + 1)
  /-- An element of the image of $`J`. -/
  z : map.X.Group
  /-- Its filtration. -/
  z_mem : z ∈ (filtration map.finite_X).stage 9
  /-- The $`e`-invariant (standard). -/
  e : map.X.Group →+ ZMod 16
  /-- *It is not zero on $`8z`* (standard). -/
  e_top : e (8 • z) ≠ 0
  /-- An element on $`h_2g`, in filtration $`5`. The filtration is not needed. -/
  x : map.X.Group
  /-- An element on the product of $`h_0` with the class of $`x`. -/
  y : map.X.Group
  /-- *The first double*, from the filtration $`5` to $`6` (table: a product with $`h_0`). -/
  two_x : 2 • x - y ∈ (filtration map.finite_X).stage 7
  /-- *The second double*, from the filtration $`6` to exactly $`9` (print). -/
  two_y : 2 • y ∉ (filtration map.finite_X).stage 10

section Group

variable {G : Type*} [AddCommGroup G]

lemma four_nsmul_eq {A : Type*} [AddCommGroup A] (x y : A) :
    2 ^ 2 • x = 2 • (2 • x - y) + 2 • y := by
  rw [nsmul_sub, sub_add_cancel, ← mul_nsmul]
  rfl

/-- The order of a quotient of the filtration. -/
lemma Stem23Two.card_gr (H : Stem23Two G) (s : ℤ) :
    Nat.card ((filtration H.map.finite_X).Gr s) = 2 ^ table23.rows.count (s, .permanent) :=
  H.rows.card_gr (b := 200) (by decide +kernel) (by decide +kernel)
    (convergesTo H.map.finite_X H.rows.finite) s

/-- *The group, from the hypotheses.* -/
theorem Stem23Two.nonempty_addEquiv (H : Stem23Two G) :
    Nonempty (G ≃+ ((Fin 1 → ZMod 2) × ZMod 8) × ZMod 16) := by
  let T : TopCellTable := { stem := 23, rows := table23.rows, lifts := [], doubles := [] }
  let L : T.Lifts G :=
    { S := H.map.X
      finite_S := H.map.finite_X
      equiv := H.map.e
      raises := H.raises
      rows := H.rows
      M := Unit
      q := 0
      two_q := fun _ ↦ nsmul_zero 2
      lifts := fun s hs ↦ absurd hs List.not_mem_nil }
  have hG : Nat.card H.map.X.Group = 2 ^ 8 :=
    (TopCellTable.card_eq (T := T) (by decide +kernel) L).trans (by decide +kernel)
  have hle : Nat.card (multiples H.map.X.Group 2) ≤ 2 ^ 5 :=
    H.map.cofibreRows.card_multiples_le (h := 5) (M := 200) (by decide +kernel) hG
  -- nothing is left in the filtrations 7 and 8, or from 13 on
  have h79 : (filtration H.map.finite_X).stage 7 = (filtration H.map.finite_X).stage 9 :=
    FiniteFiltration.stage_eq _ (by lia) fun s h1 h2 ↦ by
      obtain rfl | rfl : s = 7 ∨ s = 8 := by lia
      all_goals exact (H.card_gr _).trans (by decide +kernel)
  have hbot : (filtration H.map.finite_X).stage 13 = ⊥ :=
    FiniteFiltration.stage_eq_bot _ fun s hs ↦ by
      rw [H.card_gr, List.count_eq_zero.2 fun h1 ↦ ?_, pow_zero]
      have h2 : ∀ a ∈ table23.rows, a.2 = .permanent → a.1 < 13 := by decide +kernel
      exact absurd (h2 _ h1 rfl) (by simpa using hs)
  have h16 : 2 ^ (3 + 1) • H.z = 0 := by
    have h1 := H.raises _ _ (H.raises _ _ (H.raises _ _ (H.raises _ _ H.z_mem)))
    have h2 := (congrArg (H.z ∈ (filtration H.map.finite_X).stage 9 → · ∈ _) rfl).mp fun _ ↦ h1
    have h3 := hbot.le (h2 H.z_mem)
    rw [← mul_nsmul, ← mul_nsmul, ← mul_nsmul] at h3
    exact h3
  refine (nonempty_addEquiv_of_two_elements (r := 1) (h := 2) (n := 3) (x := H.x) hG hle H.e h16
    H.e_top fun w hw h0 ↦ H.two_y ?_).map H.map.e.symm.trans
  -- the multiples of `4z` lie in filtration 11
  have hw9 : w ∈ (filtration H.map.finite_X).stage 9 :=
    (AddSubgroup.zmultiples_le_of_mem H.z_mem) hw
  have h1 : 2 ^ 2 • w ∈ (filtration H.map.finite_X).stage 10 := by
    have h2 := (filtration H.map.finite_X).antitone (by lia : (10 : ℤ) ≤ 9 + 1 + 1)
      (H.raises _ _ (H.raises _ _ hw9))
    rwa [← mul_nsmul] at h2
  have h3 := H.raises _ _ (h79.le H.two_x)
  rw [← h0, four_nsmul_eq H.x H.y] at h1
  exact ((filtration H.map.finite_X).stage 10).add_mem_cancel_left h3 |>.1 h1

end Group

/-- *Conditional*: the 2-primary stem $`23`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_23 (H : Stem23Two (TwoPrimaryStem 23)) :
    Nonempty (TwoPrimaryStem 23 ≃+ ((Fin 1 → ZMod 2) × ZMod 8) × ZMod 16) :=
  H.nonempty_addEquiv

/-- The summands in the order of the atlas. -/
def reorder {A B C D E : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [AddCommGroup E] : ((A × B) × C) × D × E ≃+ A × B × D × C × E where
  toFun x := (x.1.1.1, x.1.1.2, x.2.1, x.1.2, x.2.2)
  invFun x := (((x.1, x.2.1), x.2.2.2.1), x.2.2.1, x.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- *Conditional: the whole stem $`23`*, the statement of `iwx_stable_stems_20_90.k23`. -/
theorem stableStem_23
    (h : HasOddPart (StableStem 23) (ZMod 3 × ZMod 9 × ZMod 5 × ZMod 7 × ZMod 13))
    (H : Stem23Two (TwoPrimaryStem 23)) :
    Nonempty (StableStem 23 ≃+ ZMod 2 × ZMod 8 × ZMod 3 × ZMod 16 × ZMod 9 × ZMod 5 × ZMod 7 ×
      ZMod 13) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_23 H)
  let f : (Fin 1 → ZMod 2) ≃+ ZMod 2 := AddEquiv.piUnique _
  exact ⟨e.trans ((((f.prodCongr (AddEquiv.refl _)).prodCongr (AddEquiv.refl _)).prodCongr
    (AddEquiv.refl _)).trans reorder)⟩

/-! ## A model -/

/-- The chains of the model. -/
def modelChains23 : List (List ℤ × ℤ) := [([4], 4), ([5, 6, 9], 5), ([9, 10, 11, 12], 10)]

/-- *The hypotheses do not contradict each other.* The model is not the Adams spectral
sequence. -/
theorem exists_model_stem23Two :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (Stem23Two G) := by
  have h : table23.Fits := by decide +kernel
  have ha : table23.Arranged modelChains23 [(2, 0), (2, 1), (2, 2), (1, 0), (1, 1)] := by
    decide +kernel
  have hh : table23.Headed modelChains23 := by decide +kernel
  have hst (s : ℤ) : (filtration (modelCofibreMap h ha hh).finite_X).stage s =
      (modelFiltration ha.1).stage s :=
    step_realize (b := 200) (hb := by lia) (hN := h.card_late) s
  have h8 : (8 • unit modelChains23 (2, 0)) ⟨2, by decide⟩ ≠ 0 := by decide +kernel
  refine ⟨Model modelChains23, inferInstance, ⟨{
    map := modelCofibreMap h ha hh
    rows := hasRows_realize 23 (by lia) table23.rows (fun x hx ↦ (h.1 x hx).1) h.card_late _
      ha.card_gr
    raises := fun s x hx ↦ (hst _).ge (doubling_model ha.1 s x ((hst s).le hx))
    z := unit modelChains23 (2, 0)
    z_mem := (hst _).ge (unit_mem ha.1 (by decide +kernel))
    e := Pi.evalAddMonoidHom (fun c : Fin modelChains23.length ↦
      ZMod (2 ^ modelChains23[c].1.length)) ⟨2, by decide⟩
    e_top := h8
    x := unit modelChains23 (1, 0)
    y := unit modelChains23 (1, 1)
    two_x := (congrArg (· ∈ (filtration (modelCofibreMap h ha hh).finite_X).stage 7)
      (sub_eq_zero.2 (two_nsmul_unit (cs := modelChains23) (1, 0)))).mpr (zero_mem _)
    two_y := fun h1 ↦ unit_not_mem ha.1 (t := 9) (by decide +kernel)
      (two_nsmul_unit (cs := modelChains23) _ ▸ (hst _).le h1) }⟩⟩

end AtlasOfSpheres.Conditional
