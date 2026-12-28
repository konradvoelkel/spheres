import AtlasOfSpheres.Theory.Conditional.MapOfStems
import AtlasOfSpheres.Theory.Conditional.Stem110
import AtlasOfSpheres.Theory.Conditional.Transfer

/-!
# Conditional: the stem 109

*Conditional.* The 2-primary part of the stem $`109` is $`(\mathbb{Z}/2)^4 \oplus \mathbb{Z}/4`, and
the whole stem is this and $`(\mathbb{Z}/3)^3`, if the hypotheses below hold. They are not proved in
Lean, so nothing here proves the stem.

The table of Lin, Wang and Xu has one open line in this stem: whether $`d_5(D_{11})` is zero, for
the class $`D_{11}` in filtration $`5`. It is not, by an argument over $`\mathbb{C}`:

* `rows109`, `Stem109Two.rows`: the table. The open line is entered as a $`d_5`, and `HasRowsExcept`
  says nothing about it.
* `OverC`: five facts on the page $`2` over $`\mathbb{C}` in weight $`57`, and that in the cofibre
  of $`\tau` the class has a $`d_5` that is not zero.
* `OverC.diff_ne_zero`: hence $`d_5(D_{11}) \neq 0` in the classical sequence. That the class
  reaches the page $`5` over $`\mathbb{C}` is proved, not assumed.
* `LiftMap`: the map $`S/2 \to S^1`, moved down by one stem. Its image in $`\pi_{109}` is the
  elements killed by $`2`. Four rows of jump $`0` and $`F^{15}`, of order $`2`, give $`2^5` such
  elements.
* `twoPrimary_stableStem_109`, `stableStem_109`: the conclusions.

## Generality

`LiftMap` is for any stem. The rows for $`S \to S/2`, as used for $`110`, are not used here: an open
differential of $`S/2` could hit their targets.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `cofseq_S0__C2__S0.csv`.
* D. Isaksen, G. Wang, Z. Xu, Zenodo 6987227, `algNovikov-E2.csv`, line 4748.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti ConvergingStem StemSpectralSequence

/-! ## The table and the open differential -/

/-- The lines of the stem $`109`. The line of filtration $`5` is open in the table: there it says
that $`d_2`, $`d_3` and $`d_4` are zero. -/
def rows109 : List Row :=
  [(5, .supports 5), (8, .permanent), (9, .permanent), (9, .supports 2), (10, .permanent),
    (10, .permanent), (12, .hit 2), (12, .supports 3), (13, .permanent), (14, .supports 2),
    (14, .supports 2), (15, .hit 2), (15, .permanent), (15, .supports 2), (16, .hit 3),
    (17, .hit 3), (17, .supports 2), (18, .hit 3), (18, .supports 2), (19, .hit 3), (19, .hit 3),
    (19, .supports 2), (20, .hit 2), (20, .hit 2), (20, .supports 2), (20, .supports 2),
    (21, .hit 2), (21, .hit 2), (21, .supports 3), (22, .hit 2), (22, .hit 2), (22, .supports 2),
    (23, .hit 2), (23, .hit 2), (23, .hit 2), (23, .supports 4), (24, .hit 2), (25, .hit 2),
    (25, .supports 2), (26, .hit 2), (26, .hit 2), (26, .hit 3), (27, .hit 2), (28, .hit 2),
    (28, .hit 3), (28, .supports 2), (29, .hit 2), (29, .hit 2), (29, .supports 2), (30, .hit 2),
    (30, .supports 3), (31, .supports 4), (32, .hit 3), (32, .supports 2), (33, .supports 3),
    (33, .supports 2), (34, .supports 2), (35, .supports 4), (35, .supports 2),
    (36, .supports 2), (37, .hit 3), (38, .hit 4), (41, .hit 4), (44, .supports 4),
    (47, .supports 2), (48, .supports 2), (49, .hit 3)]

/-- *Over $`\mathbb{C}`, in weight $`57`.* `M` is the motivic Adams spectral sequence of the sphere
in this weight, `T` that of the cofibre of $`\tau`, and `E` the classical one. -/
structure OverC (E : StemSpectralSequence) where
  /-- The Adams spectral sequence over $`\mathbb{C}`, in weight $`57`. -/
  M : StemSpectralSequence
  /-- The one of the cofibre of $`\tau`, in weight $`57`. -/
  T : StemSpectralSequence
  /-- Realization (standard): $`\tau` goes to $`1`. -/
  ρ : M ⟶ E
  /-- The map $`S \to C\tau` (standard). -/
  q : M ⟶ T
  /-- The class $`D_{11}` alone (table over $`\mathbb{C}`). -/
  card_M : Nat.card (M.group 2 (109, 5)) = 2
  /-- Nothing in $`(108, 8)` in this weight (table over $`\mathbb{C}`). -/
  card_M_108_8 : Nat.card (M.group 2 (108, 8)) = 1
  /-- No class at these positions is killed by a power of $`\tau` (table over $`\mathbb{C}`). -/
  ρ_injective : ∀ x ∈ [((109, 5) : ℤ × ℤ), (108, 7), (108, 9), (108, 10)],
    Function.Injective (mapAt ρ 2 x)
  /-- No class at $`(109, 5)` is $`\tau` times another: weight $`58` is zero there (table over
  $`\mathbb{C}`). -/
  q_injective : Function.Injective (mapAt q 2 (109, 5))
  /-- One class in the cofibre of $`\tau` (table of the algebraic Novikov spectral sequence). -/
  card_T : Nat.card (T.group 2 (109, 5)) = 2
  /-- *It has a $`d_5` that is not zero* (the same table). -/
  diff_T : T.diff 5 (109, 5) (108, 10) ≠ 0

namespace OverC

variable {E : StemSpectralSequence}

/-- In the cofibre of $`\tau` the order at $`(109, 5)` is $`2` up to the page $`5`. -/
lemma card_T_page (K : OverC E) {r : ℤ} (hr : 2 ≤ r) (h5 : r ≤ 5) :
    Nat.card (K.T.group r (109, 5)) = 2 := by
  have h1 := card_dvd (E := K.T) le_rfl hr (109, 5)
  rw [K.card_T] at h1
  refine ((Nat.dvd_prime Nat.prime_two).1 h1).resolve_left fun h ↦ K.diff_T ?_
  exact eq_zero_of_card_eq_one _ (.inl (card_eq_one_of_le hr h5 h))

/-- So nothing hits it before. -/
lemma diff_T_eq_zero (K : OverC E) {r : ℤ} (hr : 2 ≤ r) (h5 : r ≤ 4) :
    K.T.diff r ((109, 5) - (-1, r)) (109, 5) = 0 :=
  diff_eq_zero_of_card_eq hr (sub_add_cancel _ _) (by rw [K.card_T_page hr (by lia)]; decide)
    (by rw [K.card_T_page hr (by lia), K.card_T_page (by lia) (by lia)])

/-- *The open differential is not zero*, by the facts over $`\mathbb{C}`, the table of the stem
$`109` and the $`d_2` out of $`(108, 9)`. -/
theorem diff_ne_zero (K : OverC E) (h : HasRowsExcept E 109 rows109 5 5)
    (h108 : Function.Injective (E.diff 2 (108, 9) (107, 11))) :
    E.diff 5 (109, 5) (108, 10) ≠ 0 := by
  -- nothing hits `(109, 5)` or `(108, 10)` before the page 5 in the classical sequence
  have hE : ∀ r (hr : 2 ≤ r), r ≤ 4 → E.diff r ((109, 5) - (-1, r)) (109, 5) = 0 := by
    intro r hr h4
    have := h.diff_in_eq_zero hr (s := 5) (by interval_cases r <;> decide)
    simpa using this
  have hEb : ∀ r (hr : 2 ≤ r), r ≤ 4 → E.diff r ((108, 10) - (-1, r)) (108, 10) = 0 := by
    intro r hr h4
    interval_cases r
    · exact h.diff_out_eq_zero le_rfl (s := 8) (by lia) (by decide)
    · exact h.diff_out_eq_zero (by lia) (s := 7) (by lia) (by decide)
    · exact h.diff_out_eq_zero (by lia) (s := 6) (by lia) (by decide)
  have h2 : Carries K.ρ K.q (109, 5) (108, 10) 2 le_rfl :=
    ⟨K.card_M, K.q_injective, K.ρ_injective _ (by simp), K.ρ_injective _ (by simp)⟩
  -- the page 2: the target is seen in the classical sequence, where the `d₂` is zero
  have h3 := h2.succ (hE 2 le_rfl (by lia)) (hEb 2 le_rfl (by lia))
    (K.diff_T_eq_zero le_rfl (by lia))
    (diff_eq_zero_of_injective K.ρ le_rfl (y := (108, 7)) (K.ρ_injective _ (by simp))
      (h.diff_out_eq_zero le_rfl (s := 5) (by lia) (by decide)))
  -- the page 3: the target is zero
  have h4 := h3.succ (hE 3 (by lia) (by lia)) (hEb 3 (by lia) (by lia))
    (K.diff_T_eq_zero (by lia) (by lia))
    (eq_zero_of_card_eq_one _ (.inr (card_eq_one_of_le le_rfl (by lia) K.card_M_108_8)))
  -- the page 4: the target supports a `d₂`
  have h9 : Nat.card (K.M.group 3 (108, 9)) = 1 := by
    refine card_succ_eq_one le_rfl (y := (107, 11)) rfl ?_
    rw [injective_iff_map_eq_zero]
    intro z hz
    refine K.ρ_injective (108, 9) (by simp) ((h108 ?_).trans (map_zero _).symm)
    rw [← mapAt_diff K.ρ le_rfl, hz, map_zero, map_zero]
  have h5 := h4.succ (hE 4 (by lia) (by lia)) (hEb 4 (by lia) (by lia))
    (K.diff_T_eq_zero (by lia) (by lia))
    (eq_zero_of_card_eq_one _ (.inr (card_eq_one_of_le (by lia) (by lia) h9)))
  exact h5.diff_ne_zero (K.card_T_page (by lia) (by lia)) K.diff_T

end OverC

/-! ## The elements killed by 2 -/

/-- *The map $`S/2 \to S^1` in the stem $`n + 1`*, written as a map to the sphere in the stem
$`n`. The group $`G` is the limit for the sphere; the fields are the hypotheses. -/
structure LiftMap (n : ℤ) (L : List (ℤ × ℤ)) (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S/2`, with stem $`n + 1` as stem $`n` (standard). -/
  X : ConvergingStem n
  /-- The one of $`S` (standard), converging in the stem $`n`. -/
  Y : ConvergingStem n
  /-- The map, as a map of converging spectral sequences (standard). -/
  φ : X ⟶ Y
  /-- Finiteness of the filtration for $`S` (standard). -/
  finite_Y : Y.IsFinite
  /-- The limit is $`G`. -/
  e : Y.Group ≃+ G
  /-- *Exactness* (standard): the image is the elements killed by $`2`. -/
  exact : ∀ y, 2 • y = 0 ↔ ∃ x, onGroups φ x = y
  /-- *The rows of the map* (table). -/
  rows : ∀ t : ℕ, MapRows φ L t

/-- The four rows of jump $`0`. A fifth, with a jump from filtration $`14` to $`15`, is not
needed. -/
def lifts109 : List (ℤ × ℤ) := [(8, 0), (9, 0), (10, 0), (10, 0)]

/-- *The hypotheses for the stem $`109` at $`2`.* -/
structure Stem109Two (G : Type*) [AddCommGroup G] where
  /-- The map $`S/2 \to S^1` and its rows (standard; table). -/
  map : LiftMap 109 lifts109 G
  /-- The lines of the stem, without the open differential (table). -/
  rows : HasRowsExcept map.Y.E 109 rows109 5 5
  /-- The class in $`(108, 9)` has a $`d_2` that is not zero (table of the stem $`108`). -/
  diff_108 : Function.Injective (StemSpectralSequence.diff map.Y.E 2 (108, 9) (107, 11))
  /-- The facts over $`\mathbb{C}` (tables). -/
  overC : OverC map.Y.E
  /-- The multiplication by $`2` from filtration $`13` to $`15` (table). -/
  tower : (filtration map.finite_Y).Tower [(13, 2)]

namespace Stem109Two

variable {G : Type*} [AddCommGroup G] (H : Stem109Two G)
include H

/-- The table with the open line filled in. -/
theorem hasRows : HasRows H.map.Y.E 109 rows109 :=
  H.rows.hasRows (by lia) (by decide +kernel) (by decide)
    (H.overC.diff_ne_zero H.rows H.diff_108)

/-- The orders of the quotients of the filtration. -/
lemma card_gr (s : ℤ) : Nat.card ((filtration H.map.finite_Y).Gr s) =
    2 ^ rows109.count (s, .permanent) :=
  H.hasRows.card_gr (b := 200) (by decide +kernel) (by decide +kernel)
    (convergesTo H.map.finite_Y fun s ↦ Nat.finite_of_card_ne_zero (by
      rw [H.hasRows.card_two]; positivity)) s

/-- $`F^{16} = 0`. -/
lemma stage_16 : (filtration H.map.finite_Y).stage 16 = ⊥ :=
  (filtration H.map.finite_Y).stage_eq_bot fun s hs ↦ by
    rw [H.card_gr, List.count_eq_zero.2 fun hx ↦ ?_, pow_zero]
    have : ∀ x ∈ rows109, x.2 = .permanent → x.1 < 16 := by decide +kernel
    exact absurd (this _ hx rfl) (by simpa using hs)

/-- *The order* is $`2^6`. -/
theorem card_eq : Nat.card H.map.Y.Group = 2 ^ 6 := by
  rw [(filtration H.map.finite_Y).card_eq_prod (N := 16) H.stage_16]
  simp only [H.card_gr]
  decide +kernel

/-- *At least $`2^5` elements are killed by $`2`.* -/
theorem le_card_killedBy : 2 ^ 5 ≤ Nat.card (killedBy H.map.Y.Group 2) := by
  have : Finite H.map.Y.Group := Nat.finite_of_card_ne_zero (by rw [H.card_eq]; decide)
  have hK : (onGroups H.map.φ).range = killedBy H.map.Y.Group 2 :=
    AddSubgroup.ext fun y ↦ (H.map.exact y).symm
  -- `F¹⁵` has order 2
  have h15 : (filtration H.map.finite_Y).stage 15 ≤ killedBy H.map.Y.Group 2 := fun y hy ↦ by
    have h1 := (filtration H.map.finite_Y).card_step 15
    rw [H.card_gr, show (15 : ℤ) + 1 = 16 from rfl, H.stage_16, AddSubgroup.card_bot, mul_one,
      show rows109.count (15, .permanent) = 1 by decide +kernel, pow_one] at h1
    have h2 := card_nsmul_eq_zero'
      (x := (⟨y, hy⟩ : (filtration H.map.finite_Y).stage 15))
    rw [h1] at h2
    exact congrArg Subtype.val h2
  have h := (filtration H.map.finite_Y).prod_le_card (killedBy H.map.Y.Group 2) (N := 16)
    (m := fun t ↦ if t = 15 then 2 else 2 ^ targets lifts109 t) fun t _ ↦ by
      split_ifs with ht
      · subst ht
        have hc : (filtration H.map.finite_Y).classes (killedBy H.map.Y.Group 2) 15 = ⊤ := by
          rw [FiniteFiltration.classes, AddSubgroup.addSubgroupOf_eq_top.2 h15,
            ← AddMonoidHom.range_eq_map]
          exact AddMonoidHom.range_eq_top.2 (QuotientAddGroup.mk'_surjective _)
        refine le_of_eq (Eq.trans ?_ (congrArg (fun K : AddSubgroup _ ↦ Nat.card K) hc).symm)
        rw [AddSubgroup.card_top, H.card_gr]
        decide +kernel
      · have h := ((H.map.rows t).reading H.map.finite_Y).le_card
        rwa [hK] at h
  exact le_trans (by decide +kernel) h

/-- *The group*: $`(\mathbb{Z}/2)^4 \oplus \mathbb{Z}/4`. -/
theorem nonempty_addEquiv : Nonempty (G ≃+ (Fin 4 → ZMod 2) × ZMod 4) := by
  have hle : Nat.card (multiples H.map.Y.Group 2) ≤ 2 ^ 1 := by
    have h := card_ker_mul_card_range (nsmulAddMonoidHom (α := H.map.Y.Group) 2)
    have h5 := H.le_card_killedBy
    rw [H.card_eq] at h
    change Nat.card (killedBy H.map.Y.Group 2) * Nat.card (multiples H.map.Y.Group 2) = _ at h
    nlinarith
  have hz : 2 ^ 1 • H.tower.z 0 ≠ 0 := fun h0 ↦
    H.tower.double_not_mem 0 (by simp) (by
      have h1 : 2 • H.tower.z 0 = 0 := h0
      rw [h1]
      exact zero_mem _)
  exact (nonempty_addEquiv_of_tower (p := 2) (r := 4) (h := 1) H.card_eq hle hz).map
    H.map.e.symm.trans

end Stem109Two

/-! ## The stem -/

/-- *Conditional: the 2-primary part of $`\pi^s_{109}` is
$`(\mathbb{Z}/2)^4 \oplus \mathbb{Z}/4`*, if the hypotheses `Stem109Two` hold. -/
theorem twoPrimary_stableStem_109 (H : Stem109Two (TwoPrimaryStem 109)) :
    Nonempty (TwoPrimaryStem 109 ≃+ (Fin 4 → ZMod 2) × ZMod 4) := H.nonempty_addEquiv

/-- *Conditional: the stem $`109` is
$`(\mathbb{Z}/2)^4 \oplus \mathbb{Z}/4 \oplus (\mathbb{Z}/3)^3`*, the statement of the atlas, if the
hypotheses at $`2` and at $`3` hold and no other prime occurs. None of them is proved in Lean. -/
theorem stableStem_109 (h₀ : OnlyTwoAndThree (StableStem 109))
    (H : Stem109Two (TwoPrimaryStem 109))
    {E₃ : StemSpectralSequence} (h₃ : PageInputs E₃)
    (C₃ : ConvergesTo E₃ 109 (ThreePrimaryStem 109)) (hx : Lifts109 C₃) :
    Nonempty (StableStem 109 ≃+
      (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) × ZMod 4 × (ZMod 3 × ZMod 3 × ZMod 3)) := by
  obtain ⟨e⟩ := nonempty_addEquiv_prod_primaryComponent
    (addOrderOf_stableStem_ne_zero (by norm_num)) h₀
  obtain ⟨e₂⟩ := twoPrimary_stableStem_109 H
  obtain ⟨e₃⟩ := threePrimary_stableStem_109 h₃ C₃ hx
  obtain ⟨f⟩ := nonempty_addEquiv_of_card (p := 2) (n := 4)
    (G := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  obtain ⟨g⟩ := nonempty_addEquiv_of_card (p := 3) (n := 3) (G := ZMod 3 × ZMod 3 × ZMod 3)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 3 x)
  exact ⟨e.trans ((e₂.prodCongr e₃).trans (AddEquiv.prodAssoc.trans
    (f.symm.prodCongr ((AddEquiv.refl _).prodCongr g.symm))))⟩

end AtlasOfSpheres.Conditional
