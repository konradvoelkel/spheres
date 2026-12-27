import AtlasOfSpheres.Theory.Conditional.CompleteStems
import AtlasOfSpheres.Theory.Conditional.TopCell
import AtlasOfSpheres.Theory.Conditional.WholeStems

/-!
# Conditional: the stem 45

*Conditional.* The hypotheses are not proved in Lean, so nothing here proves the stem.

The table of Lin, Wang and Xu gives the order $`2^7` and at most $`2^3` multiples of $`2`
(`card_twoPrimary_stem45`), but not the group: the multiplications by $`2` form two towers,
$`3 \to 4` and $`5 \to 6 \to 7`. One printed fact decides. There is an element $`\theta_{4.5}` of
filtration $`3` such that $`4\theta_{4.5}` is detected by $`h_0h_5d_0`, in filtration $`6`. This is
a *hidden extension by $`4`* and in no table of extensions by $`2`.

* `Stem45Two`: the hypotheses.
* `twoPrimary_stableStem_45`: *the 2-primary stem is $`(\mathbb{Z}/2)^3 \oplus \mathbb{Z}/16`.*
* `stableStem_45`: the whole stem, with the odd part as a hypothesis.
* `exists_model_stem45Two`: the hypotheses do not contradict each other.

*The deduction.* Twice the element on $`h_0h_5d_0` is not zero (table), in filtration $`7`. So
$`8\theta_{4.5} \neq 0`.

## References

* D. C. Isaksen, G. Wang, Z. Xu, _Stable homotopy groups of spheres: from dimension 0 to 90_,
  arXiv 2001.04511v3, §2.1.2.
* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem StemTable

/-- *The hypotheses for the stem $`45` at $`2`.* None is proved in Lean. -/
structure Stem45Two (G : Type*) [AddCommGroup G] where
  /-- The map $`S \to S/2`, its exactness and its rows (standard; two tables). -/
  map : CofibreMap 45 stem45.image G
  /-- The lines of the stem (table). -/
  rows : HasRows map.X.E 45 stem45.rows
  /-- $`2` raises the filtration (standard). -/
  raises : ∀ s, ∀ x ∈ (filtration map.finite_X).stage s,
    2 • x ∈ (filtration map.finite_X).stage (s + 1)
  /-- An element detected by $`h_0h_5d_0`. -/
  w : map.X.Group
  /-- Its filtration. -/
  w_mem : w ∈ (filtration map.finite_X).stage 6
  /-- *Its double has filtration exactly $`7`* (table: a product with $`h_0`). -/
  two_w : 2 • w ∉ (filtration map.finite_X).stage 8
  /-- The element $`\theta_{4.5}`. -/
  theta : map.X.Group
  /-- *$`4\theta_{4.5}` is detected by $`h_0h_5d_0`* (print). -/
  four_theta : 4 • theta - w ∈ (filtration map.finite_X).stage 7

lemma two_nsmul_four_sub {A : Type*} [AddCommGroup A] {t w : A} (h : 2 ^ 3 • t = 0) :
    2 • (4 • t - w) = -((2 : ℕ) • w : A) := by
  rw [nsmul_sub, ← mul_nsmul, show 4 * 2 = 2 ^ 3 from rfl, h, zero_sub]

/-- *The group, from the hypotheses.* -/
theorem Stem45Two.nonempty_addEquiv {G : Type*} [AddCommGroup G] (H : Stem45Two G) :
    Nonempty (G ≃+ (Fin 3 → ZMod 2) × ZMod 16) := by
  let T : TopCellTable := { stem := 45, rows := stem45.rows, lifts := [], doubles := [] }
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
  have hG : Nat.card H.map.X.Group = 2 ^ 7 :=
    (TopCellTable.card_eq (T := T) (by decide +kernel) L).trans (by decide +kernel)
  have hle : Nat.card (multiples H.map.X.Group 2) ≤ 2 ^ 3 :=
    H.map.cofibreRows.card_multiples_le (h := 3) (M := 200) (by decide +kernel) hG
  have hz : 2 ^ 3 • H.theta ≠ 0 := fun h0 ↦ H.two_w <| by
    have h1 := H.raises _ _ H.four_theta
    exact neg_mem_iff.1 ((congrArg (· ∈ _) (two_nsmul_four_sub h0)).mp h1)
  exact (nonempty_addEquiv_of_tower (r := 3) (h := 3) hG hle hz).map H.map.e.symm.trans

/-- *Conditional*: the 2-primary stem $`45`, if the hypotheses hold. -/
theorem twoPrimary_stableStem_45 (H : Stem45Two (TwoPrimaryStem 45)) :
    Nonempty (TwoPrimaryStem 45 ≃+ (Fin 3 → ZMod 2) × ZMod 16) :=
  H.nonempty_addEquiv

/-- *Conditional: the whole stem $`45`*, the statement of `iwx_stable_stems_20_90.k45`. -/
theorem stableStem_45 (h : HasOddPart (StableStem 45) (ZMod 9 × ZMod 5))
    (H : Stem45Two (TwoPrimaryStem 45)) :
    Nonempty (StableStem 45 ≃+ (ZMod 2 × ZMod 2 × ZMod 2) × ZMod 16 × ZMod 9 × ZMod 5) := by
  obtain ⟨e⟩ := h.nonempty_addEquiv (twoPrimary_stableStem_45 H)
  obtain ⟨f⟩ := nonempty_pi_addEquiv (n := 3) (A := ZMod 2 × ZMod 2 × ZMod 2)
    (by simp only [Nat.card_prod, Nat.card_zmod]; norm_num)
    (fun x ↦ ZModModule.char_nsmul_eq_zero 2 x)
  exact ⟨e.trans (((f.prodCongr (AddEquiv.refl _)).prodCongr (AddEquiv.refl _)).trans
    AddEquiv.prodAssoc)⟩

/-! ## A model -/

/-- The table with the multiplications by $`2` of the model: $`3 \to 4 \to 6 \to 7`. -/
def modelTable45 : StemTable where
  stem := 45
  rows := stem45.rows
  image := stem45.image
  doubles := [(3, 1), (4, 2), (6, 1)]

/-- The chains of the model. -/
def modelChains45 : List (List ℤ × ℤ) :=
  [([3, 4, 6, 7], 3), ([5], 5), ([5], 5), ([9], 9)]

/-- *The hypotheses do not contradict each other.* The model is not the Adams spectral
sequence. -/
theorem exists_model_stem45Two :
    ∃ (G : Type) (_ : AddCommGroup G), Nonempty (Stem45Two G) := by
  have h : modelTable45.Fits := by decide +kernel
  have ha : modelTable45.Arranged modelChains45 [(0, 0), (0, 1), (0, 2)] := by decide +kernel
  have hh : modelTable45.Headed modelChains45 := by decide +kernel
  have hst (s : ℤ) : (filtration (modelCofibreMap h ha hh).finite_X).stage s =
      (modelFiltration ha.1).stage s :=
    step_realize (b := 200) (hb := by lia) (hN := h.card_late) s
  have h4 : 4 • unit modelChains45 (0, 0) = unit modelChains45 (0, 2) := by
    rw [show 4 = 2 * 2 from rfl, mul_nsmul, two_nsmul_unit, two_nsmul_unit]
  refine ⟨Model modelChains45, inferInstance, ⟨{
    map := modelCofibreMap h ha hh
    rows := hasRows_realize 45 (by lia) stem45.rows (fun x hx ↦ (h.1 x hx).1) h.card_late _
      ha.card_gr
    raises := fun s x hx ↦ (hst _).ge (doubling_model ha.1 s x ((hst s).le hx))
    w := unit modelChains45 (0, 2)
    w_mem := (hst _).ge (unit_mem ha.1 (by decide +kernel))
    two_w := fun h1 ↦ unit_not_mem ha.1 (t := 7) (by decide +kernel)
      (two_nsmul_unit (cs := modelChains45) _ ▸ (hst _).le h1)
    theta := unit modelChains45 (0, 0)
    four_theta := ?_ }⟩⟩
  exact (congrArg (· ∈ (filtration (modelCofibreMap h ha hh).finite_X).stage 7)
    (sub_eq_zero.2 h4)).mpr (zero_mem _)

end AtlasOfSpheres.Conditional
