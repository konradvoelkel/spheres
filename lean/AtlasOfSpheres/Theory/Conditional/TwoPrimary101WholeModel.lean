import AtlasOfSpheres.Theory.Conditional.TwoPrimary101Model
import AtlasOfSpheres.Theory.Conditional.TwoPrimary101Whole
import AtlasOfSpheres.Theory.Conditional.TwoPrimary105Model

/-!
# The hypotheses for the whole stem 101 at 2 do not contradict each other

* `exists_model_stem101TwoWhole`: all hypotheses of `Stem101TwoWhole` hold together in a model.
* `isEmpty_stem101TwoWhole_extended`: *the control.* They do not hold for the group with an element of
  order $`4` that `Stem101Two` leaves possible.

The model is not the Adams spectral sequence: $`S/2` and $`W` are the same there and have no
differentials, so the two open differentials are zero for a trivial reason.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti StemSpectralSequence WeaklyConverging ConvergingStem StemTable

/-- $`S/2` in the model: the classes that are left in the stem, without differentials. -/
def moore101 : ConvergingStem 101 := realizeOnly 101 elementary101_fit.filt

/-- The map to it: the identity on the groups. -/
def iMap101 : elementary101_fit.sphere 101 ⟶ moore101 :=
  outOf 101 elementary101_fit.filt (rowsModel 101 (otherRows rows101)) (by lia)
    (elementary101_fit.card_others 101) _

lemma diff_moore101 (r : ℤ) (hr : 2 ≤ r) (x y : ℤ × ℤ) :
    StemSpectralSequence.diff moore101.E r x y = 0 :=
  congrArg AddCommGrpCat.Hom.hom (d_realizeOnly (n := 101) (D := elementary101_fit.filt) r hr x y)

/-- The comparison in the model is with itself. -/
def toW101 : ToW moore101.E where
  W := moore101.E
  q := 𝟙 _
  diff_P r hr _ _ := diff_moore101 r hr _ _
  q_injective := fun _ _ h ↦ h
  diff_W r hr _ _ := diff_moore101 r hr _ _
  diff_W_three := diff_moore101 3 (by lia) _ _
  diff_W_seven := diff_moore101 7 (by lia) _ _
  seven a := ⟨a, (permanentCycles_realizeOnly _).ge trivial, by
    rw [sub_self, map_zero]; exact zero_mem _⟩

/-- The element on $`h_2x_{98,14}`. -/
def top101 : Model elementary101 := unit elementary101 (6, 0)

lemma iMap101_injective : Function.Injective (onPageTwo iMap101 15) := by
  have h2 : Nat.card (StemSpectralSequence.group (elementary101_fit.sphere 101).E 2 (101, 15)) =
      2 := ((elementary101_fit.hasRows 101).card_two 15).trans (by decide +kernel)
  obtain ⟨a₀, h0⟩ := elementary101_fit.exists_detects 101 (x := (6, 0)) (t := 15) (by decide)
  have h1 : DetectsAt (X := moore101) 15 (onPageTwo iMap101 15 a₀) top101 := h0.map iMap101
  have h3 : onPageTwo iMap101 15 a₀ ≠ 0 := fun hz ↦ by
    rw [hz] at h1
    have h4 := (mem_stage_succ_iff (X := moore101) (isFinite_only 101 _) h1).2 (zero_mem _)
    have h5 := (elementary101_fit.mem_filt).1 ((stage_realizeOnly 101 _ (15 + 1)).le h4)
      ⟨6, by decide⟩
    exact absurd h5 (by decide +kernel)
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have h5 : a = a₀ := ((Nat.card_eq_two_iff' (0 : StemSpectralSequence.group
    (elementary101_fit.sphere 101).E 2 (101, 15) le_rfl)).1 h2).unique hne
      fun hz ↦ h3 (hz ▸ map_zero _)
  exact h3 (h5 ▸ ha)

/-- *The hypotheses do not contradict each other.* -/
theorem exists_model_stem101TwoWhole : Nonempty (Stem101TwoWhole (Model elementary101)) := by
  have h2 : ∀ x : Model elementary101, 2 • x = 0 := fun x ↦ funext fun c ↦
    elementary101_two c (x c)
  exact ⟨{ elementary101_fit.hypotheses with
    Y := moore101
    φ := iMap101
    φ_two := fun x ↦ (congrArg (onGroups iMap101) (h2 x)).trans (map_zero _)
    φ_injective := iMap101_injective
    toW := toW101 }⟩

/-- *The control*: the other group that `Stem101Two` leaves possible does not fit. -/
theorem isEmpty_stem101TwoWhole_extended : IsEmpty (Stem101TwoWhole (Model extended101)) := by
  refine ⟨fun H ↦ ?_⟩
  have h1 : 2 • unit extended101 (0, 0) = 0 := H.equiv.symm.injective (by
    rw [map_nsmul, map_zero]
    exact H.two_nsmul_eq_zero _)
  exact absurd (congrFun h1 ⟨0, by decide⟩) (by decide +kernel)

end AtlasOfSpheres.Conditional
