import AtlasOfSpheres.TauCeti
import AtlasOfSpheres.Theory.Conditional.RankTableCheck
import AtlasOfSpheres.Theory.Conditional.ThreePrimary
import AtlasOfSpheres.Theory.Conditional.ThreePrimaryTable

/-!
# The 3-primary stems 109 to 158, from one table

*This is a conditional theorem.* It does not prove any of the groups. It proves that they follow
from a table and from inputs on extensions; none of these is proved in Lean. Part of the table is
our own deduction and not refereed. What it rests on, and what it does not catch, is in
`research/conditional-stems.md` §15.

* `threePrimary_stem`: for each stem $`n` from 109 to 158 the 3-primary part of $`\pi^s_n` is
  $`\mathbb{Z}/3^k \oplus (\mathbb{Z}/3)^m`, with $`k` and $`m` from the list `plans3`.

## The hypotheses

There is a spectral sequence $`E` of abelian groups, meant is the Adams–Novikov spectral sequence of
the sphere at $`3`, such that

* `RangeInputs E`: the table is right for $`E` (`RankTable.Holds`): the orders on the page $`2`, the
  89 differentials that are not zero with their ranks, and 22 that are zero; and $`3` kills the page
  $`2` or the group is cyclic, place by place;
* `ConvergesTo E n π`: it converges to the 3-primary part $`\pi` of the stem $`n`;
* `Extensions 3 P C`: in the filtrations of the list the classes are detected by elements killed by
  $`3` (15 stems), and the image of $`J` splits off (7 stems with something above it).

## What is deduced

That all other differentials vanish, by degree or by $`d \circ d = 0`; the orders of all groups on
the last page; and the groups. The differentials themselves are inputs: that many of them are
products of a few printed ones with permanent cycles is not formalized. The list with the reason for
each is `research/conditional-three-primary.csv`.

## Generality

The table is for this range. The general part is `RankTable.lean`.
-/

namespace AtlasOfSpheres.Conditional

open StemSpectralSequence RankTable

/-- *The table for the stems 109 to 158.* -/
def range3 : RankTable where
  lengths := lengths3
  ranks := ranks3
  zeros := zeros3
  first := 109
  last := 158

/-- *What is assumed about the pages*: the table is right, and place by place the group on the page
$`2` is killed by $`3` or cyclic. -/
structure RangeInputs (E : StemSpectralSequence) : Prop where
  /-- The orders, the differentials that are not zero, and 22 differentials that are zero. -/
  table : range3.Holds 3 E
  /-- From filtration 2 on, $`3` kills the page $`2` except at three places. -/
  killed : ∀ n s, 109 ≤ n → n ≤ 158 → 2 ≤ s → (n, s) ∉ notKilled3 →
    ∀ g : E.group 2 (n, s), 3 • g = 0
  /-- Filtration 1 is cyclic: it is the image of $`J`. -/
  cyclic : ∀ n, 109 ≤ n → n ≤ 158 → IsAddCyclic (E.group 2 (n, 1))
  /-- The group of order 27 at $`(141, 3)` is cyclic. -/
  cyclic_141 : IsAddCyclic (E.group 2 (141, 3))

/-- The table leaves no differential open. -/
lemma complete_range3 : range3.Complete := complete_of_check (by decide +kernel)

lemma short_range3 : range3.Short 32 := by decide +kernel

/-- Every stem is read as the list says. -/
lemma fits_range3 : ∀ P ∈ plans3, range3.Fits 32 notKilled3 P := by
  have h : (plans3.all fun P ↦ range3.fitsB 32 notKilled3 P (range3.filtrations P.stem)) = true :=
    by decide +kernel
  exact fun P hP ↦ fits_of_check (by decide +kernel) (List.all_eq_true.1 h P hP)

lemma cyclic_plans3 : ∀ P ∈ plans3, 1 ≤ P.cyclic ∧ (P.k ≠ 0 → P.cyclic = 1 ∨
    (P.stem, P.cyclic) = (141, 3)) := by decide +kernel

/-- The list has each stem from 109 to 158 once. -/
lemma stems_plans3 : plans3.map StemPlan.stem = (List.range 50).map fun i ↦ (109 + i : ℤ) := by
  decide +kernel

/-- The group for any group to which the spectral sequence converges. -/
theorem RangeInputs.nonempty_addEquiv {E : StemSpectralSequence} (h : RangeInputs E) {P : StemPlan}
    (hP : P ∈ plans3) {G : Type*} [AddCommGroup G] (C : ConvergesTo E P.stem G)
    (X : Extensions 3 P C) : Nonempty (G ≃+ ZMod (3 ^ P.k) × (Fin P.m → ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h1 := fits_range3 P hP
  have h2 : 109 ≤ P.stem ∧ P.stem ≤ 158 := h1.2.2.1
  refine h.table.nonempty_addEquiv complete_range3 short_range3 h1
    (fun s hs hs' ↦ h.killed _ s h2.1 h2.2 hs hs') (cyclic_plans3 P hP).1 (fun hk ↦ ?_) C X
  rcases (cyclic_plans3 P hP).2 hk with h3 | h3
  · rw [h3]
    exact h.cyclic _ h2.1 h2.2
  · rw [h3]
    exact h.cyclic_141

/-- *Conditional: the 3-primary part of $`\pi^s_n` is $`\mathbb{Z}/3^k \oplus (\mathbb{Z}/3)^m`* for
each line $`(n, k, m)` of `plans3`, if a spectral sequence with the properties `RangeInputs`
converges to it and `Extensions` holds. The group is that of the atlas; the hypotheses are not
proved in Lean. -/
theorem threePrimary_stem {E : StemSpectralSequence} (h : RangeInputs E) {P : StemPlan}
    (hP : P ∈ plans3) (C : ConvergesTo E P.stem (ThreePrimaryStem P.stem))
    (X : Extensions 3 P C) :
    Nonempty (ThreePrimaryStem P.stem ≃+ ZMod (3 ^ P.k) × (Fin P.m → ZMod 3)) :=
  h.nonempty_addEquiv hP C X

/-! ## Stems without an input on extensions -/

/-- In 30 of the 50 stems `Extensions` asks for nothing: no filtration is listed, and the cyclic
summand or the part above it is zero. -/
lemma extensions_of_trivial {P : StemPlan} (hP : P.lifts = [] ∧ (P.k = 0 ∨ P.m = 0))
    {E : StemSpectralSequence} {G : Type*} [AddCommGroup G] (C : ConvergesTo E P.stem G) :
    Extensions 3 P C where
  lifts s hs := by simp [hP.1] at hs
  split h1 h2 := (hP.2.elim h1 h2).elim

lemma card_trivial_plans3 :
    (plans3.filter fun P ↦ P.lifts = [] ∧ (P.k = 0 ∨ P.m = 0)).length = 30 := by decide +kernel

/-- *Conditional: the 3-primary part of $`\pi^s_{141}` is $`\mathbb{Z}/27`.* No input on extensions
is needed: the whole group is in filtration 3. -/
theorem threePrimary_stableStem_141 {E : StemSpectralSequence} (h : RangeInputs E)
    (C : ConvergesTo E 141 (ThreePrimaryStem 141)) :
    Nonempty (ThreePrimaryStem 141 ≃+ ZMod 27) := by
  obtain ⟨e⟩ := threePrimary_stem h (P := ⟨141, 3, 3, 0, []⟩) (by decide) C
    (extensions_of_trivial (P := ⟨141, 3, 3, 0, []⟩) (by decide) C)
  exact ⟨e.trans AddEquiv.prodUnique⟩

/-- *Conditional: the 3-primary part of $`\pi^s_{129}` is $`\mathbb{Z}/3`.* A published theorem
implies a larger group (`research/stems-push.md` §7), so for this stem one of the hypotheses or that
theorem is wrong. -/
theorem threePrimary_stableStem_129 {E : StemSpectralSequence} (h : RangeInputs E)
    (C : ConvergesTo E 129 (ThreePrimaryStem 129)) :
    Nonempty (ThreePrimaryStem 129 ≃+ ZMod 3) := by
  obtain ⟨e⟩ := threePrimary_stem h (P := ⟨129, 1, 0, 1, []⟩) (by decide) C
    (extensions_of_trivial (P := ⟨129, 1, 0, 1, []⟩) (by decide) C)
  have : Unique (ZMod (3 ^ 0)) := inferInstanceAs (Unique (Fin 1))
  exact ⟨(e.trans AddEquiv.uniqueProd).trans (AddEquiv.piUnique fun _ : Fin 1 ↦ ZMod 3)⟩

end AtlasOfSpheres.Conditional
