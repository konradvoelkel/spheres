import AtlasOfSpheres.TauCeti
import AtlasOfSpheres.Theory.Conditional.KilledClasses
import AtlasOfSpheres.Theory.Conditional.ThreePrimaryRange

/-!
# The extensions at $`3`, from the one rule

*These are conditional theorems.* The inputs on extensions of the 3-primary stems, `Lift110`,
`Lifts109` and `Extensions.lifts`, follow here from maps whose image $`3` kills
(`KilledClasses.lean`). What remains assumed for each is a map, a permanent cycle of its source and
that the image of this class is not zero; the statements about elements of the homotopy group are
deduced.

* `lift110_of_killedMap`, `threePrimary_stableStem_110_of_boundary`: the stem 110.
* `lifts109_of_killedMaps`, `threePrimary_stableStem_109_of_boundary`: the stem 109.
* `extensions_of_killedClasses`: the stems 109 to 158.

## The hypotheses

Besides `PageInputs` (`ThreePrimary.lean`) and the finiteness and convergence of the spectral
sequence $`X`:

* *Stem 110.* The map is the boundary $`S/3 \to S^1`, from the stem 111; the class is a permanent
  cycle in filtration 1 whose image $`\beta_{9/8}` is not zero (Belmont–Shimomura, Lemma 4.3;
  Ravenel, Theorem 2.3.4).
* *Stem 109, first element.* The map is the product with $`\alpha_1`, from the stem 106; the class
  is $`x_{106}` in filtration 2 (Ravenel, Table A3.4, p. 369, and Theorem 2.3.3).
* *Stem 109, second element.* The map is the two boundaries $`S/(3, v_1^2) \to S/3 \to S^1`, from
  the stem 119; the class is $`\alpha_1 v_1 v_2^7` in filtration 1, with image $`\alpha_1 \beta_7`
  (Belmont–Shimomura, Lemma 5.6; Ravenel, Theorem 2.3.4).

That the two images in the stem 109 are independent is read from the table: $`\alpha_1` is injective
on $`E_2^{106,2}`. The theorem of Ravenel was read in the text of the online edition; the lemmas of
Belmont–Shimomura and Table A3.4 are as recorded in `research/conditional-inputs.md`. None of the
inputs is proved in Lean.

## Generality

The two stems, and the lists of `ThreePrimaryRange.lean`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti ConvergingStem StemSpectralSequence RankTable

/-- The table gives finite groups on the page $`2` in the stems 107 to 111. -/
lemma PageInputs.finite {E : StemSpectralSequence} (h : PageInputs E) {n : ℤ} (h1 : 107 ≤ n)
    (h2 : n ≤ 111) (s : ℤ) : Finite (E.group 2 (n, s)) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [h.order_E2 n s h1 h2, orderE2]
  have h3 : ∀ p ∈ tableE2, p.2 ≠ 0 := by decide
  cases hl : tableE2.lookup (n, s) with
  | none => exact one_ne_zero
  | some a =>
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hl
    exact h3 ((n, s), a) (e ▸ List.mem_append_right _ List.mem_cons_self)

/-- *Nothing is hit where nothing is left in the stem above*: if the page $`2` is trivial in the
stem $`n+1` below the filtration $`s - 1`, only $`0` is hit at $`(n, s)`. -/
lemma PageInputs.not_hit {E : StemSpectralSequence} (h : PageInputs E) {n s : ℤ} (h1 : 106 ≤ n)
    (h2 : n ≤ 110) (h0 : ∀ t ≤ s - 2, orderE2 (n + 1, t) = 1) {b : (E.page 2 le_rfl).X (n, s)}
    (hb : b ≠ 0) : b ∉ boundaries E (n, s) := by
  refine fun hm ↦ hb (eq_zero_of_mem_boundaries (fun r hr ↦ ?_) hm)
  have e : ((n, s) - (-1, r) : ℤ × ℤ) = (n + 1, s - r) := by
    rw [Prod.mk_sub_mk]
    congr 1
  rw [e]
  exact PageInputs.diff_eq_zero le_rfl hr (.inl
    ((h.order_E2 (n + 1) (s - r) (by lia) (by lia)).trans (h0 _ (by lia))))

/-! ## The stems 110 and 109 -/

/-- *`Lift110` from the rule.* The map is meant to be the boundary $`S/3 \to S^1`, and $`a` the class
over $`\beta_{9/8}`. -/
theorem lift110_of_killedMap {X : ConvergingStem 110} (h : PageInputs X.E) (hX : X.IsFinite)
    (f : KilledMap 3 X 1) {a : (f.source.E.page 2 le_rfl).X (f.stem, 1)}
    (ha : a ∈ permanentCycles f.source.E (f.stem, 1)) (h0 : f.map.page 1 a ≠ 0) :
    Lift110 (X.convergesTo hX (h.finite (by lia) (by lia))) := by
  have hb : (f.map.page 1 a : (X.E.page 2 le_rfl).X (110, 2)) ∉ boundaries X.E (110, 2) :=
    h.not_hit (by lia) le_rfl (fun t ht ↦ orderE2_eq_one (by
      simp only [tableE2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
        ne_eq, Prod.mk.injEq, and_true]
      lia)) h0
  exact exists_killed (X := X) (p := 3) (s := 2) hX (f.page_mem_killedClasses ha) hb

/-- *`Lifts109` from the rule.* The first map is meant to be the product with $`\alpha_1`, the second
the composite of the two boundaries from $`S/(3, v_1^2)`. -/
theorem lifts109_of_killedMaps {X : ConvergingStem 109} (h : PageInputs X.E) (hX : X.IsFinite)
    (f : KilledMap 3 X 1) (g : KilledMap 3 X 2)
    {a : (f.source.E.page 2 le_rfl).X (f.stem, 2)} {c : (g.source.E.page 2 le_rfl).X (g.stem, 1)}
    (ha : a ∈ permanentCycles f.source.E (f.stem, 2))
    (hc : c ∈ permanentCycles g.source.E (g.stem, 1))
    (h0 : f.map.page 2 a ≠ 0)
    (h1 : (g.map.page 1 c : (X.E.page 2 le_rfl).X (109, 3)) ∉
      AddSubgroup.zmultiples (f.map.page 2 a : (X.E.page 2 le_rfl).X (109, 3))) :
    Lifts109 (X.convergesTo hX (h.finite (by lia) (by lia))) := by
  have z : ∀ t : ℤ, t ≤ 3 - 2 → orderE2 (109 + 1, t) = 1 := fun t ht ↦ orderE2_eq_one (by
    simp only [tableE2, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, ne_eq,
      Prod.mk.injEq, and_true]
    lia)
  have hb : boundaries X.E (109, 3) = ⊥ := by
    refine (AddSubgroup.eq_bot_iff_forall _).2 fun b hm ↦ ?_
    by_contra hb
    exact h.not_hit (by lia) (by lia) z hb hm
  refine exists_killed_pair (X := X) (p := 3) (s := 3) hX
    (b := (f.map.page 2 a : (X.E.page 2 le_rfl).X (109, 3))) (c := g.map.page 1 c)
    (f.page_mem_killedClasses ha) (g.page_mem_killedClasses hc) (h.not_hit (by lia) (by lia) z h0)
    ?_
  rw [hb, bot_sup_eq]
  exact h1

/-- *Conditional: the 3-primary part of $`\pi^s_{110}` is $`(\mathbb{Z}/3)^2`*, with the input on
extensions replaced by a map, a permanent cycle and a class that is not zero. -/
theorem threePrimary_stableStem_110_of_boundary {X : ConvergingStem 110} (h : PageInputs X.E)
    (hX : X.IsFinite) (e : X.Group ≃+ ThreePrimaryStem 110) (f : KilledMap 3 X 1)
    {a : (f.source.E.page 2 le_rfl).X (f.stem, 1)}
    (ha : a ∈ permanentCycles f.source.E (f.stem, 1)) (h0 : f.map.page 1 a ≠ 0) :
    Nonempty (ThreePrimaryStem 110 ≃+ (Fin 2 → ZMod 3)) :=
  (nonempty_addEquiv_110 h _ (lift110_of_killedMap h hX f ha h0)).map e.symm.trans

/-- *Conditional: the 3-primary part of $`\pi^s_{109}` is $`(\mathbb{Z}/3)^3`*, with the input on
extensions replaced by two maps, two permanent cycles and two independent classes. -/
theorem threePrimary_stableStem_109_of_boundary {X : ConvergingStem 109} (h : PageInputs X.E)
    (hX : X.IsFinite) (e : X.Group ≃+ ThreePrimaryStem 109) (f : KilledMap 3 X 1)
    (g : KilledMap 3 X 2) {a : (f.source.E.page 2 le_rfl).X (f.stem, 2)}
    {c : (g.source.E.page 2 le_rfl).X (g.stem, 1)}
    (ha : a ∈ permanentCycles f.source.E (f.stem, 2))
    (hc : c ∈ permanentCycles g.source.E (g.stem, 1))
    (h0 : f.map.page 2 a ≠ 0)
    (h1 : (g.map.page 1 c : (X.E.page 2 le_rfl).X (109, 3)) ∉
      AddSubgroup.zmultiples (f.map.page 2 a : (X.E.page 2 le_rfl).X (109, 3))) :
    Nonempty (ThreePrimaryStem 109 ≃+ (Fin 3 → ZMod 3)) :=
  (nonempty_addEquiv_109 h _ (lifts109_of_killedMaps h hX f g ha hc h0 h1)).map e.symm.trans

/-! ## The stems 109 to 158 -/

/-- *`Extensions.lifts` from the rule*: it is enough that in the listed filtrations every permanent
cycle detects an element killed by $`p`. With `KilledMap.map_le_killedClasses` and
`boundaries_le_killedClasses` this is a statement about the page $`2`. -/
theorem extensions_of_killedClasses {p : ℕ} {P : StemPlan} {X : ConvergingStem P.stem}
    (hX : X.IsFinite) (h2 : ∀ s, Finite (StemSpectralSequence.group X.E 2 (P.stem, s)))
    (hl : ∀ s ∈ P.lifts, permanentCycles X.E (P.stem, s) ≤ X.killedClasses p s)
    (hsplit : P.k ≠ 0 → P.m ≠ 0 → ∃ x : X.Group, p ^ P.k • x = 0 ∧
      (filtration hX).stage (P.cyclic + 1) ⊔ .zmultiples x = ⊤) :
    Extensions p P (X.convergesTo hX h2) where
  lifts s hs := stage_le_sup_killedBy hX (hl s hs)
  split := hsplit

end AtlasOfSpheres.Conditional
