import AtlasOfSpheres.Theory.Conditional.ShiftMap
import AtlasOfSpheres.Theory.Conditional.Stem110

/-!
# Conditional: the stem 105

*Conditional.* The stem $`105` is $`(\mathbb{Z}/2)^6`, if the hypotheses below hold. They are not
proved in Lean, so nothing here proves the stem.

The table of Lin, Wang and Xu has all lines of this stem, but one differential into it is open: a
$`d_{12}` or longer on the class $`C_1` in the stem $`106` and filtration $`6`. The table also does
not say whether an element is divisible by $`2`. Both are settled from other hypotheses, and these
steps are proved here:

* `CSigmaLift.permanentCycles_eq_top`: *$`C_1` is a permanent cycle.* In the cofibre of $`\sigma`
  its image detects $`\tilde\nu Y`, for $`Y` on $`h_2g_3` in the stem $`95`. After a change of
  $`Y` and a correction in higher filtration, this element comes from the sphere.
* `Stem105Two.card_eq`: hence the order is $`2^6`.
* `SigmaMultiple.map_two_nsmul`: *$`2\sigma u = 0`*, for an element $`u` of the stem $`98`. Compare
  $`2u` with its product with $`\nu`.
* `Stem105Two.permanentCycles_106_9`: $`\sigma u` lifts to $`S/2`, and the lift makes the open class
  of $`S/2` in $`(106, 9)` a permanent cycle.
* `Stem105Two.two_nsmul_eq_zero`: *no element is divisible by $`2`.* A double could only lie on the
  class in filtration $`21`; its image in $`S/2` would be zero, but nothing hits that class.

## Generality

Only this stem. The stems $`95`, $`98` and $`101` enter with facts about single positions, so their
tables are not needed.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `C2_AdamsE2_ss.csv`,
  `Csigma_AdamsE2_ss.csv` and the tables of the cofibre sequences of $`2`, $`\nu` and $`\sigma`.
* D. C. Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd ed. (online),
  Tables A3.4 and A3.5: nothing at $`3` and at $`5`.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti WeaklyConverging ConvergingStem StemSpectralSequence

/-! ## The table -/

/-- The lines of the stem $`105`. -/
def rows105 : List Row :=
  [(7, .supports 4), (8, .supports 4), (9, .supports 2), (10, .permanent), (10, .supports 2),
    (10, .supports 3), (11, .hit 2), (11, .supports 3), (13, .hit 3), (13, .supports 6),
    (14, .hit 2), (15, .supports 2), (15, .supports 3), (16, .hit 2), (16, .supports 2),
    (16, .supports 3), (17, .hit 2), (17, .hit 4), (17, .supports 3), (18, .permanent),
    (18, .permanent), (19, .supports 2), (20, .supports 2), (21, .hit 5), (21, .permanent),
    (23, .supports 2), (24, .hit 2), (24, .supports 3), (26, .supports 2), (27, .hit 2),
    (27, .supports 4), (30, .hit 2), (30, .hit 4), (31, .hit 2), (32, .hit 2), (33, .hit 4),
    (33, .supports 2), (34, .supports 2), (35, .supports 2), (36, .supports 4), (39, .supports 3),
    (42, .hit 4), (43, .hit 2), (48, .supports 2), (49, .hit 2), (50, .hit 2), (51, .hit 2),
    (52, .permanent), (53, .permanent)]

/-! ## The class $`C_1` is a permanent cycle -/

/-- *What is used about the stem $`98`.* -/
structure Stem98 where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`98`. -/
  B : ConvergingStem 98
  /-- Finiteness of the filtration (standard). -/
  finite_B : B.IsFinite
  /-- The groups on the page $`2` are finite (standard). -/
  finite_two : ∀ s, Finite (StemSpectralSequence.group B.E 2 (98, s))
  /-- *Nothing is left in these filtrations* (table). -/
  gap : ∀ s, s ∈ [(7 : ℤ), 9, 10, 12, 13] ∨ 16 ≤ s ∧ s < 50 →
    Nat.card (StemSpectralSequence.group B.E 200 (98, s)) = 1

namespace Stem98

variable (P : Stem98)

/-- The filtration of the stem. -/
abbrev F : FiniteFiltration P.B.Group := filtration P.finite_B

/-- Empty filtrations of the table give equal steps. -/
lemma stage_eq {a b : ℤ} (hab : a ≤ b)
    (h : ∀ s, a ≤ s → s < b → s ∈ [(7 : ℤ), 9, 10, 12, 13] ∨ 16 ≤ s ∧ s < 50) :
    P.F.stage a = P.F.stage b :=
  stage_eq_of_page P.finite_B P.finite_two hab fun s h1 h2 ↦
    ⟨200, by lia, P.gap s (h s h1 h2)⟩

lemma stage_7 : P.F.stage 7 = P.F.stage 8 :=
  P.stage_eq (by lia) fun s h1 h2 ↦ by
    obtain rfl : s = 7 := by lia
    simp

lemma stage_9 : P.F.stage 9 = P.F.stage 11 :=
  P.stage_eq (by lia) fun s h1 h2 ↦ by
    obtain rfl | rfl : s = 9 ∨ s = 10 := by lia
    all_goals simp

lemma stage_12 : P.F.stage 12 = P.F.stage 14 :=
  P.stage_eq (by lia) fun s h1 h2 ↦ by
    obtain rfl | rfl : s = 12 ∨ s = 13 := by lia
    all_goals simp

lemma stage_16 : P.F.stage 16 = P.F.stage 50 :=
  P.stage_eq (by lia) fun s h1 h2 ↦ .inr ⟨h1, h2⟩

end Stem98

/-- *The hypotheses for $`C_1`.* `S` is the Adams spectral sequence of the sphere in the stem
$`106`, and `σ` the multiplication by $`\sigma` on the stem $`98`. -/
structure CSigmaLift (S : ConvergingStem 106) (P : Stem98) {D : Type*} [AddCommGroup D]
    (σ : P.B.Group →+ D) where
  /-- The Adams spectral sequence of $`S` in the stem $`95` (standard). -/
  A : ConvergingStem 95
  /-- The one of the cofibre $`C\sigma` in the stem $`106` (standard). -/
  T : ConvergingStem 106
  /-- Finiteness of the filtration (standard). -/
  finite_A : A.IsFinite
  /-- Finiteness of the filtration (standard). -/
  finite_T : T.IsFinite
  /-- The map $`i \colon S \to C\sigma` (standard). -/
  i : S ⟶ T
  /-- The map to the top cell, $`C\sigma \to S^8` (standard). -/
  q : ShiftMap T P.B 0
  /-- The product with $`\tilde\nu \in \pi_{11}(C\sigma)` over $`\nu`, of filtration $`1`
  (standard; it exists because $`\sigma\nu = 0`). Followed by `q` it is the product with
  $`\nu`. -/
  nuTilde : ShiftMap A T 1
  /-- Exactness (standard). -/
  exact : ∀ y, q.hom y = 0 → ∃ z, onGroups i z = y
  /-- Exactness (standard). -/
  σ_q : ∀ y, σ (q.hom y) = 0
  /-- The stem $`98` of the cofibre of $`\nu`. -/
  N : Type
  [groupN : AddCommGroup N]
  /-- The map $`S \to C\nu` in the stem $`98`. -/
  j : P.B.Group →+ N
  /-- It is zero on the multiples of $`\nu` (standard). -/
  j_nu : ∀ y, j (q.hom (nuTilde.hom y)) = 0
  /-- *An element of filtration exactly $`8` is not zero in $`C\nu`* (table: the row of
  $`h_2x_{95,7}`, with jump $`1`). -/
  j_eight : ∀ x ∈ P.F.stage 8, x ∉ P.F.stage 9 → j x ≠ 0
  /-- The class $`h_2g_3`. -/
  g : (A.E.page 2 le_rfl).X (95, 5)
  /-- *It is a permanent cycle* (ours, by comparison with $`\mathbb{C}` and the cofibre of
  $`\tau`). -/
  g_mem : g ∈ permanentCycles A.E (95, 5)
  /-- $`h_2 \cdot h_2g_3 = 0` (product in Ext). -/
  h2_g : q.page (5 + 1) (nuTilde.page 5 g) = 0
  /-- *Its image $`i(C_1)` in $`C\sigma` is not hit* (table). -/
  g_not_hit : nuTilde.page 5 g ∉ boundaries T.E (106, 5 + 1)
  /-- An element on the class $`h_1x_{94,8}` in filtration $`9`. -/
  y : A.Group
  /-- It has this filtration; the class is a permanent cycle (ours, as for $`h_2g_3`). -/
  y_mem : y ∈ (filtration finite_A).stage 9
  /-- *Its product with $`\nu` has filtration at least $`11`* (ours). -/
  nu_y_mem : q.hom (nuTilde.hom y) ∈ P.F.stage 11
  /-- *and exactly $`11`* (ours, by a $`d_3` in $`C\nu`). -/
  nu_y_not_mem : q.hom (nuTilde.hom y) ∉ P.F.stage 12
  /-- One class is left in $`(98, 11)` (table). -/
  card_eleven : ∀ r (_ : 2 ≤ r), 7 ≤ r →
    Nat.card (StemSpectralSequence.group P.B.E r (98, 11)) = 2
  /-- *A multiple of $`\nu` in filtration $`14` lies on a class that comes from $`C\sigma`* (ours,
  by weights over $`\mathbb{C}`; table). -/
  fourteen : ∀ x, q.hom (nuTilde.hom x) ∈ P.F.stage 14 →
    ∃ a ∈ permanentCycles T.E (106, 14), DetectsAt (14 + 0) (q.page 14 a) (q.hom (nuTilde.hom x))
  /-- *Every permanent cycle in $`(98, 15)` comes from $`C\sigma`* (table). -/
  fifteen : ∀ b ∈ permanentCycles P.B.E (98, 15 + 0), ∃ a ∈ permanentCycles T.E (106, 15),
    q.page 15 a = b
  /-- *On $`F^{50}` the product with $`\sigma` is injective* (table: a row with jump $`2`; the image
  of $`J`). -/
  fifty : ∀ x ∈ P.F.stage 50, σ x = 0 → x = 0

namespace CSigmaLift

attribute [instance] groupN

variable {S : ConvergingStem 106} {P : Stem98} {D : Type*} [AddCommGroup D]
  {σ : P.B.Group →+ D} (K : CSigmaLift S P σ)
include K

/-- The product with $`\nu`. -/
def nu : K.A.Group →+ P.B.Group := K.q.hom.comp K.nuTilde.hom

/-- *Two elements of filtration exactly $`11` differ by one of filtration $`12`*. -/
lemma sub_mem_12 {x : P.B.Group} (hx : x ∈ P.F.stage 11) (hx' : x ∉ P.F.stage 12) :
    x - K.nu K.y ∈ P.F.stage 12 := by
  have hc : Nat.card (P.F.Gr 11) = 2 :=
    (convergesTo P.finite_B P.finite_two).card_gr (r₁ := 7) K.card_eleven
  exact P.F.sub_mem_of_card_eq_two hc hx hx' K.nu_y_mem K.nu_y_not_mem

/-- *After a change of $`Y` the product with $`\nu` has filtration $`14`.* -/
theorem exists_mem_14 : ∃ Y, K.nuTilde.hom Y ∈ (filtration K.finite_T).stage 6 ∧
    K.nuTilde.hom Y ∉ (filtration K.finite_T).stage 7 ∧ K.nu Y ∈ P.F.stage 14 := by
  obtain ⟨Y, hY⟩ := Detects.exists_of_mem (X := K.A) (x := (95, 5)) (Set.mem_singleton _) K.g_mem
  have hT : DetectsAt (5 + 1) (K.nuTilde.page 5 K.g) (K.nuTilde.hom Y) := K.nuTilde.detects hY
  have h6 : K.nuTilde.hom Y ∈ (filtration K.finite_T).stage 6 :=
    ConvergingStem.mem_stage K.finite_T hT
  have h7 : K.nuTilde.hom Y ∉ (filtration K.finite_T).stage 7 := fun h ↦
    K.g_not_hit ((mem_stage_succ_iff K.finite_T hT).1 h)
  -- the product has filtration 7, hence 8, hence 9, hence 11
  have h1 : K.nu Y ∈ P.F.stage 7 := K.q.mem_stage_succ P.finite_B hT K.h2_g
  rw [P.stage_7] at h1
  have h2 : K.nu Y ∈ P.F.stage 9 := by_contra fun h ↦ K.j_eight _ h1 h (K.j_nu Y)
  rw [P.stage_9] at h2
  by_cases h3 : K.nu Y ∈ P.F.stage 12
  · exact ⟨Y, h6, h7, P.stage_12 ▸ h3⟩
  · have h4 : K.nuTilde.hom K.y ∈ (filtration K.finite_T).stage 7 :=
      (filtration K.finite_T).antitone (by lia : (7 : ℤ) ≤ 9 + 1)
        (K.nuTilde.mem_stage K.finite_A K.finite_T K.y_mem)
    refine ⟨Y - K.y, ?_, fun h ↦ h7 ?_, ?_⟩
    · rw [map_sub]
      exact sub_mem h6 ((filtration K.finite_T).antitone (by lia : (6 : ℤ) ≤ 7) h4)
    · rw [map_sub] at h
      simpa using add_mem h h4
    · rw [map_sub, ← P.stage_12]
      exact K.sub_mem_12 h2 h3

/-- *Then it is the image of an element of filtration $`14` of $`C\sigma`.* -/
theorem exists_eq {Y : K.A.Group} (h : K.nu Y ∈ P.F.stage 14) :
    ∃ y ∈ (filtration K.finite_T).stage 14, K.q.hom y = K.nu Y := by
  obtain ⟨a, ha, hd⟩ := K.fourteen Y h
  obtain ⟨y₁, h1, h1'⟩ := K.q.exists_sub_mem K.finite_T P.finite_B (s := 14) hd ⟨a, ha, rfl⟩
  obtain ⟨y₂, h2, h2'⟩ := K.q.exists_sub_mem_of_forall K.finite_T P.finite_B (s := 15) h1'
    K.fifteen
  have h3 : K.nu Y - K.q.hom y₁ - K.q.hom y₂ ∈ P.F.stage 50 := P.stage_16.le h2'
  have h4 := K.fifty _ h3 (by
    rw [map_sub, map_sub, K.σ_q, K.σ_q, show σ (K.nu Y) = 0 from K.σ_q _, sub_zero, sub_zero])
  refine ⟨y₁ + y₂, add_mem h1 ((filtration K.finite_T).antitone (by lia : (14 : ℤ) ≤ 15) h2), ?_⟩
  rw [map_add, eq_comm, ← sub_eq_zero, ← sub_sub]
  exact h4

/-- *$`C_1` is a permanent cycle*, if it is the only class in its position and there is nothing
below it. -/
theorem permanentCycles_eq_top (hS : S.IsFinite)
    (hf : ∀ s, Finite (StemSpectralSequence.group S.E 2 (106, s)))
    (h0 : ∀ s, 0 ≤ s → s < 6 → Nat.card (StemSpectralSequence.group S.E 2 (106, s)) = 1)
    (h6 : Nat.card (StemSpectralSequence.group S.E 2 (106, 6)) = 2) :
    permanentCycles S.E (106, 6) = ⊤ := by
  obtain ⟨Y, hY, hY', h⟩ := K.exists_mem_14
  obtain ⟨y, hy, he⟩ := K.exists_eq h
  obtain ⟨z, hz⟩ := K.exact (K.nuTilde.hom Y - y) (by
    rw [map_sub, he]
    exact sub_self _)
  have hy7 := (filtration K.finite_T).antitone (by lia : (7 : ℤ) ≤ 14) hy
  refine permanentCycles_eq_top_of_mem hS h6 (y := z) ?_ fun h7 ↦ hY' ?_
  · rw [← stage_eq_of_page hS hf (by lia : (0 : ℤ) ≤ 6) fun s h1 h2 ↦ ⟨2, le_rfl, h0 s h1 h2⟩,
      (filtration hS).stage_zero]
    trivial
  · obtain ⟨a, ha⟩ := exists_detectsAt hS h7
    have h1 : onGroups K.i z ∈ (filtration K.finite_T).stage 7 :=
      ConvergingStem.mem_stage K.finite_T (ha.map K.i)
    rw [hz] at h1
    simpa using add_mem h1 hy7

end CSigmaLift

/-! ## An element of order 2 on the class in filtration 10 -/

/-- *The hypotheses for $`2\sigma u = 0`*, for an element $`u` on $`h_2x_{95,7}` in the stem
$`98`. -/
structure SigmaMultiple (P : Stem98) {D : Type*} [AddCommGroup D] (σ : P.B.Group →+ D) where
  /-- The Adams spectral sequence of $`S` in the stem $`101` (standard). -/
  C : ConvergingStem 101
  /-- The product with $`\nu` (standard). -/
  ν : ShiftMap P.B C 1
  /-- The element $`u`. -/
  u : P.B.Group
  /-- $`2u` has filtration at least $`10` ($`h_0h_2x_{95,7} = 0`). -/
  two_u_mem : 2 • u ∈ P.F.stage 10
  /-- *$`2\nu u = 0`* (table: lifts of the classes of the stem $`101` to $`S/2`). -/
  nu_u : 2 • ν.hom u = 0
  /-- *An element of filtration exactly $`11` has a product with $`\nu` that is not zero* (table: a
  row with jump $`3`). -/
  nu_eleven : ∀ b ∈ P.F.stage 11, b ∉ P.F.stage 12 → ν.hom b ≠ 0
  /-- The class $`e_0gA` in filtration $`14`. -/
  c : (P.B.E.page 2 le_rfl).X (98, 14)
  /-- The element $`e = \bar\kappa\{e_0A\}`. -/
  e : P.B.Group
  /-- The class detects it (product in Ext). -/
  detects_e : DetectsAt 14 c e
  /-- *In filtration $`14` the product with $`h_2` sees every class but this one* (product in Ext;
  table of the stem $`101`). -/
  nu_fourteen : ∀ b ∈ permanentCycles P.B.E (98, 14), ν.page 14 b ∈ boundaries C.E (101, 14 + 1) →
    b ∈ boundaries P.B.E (98, 14) ∨ b - c ∈ boundaries P.B.E (98, 14)
  /-- The elements that go to zero in the $`K(1)`-local sphere. -/
  K : AddSubgroup P.B.Group
  /-- $`u` is one (ours). -/
  u_mem : u ∈ K
  /-- $`e` is one, because $`\bar\kappa` is (standard). -/
  e_mem : e ∈ K
  /-- $`\sigma e = 0`, because $`\sigma\bar\kappa = 0`: the stem $`27` has no such element
  (print). -/
  σ_e : σ e = 0
  /-- *On the part of `K` in filtration $`15` the product with $`\sigma` is zero* (table for
  $`C\sigma`). -/
  σ_K : ∀ b ∈ K, b ∈ P.F.stage 15 → σ b = 0

/-- *$`2\sigma u = 0`.* Proof: $`\nu(2u) = 0`, so $`2u` has filtration $`14` and there it is zero or
on the class of $`e`. So $`2u` or $`2u - e` lies in the part of `K` in filtration $`15`. -/
theorem SigmaMultiple.map_two_nsmul {P : Stem98} {D : Type*} [AddCommGroup D]
    {σ : P.B.Group →+ D} (M : SigmaMultiple P σ) (hC : M.C.IsFinite) : 2 • σ M.u = 0 := by
  have h0 : M.ν.hom (2 • M.u) = 0 := (map_nsmul _ _ _).trans M.nu_u
  have h1 : 2 • M.u ∈ P.F.stage 11 := by
    rw [← P.stage_9]
    exact P.F.antitone (by lia : (9 : ℤ) ≤ 10) M.two_u_mem
  have h2 : 2 • M.u ∈ P.F.stage 14 := by
    rw [← P.stage_12]
    exact by_contra fun h ↦ M.nu_eleven _ h1 h h0
  obtain ⟨b, hb⟩ := exists_detectsAt P.finite_B h2
  have h3 : M.ν.page 14 b ∈ boundaries M.C.E (101, 14 + 1) := by
    refine (mem_stage_succ_iff hC (M.ν.detects hb)).1 ?_
    rw [h0]
    exact zero_mem _
  have h4 : 2 • M.u ∈ M.K := nsmul_mem M.u_mem 2
  rw [← map_nsmul]
  rcases M.nu_fourteen b (mem_permanentCycles hb) h3 with h5 | h5
  · exact M.σ_K _ h4 ((mem_stage_succ_iff P.finite_B hb).2 h5)
  · have h6 := M.σ_K _ (sub_mem h4 M.e_mem)
      ((mem_stage_succ_iff P.finite_B (Detects.sub hb M.detects_e)).2 h5)
    rwa [map_sub, M.σ_e, sub_zero] at h6

/-! ## The stem at 2 -/

/-- *The hypotheses for the stem $`105` at $`2`.* -/
structure Stem105Two (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`105`. -/
  S : ConvergingStem 105
  /-- The same, converging in the stem $`106`. -/
  S' : ConvergingStem 106
  /-- It is the same spectral sequence. -/
  E_eq : S'.E = S.E
  /-- Finiteness of the filtration (standard). -/
  finite_S : S.IsFinite
  /-- Finiteness of the filtration (standard). -/
  finite_S' : S'.IsFinite
  /-- The limit is $`G`. -/
  equiv : S.Group ≃+ G
  /-- $`2` raises the filtration (standard). -/
  raises : ∀ s, ∀ x ∈ (filtration finite_S).stage s, 2 • x ∈ (filtration finite_S).stage (s + 1)
  /-- The basis of the page $`2` (table). -/
  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (105, s)) =
    2 ^ rows105.countP (·.1 = s)
  /-- The differentials out of the stem (table). -/
  card_out : ∀ r (hr : 2 ≤ r) s, Nat.card (StemSpectralSequence.diff S.E r (105, s)
    (104, s + r)).range = 2 ^ rows105.count (s, .supports r)
  /-- The differentials into the stem, but for the open one: a $`d_r` out of $`(106, 6)` with
  $`r \geq 12` (table). -/
  card_in : ∀ r (hr : 2 ≤ r) s, ¬ (s - r = 6 ∧ 12 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (106, s - r) (105, s)).range =
      2 ^ rows105.count (s, .hit r)
  /-- The groups of the stem $`106` on the page $`2` are finite (standard). -/
  finite_106 : ∀ s, Finite (StemSpectralSequence.group S'.E 2 (106, s))
  /-- Nothing below the filtration $`6` in the stem $`106` (table). -/
  card_106_low : ∀ s, 0 ≤ s → s < 6 → Nat.card (StemSpectralSequence.group S'.E 2 (106, s)) = 1
  /-- One class $`C_1` in filtration $`6` (table). -/
  card_106_6 : Nat.card (StemSpectralSequence.group S'.E 2 (106, 6)) = 2
  /-- The stem $`98`. -/
  P : Stem98
  /-- The product with $`\sigma` (standard). -/
  σ : P.B.Group →+ S.Group
  /-- The facts for $`C_1`. -/
  lift : CSigmaLift S' P σ
  /-- The facts for $`2\sigma u = 0`. -/
  double : SigmaMultiple P σ
  /-- Finiteness of the filtration (standard). -/
  finite_C : double.C.IsFinite
  /-- The class in filtration $`10`. -/
  c : (S.E.page 2 le_rfl).X (105, 10)
  /-- *It detects $`\sigma u`* (table: a row with jump $`1`). -/
  detects_c : DetectsAt 10 c (σ double.u)
  /-- The Adams spectral sequence of $`S/2` (standard), converging in the stem $`105`. -/
  M : ConvergingStem 105
  /-- The same, converging in the stem $`106`. -/
  M' : ConvergingStem 106
  /-- It is the same spectral sequence. -/
  EM_eq : M'.E = M.E
  /-- Finiteness of the filtration (standard). -/
  finite_M' : M'.IsFinite
  /-- The map $`i \colon S \to S/2` (standard). -/
  i : S ⟶ M
  /-- The same in the stem $`106`. -/
  i' : S' ⟶ M'
  /-- The map to the top cell, $`S/2 \to S^1` (standard). -/
  q : ShiftMap M' S 0
  /-- Exactness (standard). -/
  i_two : ∀ y, onGroups i (2 • y) = 0
  /-- Exactness (standard). -/
  exact : ∀ y, 2 • y = 0 → ∃ x, q.hom x = y
  /-- Exactness (standard). -/
  q_i : ∀ z, q.hom (onGroups i' z) = 0
  /-- *No class of $`S/2` in $`(106, 10)` lies over the class in filtration $`10`* ($`h_0c \neq 0`
  in Ext). -/
  not_over : ∀ a, q.page 10 a ≠ c
  /-- $`C_1` does not go to zero ($`C_1` is not a multiple of $`h_0`). -/
  i_injective : Function.Injective (onPageTwo i' 6)
  /-- The groups of $`S/2` on the page $`2` are finite (standard). -/
  finite_M_106 : ∀ s, Finite (StemSpectralSequence.group M'.E 2 (106, s))
  /-- Nothing in $`S/2` below the filtration $`6` and in filtration $`7` (table). -/
  card_M_low : ∀ s, s < 8 → s ≠ 6 →
    Nat.card (StemSpectralSequence.group M'.E 2 (106, s)) = 1
  /-- One class in filtration $`6` (table). -/
  card_M_6 : Nat.card (StemSpectralSequence.group M'.E 2 (106, 6)) = 2
  /-- In filtration $`8` one class is hit by a $`d_2` and the other supports one (table). -/
  card_M_8 : Nat.card (StemSpectralSequence.group M'.E 3 (106, 8)) = 1
  /-- One class in filtration $`9`; its differentials are open from $`d_7` on (table). -/
  card_M_9 : Nat.card (StemSpectralSequence.group M'.E 2 (106, 9)) = 2
  /-- The elements that go to zero in the $`K(1)`-local sphere. -/
  K : AddSubgroup S.Group
  /-- *Every double is one*: the rest of the stem is killed by $`2` (print, Adams). -/
  two_mem : ∀ y, 2 • y ∈ K
  /-- *In filtration $`22` there is none*: the classes in $`52` and $`53` are the image of $`J` and
  its like (print). -/
  K_inf : ∀ y ∈ K, y ∈ (filtration finite_S).stage 22 → y = 0
  /-- *In filtration $`21` the map to $`S/2` sees every class*, up to what is hit by a $`d_r` with
  $`r < 12` (tables for $`S` and $`S/2`, and the row of the map, of jump $`0`). -/
  not_hit : ∀ b ∈ permanentCycles S.E (105, 21), b ∉ boundaries S.E (105, 21) →
    onPageTwo i 21 b ∉ boundariesAt M.E (105, 21) 12 (by lia)

namespace Stem105Two

variable {G : Type*} [AddCommGroup G] (H : Stem105Two G)
include H

/-- The filtration of the stem. -/
abbrev F : FiniteFiltration H.S.Group := filtration H.finite_S

/-- $`C_1` is a permanent cycle. -/
theorem permanentCycles_106_6 : permanentCycles H.S'.E (106, 6) = ⊤ :=
  H.lift.permanentCycles_eq_top H.finite_S' H.finite_106 H.card_106_low H.card_106_6

/-- *The table with the open differential filled in.* -/
theorem hasRows : HasRows H.S.E 105 rows105 where
  card_two := H.card_two
  card_out := H.card_out
  card_in r hr s := by
    by_cases h : s - r = 6 ∧ 12 ≤ r
    · obtain ⟨h6, h12⟩ := h
      have h1 : permanentCycles H.S.E (106, 6) = ⊤ := H.E_eq ▸ H.permanentCycles_106_6
      obtain rfl : s = 6 + r := by lia
      have h2 : StemSpectralSequence.diff H.S.E r (106, 6 + r - r) (105, 6 + r) = 0 := by
        rw [h6]
        exact diff_eq_zero_of_permanentCycles h1 hr
      refine (congrArg (fun f : _ →+ _ ↦ Nat.card f.range) h2).trans ?_
      rw [AddMonoidHom.range_zero, AddSubgroup.card_bot, List.count_eq_zero.2, pow_zero]
      intro hm
      have : ∀ x ∈ rows105, ∀ t ∈ x.2.length?, t < 12 := by decide +kernel
      exact absurd (this _ hm r rfl) (by lia)
    · exact H.card_in r hr s h

/-- The orders of the quotients of the filtration. -/
lemma card_gr (s : ℤ) : Nat.card (H.F.Gr s) = 2 ^ rows105.count (s, .permanent) :=
  H.hasRows.card_gr (b := 200) (by decide +kernel) (by decide +kernel)
    (convergesTo H.finite_S H.hasRows.finite) s

/-- Filtrations without a permanent line. -/
lemma stage_eq {a b : ℤ} (hab : a ≤ b)
    (h : ∀ x ∈ rows105, x.2 = .permanent → x.1 < a ∨ b ≤ x.1) : H.F.stage a = H.F.stage b :=
  H.F.stage_eq hab fun s h1 h2 ↦ by
    rw [H.card_gr, List.count_eq_zero.2, pow_zero]
    intro hm
    have := h _ hm rfl
    simp only at this
    lia

/-- $`F^{54} = 0`. -/
lemma stage_54 : H.F.stage 54 = ⊥ :=
  H.F.stage_eq_bot fun s hs ↦ by
    rw [H.card_gr, List.count_eq_zero.2 fun hx ↦ ?_, pow_zero]
    have : ∀ x ∈ rows105, x.2 = .permanent → x.1 < 54 := by decide +kernel
    exact absurd (this _ hx rfl) (by simpa using hs)

/-- *The order* is $`2^6`. -/
theorem card_eq : Nat.card H.S.Group = 2 ^ 6 := by
  rw [H.F.card_eq_prod (N := 54) H.stage_54]
  simp only [H.card_gr]
  decide +kernel

/-- Nothing hits the filtration $`10`. -/
lemma diff_in_10 {r : ℤ} (hr : 2 ≤ r) :
    StemSpectralSequence.diff H.S.E r ((105, 10) - (-1, r)) (105, 10) = 0 := by
  have he : ((105, 10) : ℤ × ℤ) - (-1, r) = (105 + 1, 10 - r) := by
    ext <;> simp
  rw [he]
  by_contra hd
  refine card_range_ne_one hd ((H.hasRows.card_in r hr 10).trans ?_)
  rw [List.count_eq_zero.2 fun hm ↦ ?_, pow_zero]
  have : ∀ x ∈ rows105, x.1 = 10 → x.2 = .permanent ∨ x.2 = .supports 2 ∨ x.2 = .supports 3 := by
    decide +kernel
  simpa using this _ hm rfl

/-- *The element $`\sigma u` has filtration exactly $`10`.* -/
lemma sigma_u_not_mem : H.σ H.double.u ∉ H.F.stage 11 := fun h ↦ by
  have h1 := (mem_stage_succ_iff H.finite_S H.detects_c).1 h
  have h2 : H.c = 0 := eq_zero_of_mem_boundaries (fun r hr ↦ H.diff_in_10 hr) h1
  exact H.not_over 0 ((map_zero _).trans h2.symm)

/-- The class of $`S/2` over $`C_1` is a permanent cycle. -/
theorem permanentCycles_M_6 : permanentCycles H.M'.E (106, 6) = ⊤ := by
  obtain ⟨a, ha⟩ : ∃ a : (H.S'.E.page 2 le_rfl).X (106, 6), a ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton (StemSpectralSequence.group H.S'.E 2 (106, 6)) :=
      ⟨fun x y ↦ (h x).trans (h y).symm⟩
    have := H.card_106_6
    rw [Nat.card_unique] at this
    exact absurd this (by decide)
  have h1 : a ∈ permanentCycles H.S'.E (106, 6) := by
    rw [H.permanentCycles_106_6]
    trivial
  obtain ⟨z, hz⟩ := Detects.exists_of_mem (X := H.S') (x := (106, 6)) (Set.mem_singleton _) h1
  have h2 : DetectsAt (X := H.M') 6 (onPageTwo H.i' 6 a) (onGroups H.i' z) := hz.map H.i'
  exact StemSpectralSequence.permanentCycles_eq_top H.card_M_6 (mem_permanentCycles h2)
    fun h0 ↦ ha (H.i_injective (h0.trans (map_zero _).symm))

/-- *The open class of $`S/2` in $`(106, 9)` is a permanent cycle.* Proof: $`\sigma u` has order
$`2`, so it lifts to $`S/2`. The lift does not have filtration $`10`, and after a correction by the
element on $`C_1` it has filtration $`9`. -/
theorem permanentCycles_106_9 : permanentCycles H.M'.E (106, 9) = ⊤ := by
  let D := filtration H.finite_M'
  -- no lift has filtration 10
  have h10 : ∀ x ∈ D.stage 10, H.q.hom x ≠ H.σ H.double.u := fun x hx h ↦ by
    obtain ⟨a, ha⟩ := exists_detectsAt H.finite_M' hx
    let b : (H.S.E.page 2 le_rfl).X (105, 10) := H.q.page 10 a
    have h1 : DetectsAt (X := H.S) 10 b (H.σ H.double.u) := h ▸ H.q.detects ha
    have h2 : DetectsAt (X := H.S) 10 (b - H.c) 0 := by
      have := Detects.sub h1 H.detects_c
      rwa [sub_self] at this
    have h3 := (mem_stage_succ_iff H.finite_S h2).1 (zero_mem _)
    refine H.not_over a (sub_eq_zero.1 (eq_zero_of_mem_boundaries (fun r hr ↦ H.diff_in_10 hr) h3))
  obtain ⟨x, hx⟩ := H.exact _ (H.double.map_two_nsmul H.finite_C)
  have h6 : x ∈ D.stage 6 := by
    rw [← stage_eq_of_page H.finite_M' H.finite_M_106 (by lia : (0 : ℤ) ≤ 6) fun s h1 h2 ↦
      ⟨2, le_rfl, H.card_M_low s (by lia) (by lia)⟩, D.stage_zero]
    trivial
  have h79 : D.stage 7 = D.stage 9 :=
    stage_eq_of_page H.finite_M' H.finite_M_106 (by lia) fun s h1 h2 ↦ by
      obtain rfl | rfl : s = 7 ∨ s = 8 := by lia
      · exact ⟨2, le_rfl, H.card_M_low 7 (by lia) (by lia)⟩
      · exact ⟨3, by lia, H.card_M_8⟩
  -- a lift of filtration 7
  obtain ⟨x', h7, hx'⟩ : ∃ x' ∈ D.stage 7, H.q.hom x' = H.σ H.double.u := by
    obtain ⟨b, hb⟩ := exists_detectsAt H.finite_M' h6
    obtain ⟨a, rfl⟩ : ∃ a, onPageTwo H.i' 6 a = b := by
      have : Finite (StemSpectralSequence.group H.M'.E 2 (106, 6)) := H.finite_M_106 6
      exact ((Nat.bijective_iff_injective_and_card (onPageTwo H.i' 6)).2
        ⟨H.i_injective, H.card_106_6.trans H.card_M_6.symm⟩).2 b
    have ha : a ∈ permanentCycles H.S'.E (106, 6) := by
      rw [H.permanentCycles_106_6]
      trivial
    obtain ⟨z, hz⟩ := Detects.exists_of_mem (X := H.S') (x := (106, 6)) (Set.mem_singleton _) ha
    have h2 : DetectsAt (X := H.M') 6 (onPageTwo H.i' 6 a) (onGroups H.i' z) := hz.map H.i'
    refine ⟨x - onGroups H.i' z, ?_, by rw [map_sub, H.q_i, sub_zero, hx]⟩
    refine (mem_stage_succ_iff H.finite_M' (Detects.sub hb h2)).2 ?_
    rw [sub_self]
    exact zero_mem _
  exact permanentCycles_eq_top_of_mem H.finite_M' H.card_M_9 (h79 ▸ h7) fun h ↦ h10 _ h hx'

/-- *Nothing hits the filtration $`21` of $`S/2` from the page $`12` on.* The sources would lie in
filtration at most $`9` of the stem $`106`. -/
theorem boundaries_M_21 :
    boundaries H.M.E (105, 21) = boundariesAt H.M.E (105, 21) 12 (by lia) := by
  refine boundaries_eq _ fun r hr h12 ↦ ?_
  have hp : ∀ s, s ≤ 9 → s = 21 - r →
      StemSpectralSequence.diff H.M'.E r (106, s) (105, 21) = 0 := by
    intro s hs hsr
    have ht : (105, 21) = ((106, s) : ℤ × ℤ) + (-1, r) := by
      ext <;> simp
      lia
    by_cases h6 : s = 6
    · subst h6
      rw [ht]
      exact diff_eq_zero_of_permanentCycles H.permanentCycles_M_6 hr
    by_cases h9 : s = 9
    · subst h9
      rw [ht]
      exact diff_eq_zero_of_permanentCycles H.permanentCycles_106_9 hr
    refine eq_zero_of_card_eq_one _ (.inl ?_)
    by_cases h8 : s = 8
    · subst h8
      exact card_eq_one_of_le (by lia) (by lia) H.card_M_8
    exact card_eq_one_of_le le_rfl hr (H.card_M_low s (by lia) h6)
  have := hp (21 - r) (by lia) rfl
  rw [H.EM_eq] at this
  have he : ((105, 21) : ℤ × ℤ) - (-1, r) = (106, 21 - r) := by
    ext <;> simp
  rw [he]
  exact this

/-- *No element is divisible by $`2`*, but zero. Proof: up to $`\sigma u`, which has order $`2`,
every element has filtration $`18`, so its double has filtration $`19`, hence $`21`. If it is not
zero, its class is not hit, and neither is the image in $`S/2`; but $`i(2y) = 0`. -/
theorem two_nsmul_eq_zero (y : H.S.Group) : 2 • y = 0 := by
  have h10 : y ∈ H.F.stage 10 := by
    rw [← H.stage_eq (by lia : (0 : ℤ) ≤ 10) (by decide +kernel), H.F.stage_zero]
    trivial
  -- a representative of filtration 18 with the same double
  obtain ⟨x, hx, hd⟩ : ∃ x ∈ H.F.stage 11, 2 • x = 2 • y := by
    by_cases h11 : y ∈ H.F.stage 11
    · exact ⟨y, h11, rfl⟩
    refine ⟨y - H.σ H.double.u, ?_, by
      rw [smul_sub, H.double.map_two_nsmul H.finite_C, sub_zero]⟩
    have hc : Nat.card (H.F.Gr 10) = 2 := (H.card_gr 10).trans (by decide +kernel)
    have hz : H.σ H.double.u ∈ H.F.stage 10 := ConvergingStem.mem_stage H.finite_S H.detects_c
    exact H.F.sub_mem_of_card_eq_two hc h10 h11 hz H.sigma_u_not_mem
  rw [H.stage_eq (by lia : (11 : ℤ) ≤ 18) (by decide +kernel)] at hx
  have h21 := H.raises 18 x hx
  rw [show (18 : ℤ) + 1 = 19 from rfl,
    H.stage_eq (by lia : (19 : ℤ) ≤ 21) (by decide +kernel), hd] at h21
  by_contra h0
  obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S h21
  have hnb : b ∉ boundaries H.S.E (105, 21) := fun h ↦
    h0 (H.K_inf _ (H.two_mem y) ((mem_stage_succ_iff H.finite_S hb).2 h))
  have h1 := H.not_hit b (mem_permanentCycles hb) hnb
  rw [← H.boundaries_M_21] at h1
  exact ConvergingStem.not_two_dvd H.i H.i_two hb h1 ⟨y, rfl⟩

/-- *The group*: $`(\mathbb{Z}/2)^6`. -/
theorem nonempty_addEquiv : Nonempty (G ≃+ (Fin 6 → ZMod 2)) :=
  (nonempty_addEquiv_of_card H.card_eq H.two_nsmul_eq_zero).map H.equiv.symm.trans

end Stem105Two

/-! ## The stem -/

/-- *Conditional: the 2-primary part of $`\pi^s_{105}` is $`(\mathbb{Z}/2)^6`*, if the hypotheses
`Stem105Two` hold. -/
theorem twoPrimary_stableStem_105 (H : Stem105Two (TwoPrimaryStem 105)) :
    Nonempty (TwoPrimaryStem 105 ≃+ (Fin 6 → ZMod 2)) := H.nonempty_addEquiv

/-- The stem $`105` has nothing at $`3` (Ravenel, 2nd ed., Table A3.4, p. 369). -/
def NoThree105 : Prop := ∀ x : StableStem 105, 3 • x = 0 → x = 0

/-- *Conditional: the stem $`105` is $`(\mathbb{Z}/2)^6`*, if the hypotheses at $`2` hold and no
other prime occurs. None of them is proved in Lean. -/
theorem stableStem_105 (h₀ : OnlyTwoAndThree (StableStem 105))
    (h₃ : NoThree105) (H : Stem105Two (TwoPrimaryStem 105)) :
    Nonempty (StableStem 105 ≃+ (Fin 6 → ZMod 2)) := by
  obtain ⟨e⟩ := nonempty_addEquiv_prod_primaryComponent
    (addOrderOf_stableStem_ne_zero (by norm_num)) h₀
  obtain ⟨e₂⟩ := twoPrimary_stableStem_105 H
  have h : Subsingleton (ThreePrimaryStem 105) := by
    refine ⟨fun a b ↦ ?_⟩
    have h1 : ∀ c : ThreePrimaryStem 105, c = 0 := by
      rintro ⟨c, k, hc⟩
      refine Subtype.ext ?_
      change c = 0
      induction k generalizing c with
      | zero => simpa using hc
      | succ k ih =>
        refine ih c ?_
        exact h₃ _ (by rw [← mul_smul, ← pow_succ']; exact hc)
    rw [h1 a, h1 b]
  have : Unique (ThreePrimaryStem 105) := ⟨⟨0⟩, fun a ↦ Subsingleton.elim a 0⟩
  exact ⟨e.trans (AddEquiv.prodUnique.trans e₂)⟩

end AtlasOfSpheres.Conditional
