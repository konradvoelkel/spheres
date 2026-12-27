import AtlasOfSpheres.Theory.Conditional.CyclicTower
import AtlasOfSpheres.Theory.Conditional.TwoPrimary94

/-!
# Conditional: the stem 93 at 2

*Conditional.* The 2-primary part of the stem $`93` is $`\mathbb{Z}/16 \oplus (\mathbb{Z}/2)^4`, if
the hypotheses below hold. They are not proved in Lean, so nothing here proves the stem.

The table of Lin, Wang and Xu gives the order $`2^8`, but leaves open what $`2` does to the elements
in filtration $`5` and $`11`. These steps are proved here:

* `theta_nsmul_eq_zero`: *an element of $`\langle\theta_4, 2, \theta_5\rangle` has order $`2`.* The
  bracket relation $`2\langle\theta_4, 2, \theta_5\rangle = \eta\theta_4\theta_5` is used without
  brackets: the element is the product of a lift of $`\theta_5` to $`S/2` with an extension of
  $`\theta_4` over $`S/2`. And $`\eta\theta_4\theta_5 = 0`, because $`\theta_4\theta_5` is divisible
  by $`2`.
* `Stem93Two.eight_nsmul_ne_zero`: *an element $`z` in filtration $`11` has $`8z \neq 0`*: its
  double is in print, and $`h_0` leads from there to filtration $`15`.
* `Stem93Two.two_nsmul_mem`: every double is a multiple of $`2z`.

## Generality

Only this stem, but `theta_nsmul_eq_zero` is for any homotopy groups with these maps.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv` and
  `cofseq_S0__C2__S0.csv`.
* D. C. Isaksen, G. Wang, Z. Xu, _Stable homotopy groups of spheres: from dimension 0 to 90_, arXiv
  2001.04511v3, Lemmas 5.65 and 5.83.
* R. Burklund, D. C. Isaksen, Z. Xu, _Classical stable homotopy groups of spheres via
  $`\mathbb{F}_2`-synthetic methods_, arXiv 2408.00987v1, Proposition 3.29 and Remark 3.30.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti WeaklyConverging ConvergingStem StemSpectralSequence

/-! ## The table -/

/-- The lines of the stem $`93`. -/
def rows93 : List Row :=
  [(3, .supports 4), (4, .supports 4), (5, .permanent), (5, .supports 4), (6, .supports 5),
    (7, .supports 3), (8, .supports 3), (8, .supports 5), (9, .supports 5), (10, .permanent),
    (10, .supports 2), (10, .supports 6), (11, .hit 3), (11, .permanent), (12, .hit 3),
    (12, .supports 2), (13, .permanent), (13, .permanent), (13, .permanent), (13, .supports 6),
    (14, .hit 2), (14, .permanent), (15, .hit 2), (15, .permanent), (17, .supports 2),
    (18, .hit 3), (20, .hit 3), (20, .supports 2), (21, .hit 2), (21, .supports 2),
    (22, .supports 3), (23, .supports 4), (24, .hit 2), (24, .supports 2), (25, .supports 2),
    (25, .supports 3), (26, .supports 2), (27, .supports 2), (27, .supports 4), (28, .supports 2),
    (29, .hit 3), (30, .hit 4), (33, .hit 4), (36, .supports 4), (39, .supports 2),
    (40, .supports 2), (41, .hit 3)]

/-! ## The element in the bracket -/

/-- *The hypotheses for the element in filtration $`5`*, an element of
$`\langle\theta_4, 2, \theta_5\rangle` in the group $`B` of the stem $`93`. All fields but
`theta_mul` are standard or say what the maps are. -/
structure ThetaBracket (B : Type*) [AddCommGroup B] where
  /-- The stem $`62`. -/
  P : Type
  /-- The stem $`63`. -/
  Q : Type
  /-- The stem $`92`. -/
  R : Type
  /-- The stem $`63` of $`S/2`. -/
  W : Type
  [groupP : AddCommGroup P]
  [groupQ : AddCommGroup Q]
  [groupR : AddCommGroup R]
  [groupW : AddCommGroup W]
  /-- The product with $`\eta` on the stem $`62`. -/
  η : P →+ Q
  /-- The product with $`\eta` on the stem $`92`. -/
  η' : R →+ B
  /-- $`2\eta = 0` (standard). -/
  two_eta : ∀ x, 2 • η' x = 0
  /-- The product with $`\theta_4` on the stem $`62`. -/
  θ : P →+ R
  /-- The product with $`\theta_4` on the stem $`63`. -/
  θ' : Q →+ B
  /-- The products commute (standard; signs do not matter, because $`2\eta = 0`). -/
  comm : ∀ x, θ' (η x) = η' (θ x)
  /-- The map from the bottom cell of $`S/2`. -/
  j : Q →+ W
  /-- The map to the top cell of $`S/2`. -/
  r : W →+ P
  /-- *Twice the identity of $`S/2` is $`i\eta q`* (print, Toda). -/
  two_W : ∀ w, 2 • w = j (η (r w))
  /-- The map given by an extension of $`\theta_4` over $`S/2`; there is one, because
  $`2\theta_4 = 0`. -/
  e : W →+ B
  /-- It extends $`\theta_4` (standard). -/
  extend : ∀ x, e (j x) = θ' x
  /-- A lift of $`\theta_5` to $`S/2`; there is one, because $`2\theta_5 = 0`. -/
  w : W
  /-- *$`\theta_4\theta_5` is divisible by $`2`* (print). -/
  theta_mul : ∃ x, θ (r w) = 2 • x

namespace ThetaBracket

attribute [instance] groupP groupQ groupR groupW

variable {B : Type*} [AddCommGroup B] (T : ThetaBracket B)

/-- The element of the bracket. -/
def y : B := T.e T.w

/-- *It has order $`2`*: $`2y = \theta_4\eta\theta_5 = \eta\theta_4\theta_5 = 0`. -/
theorem two_nsmul_y : 2 • T.y = 0 := by
  obtain ⟨x, hx⟩ := T.theta_mul
  rw [y, ← map_nsmul, T.two_W, T.extend, T.comm, hx, map_nsmul, T.two_eta]

end ThetaBracket

/-! ## The hypotheses -/

/-- *The hypotheses for the stem $`93` at $`2`.* -/
structure Stem93Two (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`93`. -/
  S : ConvergingStem 93
  /-- Finiteness of the filtration (standard). -/
  finite_S : S.IsFinite
  /-- The limit is $`G`. -/
  equiv : S.Group ≃+ G
  /-- *The table.* No differential into or out of the stem is open. -/
  rows : HasRows S.E 93 rows93
  /-- *The element in filtration $`5`.* -/
  bracket : ThetaBracket S.Group
  /-- *It is on $`h_1g_3`* (print, and an argument on the indeterminacy). -/
  y_not_mem : bracket.y ∉ (filtration finite_S).stage 6
  /-- The Adams spectral sequence of $`S/2` (standard), converging in the stem $`94`. -/
  M : ConvergingStem 94
  /-- The map to the top cell, $`S/2 \to S^1` (standard). -/
  q : ShiftMap M S 0
  /-- Exactness (standard). -/
  two_q : ∀ x, 2 • q.hom x = 0
  /-- *In filtration $`10` what is left comes from $`S/2`* (table: a row with jump $`0`). -/
  ten : ∀ b ∈ permanentCycles S.E (93, 10 + 0), ∃ a ∈ permanentCycles M.E (94, 10),
    b - q.page 10 a ∈ boundaries S.E (93, 10 + 0)
  /-- The element in filtration $`11`, on $`h_0^4\Delta h_2^2h_6`. -/
  z : S.Group
  /-- It has filtration $`11`. -/
  z_mem : z ∈ (filtration finite_S).stage 11
  /-- The class is not hit (table). -/
  z_not_mem : z ∉ (filtration finite_S).stage 12
  /-- The class of its double. -/
  p : (S.E.page 2 le_rfl).X (93, 13)
  /-- *The double lies on $`P^2d_0h_6`* (print). -/
  detects_z : DetectsAt 13 p (2 • z)
  /-- The product with $`2` (standard). -/
  t : ShiftMap S S 1
  /-- It is the product with $`2`. -/
  t_hom : ∀ x, t.hom x = 2 • x
  /-- *$`h_0^2P^2d_0h_6` is not hit* (table). -/
  h0_tower : t.page 14 (t.page 13 p) ∉ boundaries S.E (93, 13 + 1 + 1)
  /-- An element of $`S/2`. -/
  x : M.Group
  /-- The class $`h_1x_{92,12}`. -/
  c : (S.E.page 2 le_rfl).X (93, 13)
  /-- It detects the image of `x` (table). -/
  detects_c : DetectsAt 13 c (q.hom x)
  /-- An element of $`S/2`. -/
  x' : M.Group
  /-- The class $`h_0x_{93,12}`. -/
  f : (S.E.page 2 le_rfl).X (93, 13)
  /-- It detects the image of `x'` (table: a row with jump $`1`). -/
  detects_f : DetectsAt 13 f (q.hom x')
  /-- *What is left in filtration $`13`* is spanned by these three classes (table). -/
  thirteen : ∀ b ∈ permanentCycles S.E (93, 13), ∃ k m l : ℕ,
    b - (k • p + m • c + l • f) ∈ boundaries S.E (93, 13)

namespace Stem93Two

variable {G : Type*} [AddCommGroup G] (H : Stem93Two G)
include H

/-- The filtration of the stem. -/
abbrev F : FiniteFiltration H.S.Group := filtration H.finite_S

/-- The orders of the quotients of the filtration. -/
lemma card_gr (s : ℤ) : Nat.card (H.F.Gr s) = 2 ^ rows93.count (s, .permanent) :=
  H.rows.card_gr (b := 200) (by decide +kernel) (by decide +kernel)
    (convergesTo H.finite_S H.rows.finite) s

/-- Filtrations without a permanent line. -/
lemma stage_eq {a b : ℤ} (hab : a ≤ b)
    (h : ∀ x ∈ rows93, x.2 = .permanent → x.1 < a ∨ b ≤ x.1) : H.F.stage a = H.F.stage b :=
  H.F.stage_eq hab fun s h1 h2 ↦ by
    rw [H.card_gr, List.count_eq_zero.2, pow_zero]
    intro hm
    have := h _ hm rfl
    simp only at this
    lia

/-- $`F^{16} = 0`. -/
lemma stage_16 : H.F.stage 16 = ⊥ :=
  H.F.stage_eq_bot fun s hs ↦ by
    rw [H.card_gr, List.count_eq_zero.2 fun hx ↦ ?_, pow_zero]
    have : ∀ x ∈ rows93, x.2 = .permanent → x.1 < 16 := by decide +kernel
    exact absurd (this _ hx rfl) (by simpa using hs)

/-- *The order* is $`2^8`. -/
theorem card_eq : Nat.card H.S.Group = 2 ^ 8 := by
  rw [H.F.card_eq_prod (N := 16) H.stage_16]
  simp only [H.card_gr]
  decide +kernel

/-! ## The element of order 16 -/

/-- $`4z` is on $`h_0P^2d_0h_6`. -/
lemma detects_four : DetectsAt (X := H.S) (13 + 1) (H.t.page 13 H.p) (2 • 2 • H.z) := by
  have h := H.t.detects H.detects_z
  rwa [H.t_hom] at h

/-- $`8z` is on $`h_0^2P^2d_0h_6`. -/
lemma detects_eight :
    DetectsAt (X := H.S) (13 + 1 + 1) (H.t.page 14 (H.t.page 13 H.p)) (2 • 2 • 2 • H.z) := by
  have h := H.t.detects H.detects_four
  rwa [H.t_hom] at h

/-- $`8z` does not lie in $`F^{16}`. -/
lemma eight_not_mem : 2 • 2 • 2 • H.z ∉ H.F.stage 16 := fun h ↦
  H.h0_tower ((mem_stage_succ_iff H.finite_S H.detects_eight).1 h)

/-- *$`8z \neq 0`.* -/
theorem eight_nsmul_ne_zero : 2 ^ 3 • H.z ≠ 0 := fun h ↦ H.eight_not_mem (by
  rw [← mul_nsmul', ← mul_nsmul', show 2 * (2 * 2) = 2 ^ 3 from rfl, h]
  exact zero_mem _)

/-- $`4z` does not lie in $`F^{15}`: its double is not zero. -/
lemma four_not_mem : 2 • 2 • H.z ∉ H.F.stage 15 := fun h ↦ by
  obtain ⟨a, ha⟩ := exists_detectsAt H.finite_S h
  have h1 := ConvergingStem.mem_stage H.finite_S (H.t.detects ha)
  rw [H.t_hom] at h1
  exact H.eight_not_mem h1

/-! ## Doubles -/

/-- The multiples of $`2z`. -/
def K : AddSubgroup H.S.Group := AddSubgroup.zmultiples (2 • H.z)

/-- One step of the descent, if an element of $`F^s` stands for all that is left. -/
lemma step {s : ℤ} (h2 : Nat.card (H.F.Gr s) = 2) {x : H.S.Group} (hx : x ∈ H.F.stage s)
    (hx' : x ∉ H.F.stage (s + 1)) (hk : 2 • x ∈ H.K)
    (h : ∀ y ∈ H.F.stage (s + 1), 2 • y ∈ H.K) : ∀ y ∈ H.F.stage s, 2 • y ∈ H.K := fun y hy ↦ by
  by_cases hy' : y ∈ H.F.stage (s + 1)
  · exact h y hy'
  · have h1 := h _ (H.F.sub_mem_of_card_eq_two h2 hy hy' hx hx')
    rw [nsmul_sub] at h1
    simpa using add_mem h1 hk

/-- *Every double is a multiple of $`2z`.* -/
theorem two_nsmul_mem (y : H.S.Group) : 2 • y ∈ H.K := by
  have hz : 2 • H.z ∈ H.K := AddSubgroup.mem_zmultiples _
  have h16 : ∀ y ∈ H.F.stage (15 + 1), 2 • y ∈ H.K := fun y hy ↦ by
    rw [show (15 + 1 : ℤ) = 16 from rfl, H.stage_16, AddSubgroup.mem_bot] at hy
    rw [hy, nsmul_zero]
    exact zero_mem _
  have h15 := H.step (s := 15) ((H.card_gr 15).trans (by decide +kernel))
    (ConvergingStem.mem_stage H.finite_S H.detects_eight) H.eight_not_mem
    (nsmul_mem (nsmul_mem (nsmul_mem hz 2) 2) 2) h16
  have h14 := H.step (s := 14) ((H.card_gr 14).trans (by decide +kernel))
    (ConvergingStem.mem_stage H.finite_S H.detects_four) H.four_not_mem
    (nsmul_mem (nsmul_mem hz 2) 2) h15
  have h13 : ∀ y ∈ H.F.stage 13, 2 • y ∈ H.K := fun y hy ↦ by
    obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S hy
    obtain ⟨k, m, l, hab⟩ := H.thirteen b (mem_permanentCycles hb)
    have h1 : DetectsAt (X := H.S) 13 (k • H.p + m • H.c + l • H.f)
        (k • 2 • H.z + m • H.q.hom H.x + l • H.q.hom H.x') :=
      Detects.add (Detects.add (detectsAt_nsmul H.detects_z k)
        (detectsAt_nsmul H.detects_c m)) (detectsAt_nsmul H.detects_f l)
    have h2 := h14 _ ((mem_stage_succ_iff H.finite_S (Detects.sub hb h1)).2 hab)
    have h3 : 2 • (k • 2 • H.z + m • H.q.hom H.x + l • H.q.hom H.x') ∈ H.K := by
      rw [nsmul_add, nsmul_add, nsmul_left_comm _ m 2, nsmul_left_comm _ l 2, H.two_q, H.two_q,
        nsmul_zero, nsmul_zero, add_zero, add_zero]
      exact nsmul_mem (nsmul_mem hz k) 2
    rw [nsmul_sub] at h2
    simpa using add_mem h2 h3
  rw [← H.stage_eq (by lia : (11 + 1 : ℤ) ≤ 13) (by decide +kernel)] at h13
  have h11 := H.step (s := 11) ((H.card_gr 11).trans (by decide +kernel)) H.z_mem H.z_not_mem
    hz h13
  have h10 : ∀ y ∈ H.F.stage 10, 2 • y ∈ H.K := fun y hy ↦ by
    have hy' : y ∈ H.F.stage (10 + 0) := hy
    obtain ⟨b, hb⟩ := exists_detectsAt H.finite_S hy'
    obtain ⟨a, ha, hab⟩ := H.ten b (mem_permanentCycles hb)
    obtain ⟨w, hw⟩ := Detects.exists_of_mem (X := H.M) (x := (94, 10)) (Set.mem_singleton _) ha
    have h1 := h11 _ ((mem_stage_succ_iff H.finite_S (Detects.sub hb (H.q.detects hw))).2 hab)
    rwa [nsmul_sub, H.two_q, sub_zero] at h1
  rw [← H.stage_eq (by lia : (5 + 1 : ℤ) ≤ 10) (by decide +kernel)] at h10
  have h5 : ∀ y, y ∈ H.F.stage 5 := fun y ↦ by
    rw [← H.stage_eq (by lia : (0 : ℤ) ≤ 5) (by decide +kernel), H.F.stage_zero]
    trivial
  exact H.step (s := 5) ((H.card_gr 5).trans (by decide +kernel)) (h5 _) H.y_not_mem
    (by rw [H.bracket.two_nsmul_y]; exact zero_mem _) h10 y (h5 y)

/-- There are at most $`8` doubles. -/
lemma card_multiples : Nat.card (multiples H.S.Group 2) ≤ 2 ^ 3 := by
  have hf : Finite H.S.Group := Nat.finite_of_card_ne_zero (by rw [H.card_eq]; positivity)
  have hle : multiples H.S.Group 2 ≤ H.K := by
    rintro _ ⟨y, rfl⟩
    exact H.two_nsmul_mem y
  refine (Nat.le_of_dvd Nat.card_pos (AddSubgroup.card_dvd_of_le hle)).trans ?_
  rw [K, Nat.card_zmultiples]
  refine Nat.le_of_dvd (by positivity) (addOrderOf_dvd_of_nsmul_eq_zero ?_)
  have h := H.t.mem_stage H.finite_S H.finite_S
    (ConvergingStem.mem_stage H.finite_S H.detects_eight)
  rw [H.t_hom] at h
  have h1 := H.F.antitone (by lia : (16 : ℤ) ≤ 13 + 1 + 1 + 1) h
  rw [H.stage_16, AddSubgroup.mem_bot] at h1
  rw [← h1, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul', ← mul_nsmul']
  rfl

/-- *The group*, if the hypotheses hold. -/
theorem nonempty_addEquiv : Nonempty (G ≃+ (Fin 4 → ZMod 2) × ZMod 16) := by
  obtain ⟨e⟩ := nonempty_addEquiv_of_tower (G := H.S.Group) (p := 2) (r := 4) (h := 3)
    H.card_eq H.card_multiples H.eight_nsmul_ne_zero
  exact ⟨H.equiv.symm.trans e⟩

end Stem93Two

/-- *Conditional: the 2-primary part of the stem $`93` is
$`\mathbb{Z}/16 \oplus (\mathbb{Z}/2)^4`*, if the hypotheses `Stem93Two` hold. -/
theorem twoPrimary_stableStem_93 (H : Stem93Two (TwoPrimaryStem 93)) :
    Nonempty (TwoPrimaryStem 93 ≃+ (Fin 4 → ZMod 2) × ZMod 16) :=
  H.nonempty_addEquiv

end AtlasOfSpheres.Conditional
