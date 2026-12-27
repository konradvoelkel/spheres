import AtlasOfSpheres.Theory.Conditional.TwoPrimary106

/-!
# Conditional: the stem 94 at 2

*Conditional.* The 2-primary part of the stem $`94` is $`\mathbb{Z}/4 \oplus (\mathbb{Z}/2)^5`, if
the hypotheses below hold. They are not proved in Lean, so nothing here proves the stem.

The table of Lin, Wang and Xu leaves two things open: whether the class $`D` in filtration $`16` is
hit from the stem $`95`, and whether three classes carry elements of order $`2`. These steps are
proved here:

* `Stem94Two.card_eq`: *$`D` survives*, because the two open classes of the stem $`95`, $`h_2g_3`
  and $`h_1x_{94,8}`, are permanent cycles. The same two facts are used for the stem $`105`. So the
  order is $`2^7`.
* `Stem94Two.exists_eta_eta`: *the element on $`D` is $`\eta^2u`*, for some $`u` in the stem $`92`
  with $`2u = 0`. It is a multiple of $`\eta`, because nothing is left in the cofibre of $`\eta` in
  its filtration; and all other elements of the stem $`93` give nothing there.
* `eta_eta_mem_multiples`: *if $`2u = 0`, then $`\eta^2u` is divisible by $`2`.* This is the
  bracket relation $`\eta^2u = 2\langle\eta, 2, u\rangle`, here without brackets: from the identity
  $`2 = i\eta q` on $`S/2` and an extension of $`\eta` over $`S/2`.
* `Stem94Two.two_nsmul_mem_16`: every double lies in filtration $`16`, so there is one summand
  $`\mathbb{Z}/4`.

## Generality

Only this stem, but `eta_eta_mem_multiples` is for any homotopy groups with these maps.

## References

* W. Lin, G. Wang, Z. Xu, tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`, `Ceta_AdamsE2_ss.csv` and
  the tables of the cofibre sequences of $`2` and $`\eta`.
* R. Burklund, D. C. Isaksen, Z. Xu, _Classical stable homotopy groups of spheres via
  $`\mathbb{F}_2`-synthetic methods_, arXiv 2408.00987v1, Proposition 3.29 and Remark 3.30.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti WeaklyConverging ConvergingStem StemSpectralSequence

/-! ## The table -/

/-- The lines of the stem $`94`. -/
def rows94 : List Row :=
  [(4, .permanent), (6, .permanent), (6, .permanent), (8, .supports 3), (9, .hit 2),
    (9, .permanent), (9, .supports 3), (10, .hit 2), (10, .hit 2), (10, .permanent), (11, .hit 2),
    (11, .permanent), (12, .hit 2), (12, .supports 2), (13, .supports 2), (14, .hit 4),
    (15, .supports 3), (16, .permanent), (17, .supports 3), (19, .supports 2), (20, .hit 2),
    (20, .hit 4), (21, .hit 2), (22, .supports 2), (23, .hit 2), (23, .hit 2), (24, .hit 2),
    (25, .hit 2), (26, .hit 2), (26, .hit 2), (26, .supports 3), (26, .supports 4), (27, .hit 2),
    (27, .hit 2), (28, .hit 2), (28, .hit 2), (29, .hit 2), (29, .supports 4), (30, .hit 2),
    (31, .hit 2), (31, .hit 4), (32, .hit 2), (32, .hit 4), (33, .hit 2), (34, .hit 2),
    (35, .hit 2), (35, .hit 4), (36, .hit 2), (37, .hit 2), (38, .supports 3), (39, .hit 3),
    (40, .hit 3), (41, .hit 3), (42, .hit 3), (43, .hit 3), (44, .hit 4), (45, .hit 4),
    (46, .hit 4)]

/-! ## Two lemmas -/

/-- *An element shows that differentials vanish.* If on the page $`r` one class is left in a
position, and an element has exactly this filtration, then no $`d_t` with $`t \geq r` leaves the
position. -/
theorem diff_eq_zero_of_mem {n : ℤ} {X : ConvergingStem n} (h : X.IsFinite)
    (hf : ∀ s, Finite (StemSpectralSequence.group X.E 2 (n, s))) {s r : ℤ} (hr : 2 ≤ r)
    (h2 : Nat.card (StemSpectralSequence.group X.E r (n, s) hr) = 2) {y : X.Group}
    (hy : y ∈ (filtration h).stage s) (hy' : y ∉ (filtration h).stage (s + 1)) {t : ℤ}
    (ht : 2 ≤ t) (hrt : r ≤ t) :
    StemSpectralSequence.diff X.E t (n, s) ((n, s) + (-1, t)) = 0 := by
  by_contra hd
  refine hy' ((stage_eq_of_page h hf (by lia : s ≤ s + 1) fun s' h1 h3 ↦ ?_) ▸ hy)
  obtain rfl : s' = s := by lia
  have h4 : Nat.card (StemSpectralSequence.group X.E t (n, s') ht) ∣ 2 := by
    rw [← h2]
    exact card_dvd hr hrt _
  have h5 := StemSpectralSequence.card_ker_mul_card_range
    (StemSpectralSequence.diff X.E t (n, s') ((n, s') + (-1, t)))
  have h6 := card_range_ne_one hd
  have h7 := StemSpectralSequence.card_next (E := X.E) (r := t) ht
      (w := (n + 1, s' - t)) (x := (n, s')) (y := (n, s') + (-1, t))
      (by ext <;> simp) rfl
  refine ⟨t + 1, by lia, ?_⟩
  have h8 : 2 ≤ Nat.card (StemSpectralSequence.diff X.E t (n, s') ((n, s') + (-1, t))).range := by
    have : Nat.card (StemSpectralSequence.diff X.E t (n, s') ((n, s') + (-1, t))).range ∣ 2 :=
      (Dvd.intro_left _ h5).trans h4
    have := Nat.pos_of_dvd_of_pos this two_pos
    lia
  have h9 : Nat.card (StemSpectralSequence.group X.E t (n, s') ht) ≤ 2 := Nat.le_of_dvd two_pos h4
  have h10 : Nat.card (StemSpectralSequence.group X.E t (n, s') ht) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_dvd_iff] at h4
    exact absurd h4 (by decide)
  have h11 : Nat.card (StemSpectralSequence.diff X.E t (n, s') ((n, s') + (-1, t))).ker = 1 := by
    generalize Nat.card (StemSpectralSequence.diff X.E t (n, s') ((n, s') + (-1, t))).ker = k at *
    rcases k with _ | _ | k
    · simp only [zero_mul] at h5
      exact absurd h5.symm h10
    · rfl
    · nlinarith
  exact Nat.eq_one_of_mul_eq_one_right (h7.trans h11)

/-- A multiple of a class detects the multiple of the element. -/
lemma detectsAt_nsmul {n s : ℤ} {X : ConvergingStem n} {a : (X.E.page 2 le_rfl).X (n, s)}
    {y : X.Group} (h : DetectsAt s a y) (k : ℕ) : DetectsAt s (k • a) (k • y) := by
  induction k with
  | zero =>
    have h0 := Detects.sub h h
    rwa [sub_self, sub_self, ← zero_nsmul a, ← zero_nsmul y] at h0
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    exact Detects.add ih h

/-- *$`\eta^2u` is divisible by $`2` if $`2u = 0`.* The groups are $`\pi_n(S)`, $`\pi_{n+1}(S)`,
$`\pi_{n+2}(S)` and $`\pi_{n+1}(S/2)`; `j` and `r` are the maps of the cofibre sequence of $`2`, and
`e` is given by an extension of $`\eta` over $`S/2`. -/
theorem eta_eta_mem_multiples {A B C W : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup W] {η : A →+ B} {η' : B →+ C} {j : B →+ W} {r : W →+ A} {e : W →+ C}
    (exact : ∀ u, 2 • u = 0 → ∃ w, r w = u) (two : ∀ w, 2 • w = j (η (r w)))
    (extend : ∀ z, e (j z) = η' z) {u : A} (hu : 2 • u = 0) : η' (η u) ∈ multiples C 2 := by
  obtain ⟨w, rfl⟩ := exact u hu
  exact ⟨e w, by
    change 2 • e w = _
    rw [← map_nsmul, two, extend]⟩

/-! ## The hypotheses -/

/-- *The hypotheses for the stem $`94` at $`2`.* -/
structure Stem94Two (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`94`. -/
  S : ConvergingStem 94
  /-- The same, converging in the stem $`95`. -/
  A : ConvergingStem 95
  /-- It is the same spectral sequence. -/
  E_eq : A.E = S.E
  /-- Finiteness of the filtration (standard). -/
  finite_S : S.IsFinite
  /-- Finiteness of the filtration (standard). -/
  finite_A : A.IsFinite
  /-- The limit is $`G`. -/
  equiv : S.Group ≃+ G
  /-- $`2` raises the filtration (standard). -/
  raises : ∀ s, ∀ x ∈ (filtration finite_S).stage s, 2 • x ∈ (filtration finite_S).stage (s + 1)
  /-- The basis of the page $`2` (table). -/
  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (94, s)) =
    2 ^ rows94.countP (·.1 = s)
  /-- The differentials out of the stem (table). -/
  card_out : ∀ r (hr : 2 ≤ r) s, Nat.card (StemSpectralSequence.diff S.E r (94, s)
    (93, s + r)).range = 2 ^ rows94.count (s, .supports r)
  /-- The differentials into the stem, but for the two open ones: a $`d_r` out of $`(95, 5)` with
  $`r \geq 11` and one out of $`(95, 9)` with $`r \geq 7` (table). -/
  card_in : ∀ r (hr : 2 ≤ r) s, ¬ (s - r = 5 ∧ 11 ≤ r ∨ s - r = 9 ∧ 7 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (95, s - r) (94, s)).range =
      2 ^ rows94.count (s, .hit r)
  /-- The groups of the stem $`95` on the page $`2` are finite (standard). -/
  finite_95 : ∀ s, Finite (StemSpectralSequence.group A.E 2 (95, s))
  /-- *$`h_2g_3` is a permanent cycle*, and so is the other class of filtration $`5`. -/
  five : permanentCycles A.E (95, 5) = ⊤
  /-- One class is left in $`(95, 9)` on the page $`7` (table). -/
  card_95_9 : Nat.card (StemSpectralSequence.group A.E 7 (95, 9)) = 2
  /-- *An element on $`h_1x_{94,8}`.* -/
  y : A.Group
  /-- It has filtration $`9`: the class is a permanent cycle. -/
  y_mem : y ∈ (filtration finite_A).stage 9
  /-- The class is not hit. -/
  y_not_mem : y ∉ (filtration finite_A).stage 10
  /-- *Below filtration $`16` each class carries an element whose double has filtration $`16`*
  (table: from $`S/2`, or a row that is open only from this jump on). -/
  double : ∀ s < 16, ∀ x ∈ (filtration finite_S).stage s, ∃ x' ∈ (filtration finite_S).stage s,
    x - x' ∈ (filtration finite_S).stage (s + 1) ∧ 2 • x' ∈ (filtration finite_S).stage 16
  /-- The Adams spectral sequence of the cofibre of $`\eta` (standard), in the stem $`94`. -/
  T : ConvergingStem 94
  /-- Finiteness of the filtration (standard). -/
  finite_T : T.IsFinite
  /-- The groups on the page $`2` are finite (standard). -/
  finite_T_94 : ∀ s, Finite (StemSpectralSequence.group T.E 2 (94, s))
  /-- *From filtration $`16` on nothing is left* (table). -/
  gone_T : ∀ s, 16 ≤ s → Nat.card (StemSpectralSequence.group T.E 200 (94, s)) = 1
  /-- The map $`S \to C\eta` (standard). -/
  i : S ⟶ T
  /-- The stem $`93`. -/
  N : ConvergingStem 93
  /-- Finiteness of the filtration (standard). -/
  finite_N : N.IsFinite
  /-- The groups on the page $`2` are finite (standard). -/
  finite_93 : ∀ s, Finite (StemSpectralSequence.group N.E 2 (93, s))
  /-- *In the other filtrations nothing is left* (table). -/
  gone_93 : ∀ s, s ∉ [(5 : ℤ), 10, 11, 13, 14, 15] →
    Nat.card (StemSpectralSequence.group N.E 200 (93, s)) = 1
  /-- The product with $`\eta` (standard). -/
  η' : ShiftMap N S 1
  /-- Exactness (standard). -/
  exact : ∀ x, onGroups i x = 0 → ∃ z, η'.hom z = x
  /-- $`2\eta = 0` (standard). -/
  two_eta : ∀ z, 2 • η'.hom z = 0
  /-- *An element on $`h_1g_3` has a product with $`\eta` in filtration $`6`* (table). -/
  eta_five : ∀ z ∈ (filtration finite_N).stage 5, z ∉ (filtration finite_N).stage 6 →
    η'.hom z ∉ (filtration finite_S).stage 7
  /-- The Adams spectral sequence of the cofibre of $`\eta` in the stem $`95`. -/
  U : ConvergingStem 95
  /-- The map to the top cell, $`C\eta \to S^2` (standard). -/
  q : ShiftMap U N 0
  /-- Exactness (standard). -/
  eta_q : ∀ x, η'.hom (q.hom x) = 0
  /-- *In filtration $`10` and $`11` what is left comes from the cofibre of $`\eta`* (table: rows
  with jump $`0`). -/
  lines : ∀ s ∈ [(10 : ℤ), 11], ∀ b ∈ permanentCycles N.E (93, s + 0),
    ∃ a ∈ permanentCycles U.E (95, s), b - q.page s a ∈ boundaries N.E (93, s + 0)
  /-- The stem $`92`. -/
  L : ConvergingStem 92
  /-- Finiteness of the filtration (standard). -/
  finite_L : L.IsFinite
  /-- The groups on the page $`2` are finite (standard). -/
  finite_92 : ∀ s, Finite (StemSpectralSequence.group L.E 2 (92, s))
  /-- $`2` raises the filtration (standard). -/
  raises_L : ∀ s, ∀ x ∈ (filtration finite_L).stage s, 2 • x ∈ (filtration finite_L).stage (s + 1)
  /-- *From filtration $`13` on nothing is left* (table). -/
  gone_92 : ∀ s, 13 ≤ s → Nat.card (StemSpectralSequence.group L.E 200 (92, s)) = 1
  /-- The product with $`\eta` (standard). -/
  η : L.Group →+ N.Group
  /-- An element on $`x_{92,12}`. -/
  u : L.Group
  /-- It has filtration $`12`: the class is a permanent cycle (table). -/
  u_mem : u ∈ (filtration finite_L).stage 12
  /-- The class $`h_1x_{92,12}`. -/
  c : (N.E.page 2 le_rfl).X (93, 13)
  /-- It detects $`\eta u` (standard: a product in Ext). -/
  detects_c : DetectsAt 13 c (η u)
  /-- An element of the cofibre of $`\eta` in filtration $`13`. -/
  x : U.Group
  /-- The class $`h_0x_{93,12}`. -/
  f : (N.E.page 2 le_rfl).X (93, 13)
  /-- It detects the image of `x` (table: a row with jump $`0`). -/
  detects_f : DetectsAt 13 f (q.hom x)
  /-- An element on $`h_0^4\Delta h_2^2h_6`. -/
  g : N.Group
  /-- The class of its double. -/
  p : (N.E.page 2 le_rfl).X (93, 13)
  /-- *The double lies on $`P^2d_0h_6`* (print). -/
  detects_g : DetectsAt 13 p (2 • g)
  /-- *What is left in filtration $`13`* is spanned by these three classes (table). -/
  thirteen : ∀ b ∈ permanentCycles N.E (93, 13), ∃ k m l : ℕ,
    b - (k • p + m • c + l • f) ∈ boundaries N.E (93, 13)
  /-- The product with $`2` in the stem $`93` (standard). -/
  t : ShiftMap N N 1
  /-- It is the product with $`2`. -/
  t_hom : ∀ z, t.hom z = 2 • z
  /-- *In filtration $`14` and $`15` what is left is $`h_0` times a permanent cycle* (table). -/
  h0_lines : ∀ s ∈ [(13 : ℤ), 14], ∀ b ∈ permanentCycles N.E (93, s + 1),
    ∃ a ∈ permanentCycles N.E (93, s), b - t.page s a ∈ boundaries N.E (93, s + 1)
  /-- The group $`\pi_{93}(S/2)`. -/
  W : Type
  [groupW : AddCommGroup W]
  /-- The map from the bottom cell. -/
  j : N.Group →+ W
  /-- The map to the top cell. -/
  r : W →+ L.Group
  /-- The map given by an extension of $`\eta` over $`S/2`. -/
  e : W →+ S.Group
  /-- Exactness (standard). -/
  exact_W : ∀ x, 2 • x = 0 → ∃ w, r w = x
  /-- *Twice the identity of $`S/2` is $`i\eta q`* (print, Toda). -/
  two_W : ∀ w, 2 • w = j (η (r w))
  /-- It extends $`\eta` (standard). -/
  extend : ∀ z, e (j z) = η'.hom z

/-! ## The order -/

namespace Stem94Two

attribute [instance] groupW

variable {G : Type*} [AddCommGroup G] (H : Stem94Two G)
include H

/-- The filtration of the stem. -/
abbrev F : FiniteFiltration H.S.Group := filtration H.finite_S

/-- The filtration of the stem $`93`. -/
abbrev F93 : FiniteFiltration H.N.Group := filtration H.finite_N

omit H in
/-- The two ways to write the target of a differential. -/
lemma diff_eq_zero_shift {E : StemSpectralSequence} {r s s' : ℤ} (hr : 2 ≤ r) (h : s - r = s')
    (h0 : StemSpectralSequence.diff E r (95, s') ((95, s') + (-1, r)) = 0) :
    StemSpectralSequence.diff E r (95, s - r) (94, s) = 0 := by
  subst h
  have h1 : ((95, s - r) : ℤ × ℤ) + (-1, r) = (94, s) := by ext <;> simp
  rwa [h1] at h0

/-- *The table with the open differentials filled in.* -/
theorem hasRows : HasRows H.S.E 94 rows94 where
  card_two := H.card_two
  card_out := H.card_out
  card_in r hr s := by
    by_cases h : s - r = 5 ∧ 11 ≤ r ∨ s - r = 9 ∧ 7 ≤ r
    · have h2 : StemSpectralSequence.diff H.S.E r (95, s - r) (94, s) = 0 := by
        rw [← H.E_eq]
        rcases h with ⟨h5, -⟩ | ⟨h9, h7⟩
        · exact diff_eq_zero_shift hr h5 (diff_eq_zero_of_permanentCycles H.five hr)
        · exact diff_eq_zero_shift hr h9 (diff_eq_zero_of_mem H.finite_A H.finite_95 (by lia)
            H.card_95_9 H.y_mem H.y_not_mem hr h7)
      refine (congrArg (fun f : _ →+ _ ↦ Nat.card f.range) h2).trans ?_
      rw [AddMonoidHom.range_zero, AddSubgroup.card_bot, List.count_eq_zero.2, pow_zero]
      intro hm
      have : ∀ x ∈ rows94, ∀ t ∈ x.2.length?, x.1 < t + 5 ∨ t < 7 ∨ x.1 ≠ t + 5 ∧ x.1 ≠ t + 9 := by
        decide +kernel
      have := this _ hm r rfl
      simp only at this
      lia
    · exact H.card_in r hr s h

/-- The orders of the quotients of the filtration. -/
lemma card_gr (s : ℤ) : Nat.card (H.F.Gr s) = 2 ^ rows94.count (s, .permanent) :=
  H.hasRows.card_gr (b := 200) (by decide +kernel) (by decide +kernel)
    (convergesTo H.finite_S H.hasRows.finite) s

/-- $`F^{17} = 0`. -/
lemma stage_17 : H.F.stage 17 = ⊥ :=
  H.F.stage_eq_bot fun s hs ↦ by
    rw [H.card_gr, List.count_eq_zero.2 fun hx ↦ ?_, pow_zero]
    have : ∀ x ∈ rows94, x.2 = .permanent → x.1 < 17 := by decide +kernel
    exact absurd (this _ hx rfl) (by simpa using hs)

/-- *The order* is $`2^7`. -/
theorem card_eq : Nat.card H.S.Group = 2 ^ 7 := by
  rw [H.F.card_eq_prod (N := 17) H.stage_17]
  simp only [H.card_gr]
  decide +kernel

/-- $`F^{16}` has two elements: $`0` and the one on $`D`. -/
lemma card_16 : Nat.card (H.F.stage 16) = 2 := by
  rw [H.F.card_step 16, H.card_gr, show (16 + 1 : ℤ) = 17 from rfl, H.stage_17,
    AddSubgroup.card_bot]
  decide +kernel

/-! ## Doubles -/

/-- *Every double lies in $`F^{16}`.* -/
theorem two_nsmul_mem_16 (x : H.S.Group) : 2 • x ∈ H.F.stage 16 := by
  have h : ∀ k : ℕ, ∀ x ∈ H.F.stage (16 - k), 2 • x ∈ H.F.stage 16 := by
    intro k
    induction k with
    | zero => exact fun x hx ↦ nsmul_mem (by simpa using hx) 2
    | succ k ih =>
      intro x hx
      obtain ⟨x', -, h1, h2⟩ := H.double (16 - (k + 1 : ℕ)) (by lia) x hx
      have h3 := ih _ (by rwa [show 16 - ((k + 1 : ℕ) : ℤ) + 1 = 16 - k by push_cast; lia] at h1)
      have h4 := add_mem h3 h2
      rwa [← nsmul_add, sub_add_cancel] at h4
  refine h 16 x ?_
  rw [show (16 : ℤ) - (16 : ℕ) = 0 from rfl, H.F.stage_zero]
  trivial

/-- So $`4` kills the group. -/
lemma four_nsmul (x : H.S.Group) : 2 ^ 2 • x = 0 := by
  have h := H.raises 16 _ (H.two_nsmul_mem_16 x)
  rw [show (16 + 1 : ℤ) = 17 from rfl, H.stage_17, AddSubgroup.mem_bot, ← mul_nsmul'] at h
  exact h

/-! ## The element on $`D` -/

/-- An element of $`F^{16}` is a multiple of $`\eta`. -/
lemma exists_eta {d : H.S.Group} (hd : d ∈ H.F.stage 16) : ∃ z, H.η'.hom z = d := by
  refine H.exact d ?_
  obtain ⟨a, ha⟩ := exists_detectsAt H.finite_S hd
  have h1 : onGroups H.i d ∈ (filtration H.finite_T).stage 16 :=
    ConvergingStem.mem_stage H.finite_T (ha.map H.i)
  obtain ⟨M, hM⟩ := (filtration H.finite_T).exists_stage_eq_bot
  have h2 : (filtration H.finite_T).stage 16 ≤ ⊥ := by
    rcases le_total 16 M with h | h
    · rw [stage_eq_of_page H.finite_T H.finite_T_94 h fun s h1 _ ↦ ⟨200, by lia, H.gone_T s h1⟩, hM]
    · exact hM ▸ (filtration H.finite_T).antitone h
  exact AddSubgroup.mem_bot.1 (h2 h1)

/-- Filtrations of the stem $`93` in which nothing is left. -/
lemma stage_93 {a b : ℤ} (hab : a ≤ b)
    (h : ∀ x ∈ [(5 : ℤ), 10, 11, 13, 14, 15], x < a ∨ b ≤ x) : H.F93.stage a = H.F93.stage b :=
  stage_eq_of_page H.finite_N H.finite_93 hab fun s h1 h2 ↦
    ⟨200, by lia, H.gone_93 s fun hs ↦ by have := h s hs; lia⟩

/-- In filtration $`14` and higher every element is a double. -/
lemma mem_multiples_of_14 : ∀ z ∈ H.F93.stage 14, z ∈ multiples H.N.Group 2 := by
  have step : ∀ s ∈ [(13 : ℤ), 14], (∀ z ∈ H.F93.stage (s + 1 + 1), z ∈ multiples H.N.Group 2) →
      ∀ z ∈ H.F93.stage (s + 1), z ∈ multiples H.N.Group 2 := by
    intro s hs h z hz
    obtain ⟨b, hb⟩ := exists_detectsAt H.finite_N hz
    obtain ⟨a, ha, hab⟩ := H.h0_lines s hs b (mem_permanentCycles hb)
    obtain ⟨w, hw⟩ := Detects.exists_of_mem (X := H.N) (x := (93, s)) (Set.mem_singleton _) ha
    have h1 := h _ ((mem_stage_succ_iff H.finite_N (Detects.sub hb (H.t.detects hw))).2 hab)
    have h2 : H.t.hom w ∈ multiples H.N.Group 2 := ⟨w, (H.t_hom w).symm⟩
    simpa using add_mem h1 h2
  refine step 13 (by simp) (step 14 (by simp) fun z hz ↦ ?_)
  obtain ⟨M, hM⟩ := H.F93.exists_stage_eq_bot
  have h2 : H.F93.stage 16 ≤ ⊥ := by
    rcases le_total 16 M with h | h
    · rw [H.stage_93 h (by simp only [List.forall_mem_cons]; simp), hM]
    · exact hM ▸ H.F93.antitone h
  rw [AddSubgroup.mem_bot.1 (h2 hz)]
  exact zero_mem _

/-- $`\eta` kills the doubles. -/
lemma eta_multiples {z : H.N.Group} (hz : z ∈ multiples H.N.Group 2) : H.η'.hom z = 0 := by
  obtain ⟨w, rfl⟩ := hz
  exact (map_nsmul H.η'.hom 2 w).trans (H.two_eta w)

/-- In filtration $`13` the product with $`\eta` is a multiple of $`\eta^2u`. -/
lemma eta_of_13 {z : H.N.Group} (hz : z ∈ H.F93.stage 13) :
    ∃ m : ℕ, H.η'.hom z = m • H.η'.hom (H.η H.u) := by
  obtain ⟨b, hb⟩ := exists_detectsAt H.finite_N hz
  obtain ⟨k, m, l, hab⟩ := H.thirteen b (mem_permanentCycles hb)
  have h1 : DetectsAt (X := H.N) 13 (k • H.p + m • H.c + l • H.f)
      (k • 2 • H.g + m • H.η H.u + l • H.q.hom H.x) :=
    Detects.add (Detects.add (detectsAt_nsmul H.detects_g k)
      (detectsAt_nsmul H.detects_c m)) (detectsAt_nsmul H.detects_f l)
  have h2 := H.eta_multiples (H.mem_multiples_of_14 _
    ((mem_stage_succ_iff H.finite_N (Detects.sub hb h1)).2 hab))
  refine ⟨m, ?_⟩
  rw [map_sub, sub_eq_zero] at h2
  rw [h2, map_add, map_add, map_nsmul _ l, H.eta_q, map_nsmul _ k, map_nsmul _ 2, H.two_eta,
    map_nsmul, nsmul_zero, nsmul_zero, zero_add, add_zero]

/-- *The element on $`D` is $`\eta^2u`* for some $`u` with $`2u = 0`. -/
theorem exists_eta_eta {d : H.S.Group} (hd : d ∈ H.F.stage 16) :
    ∃ u, 2 • u = 0 ∧ H.η'.hom (H.η u) = d := by
  obtain ⟨z, rfl⟩ := H.exists_eta hd
  have h5 : z ∈ H.F93.stage 5 := by
    rw [← H.stage_93 (by lia : (0 : ℤ) ≤ 5) (by decide), H.F93.stage_zero]
    trivial
  have h6 : z ∈ H.F93.stage 6 := by_contra fun h ↦
    H.eta_five z h5 h (H.F.antitone (by lia : (7 : ℤ) ≤ 16) hd)
  rw [H.stage_93 (by lia : (6 : ℤ) ≤ 10) (by decide)] at h6
  -- the classes in filtration 10 and 11 do not contribute
  have step : ∀ s ∈ [(10 : ℤ), 11], ∀ z ∈ H.F93.stage s, ∃ z' ∈ H.F93.stage (s + 1),
      H.η'.hom z' = H.η'.hom z := by
    intro s hs z hz
    rw [← add_zero s] at hz
    obtain ⟨b, hb⟩ := exists_detectsAt H.finite_N hz
    obtain ⟨a, ha, hab⟩ := H.lines s hs b (mem_permanentCycles hb)
    obtain ⟨x, hx⟩ := Detects.exists_of_mem (X := H.U) (x := (95, s)) (Set.mem_singleton _) ha
    refine ⟨z - H.q.hom x, ?_, by rw [map_sub, H.eta_q, sub_zero]⟩
    have h := (mem_stage_succ_iff H.finite_N (Detects.sub hb (H.q.detects hx))).2 hab
    rwa [add_zero] at h
  obtain ⟨z₁, h1, e1⟩ := step 10 (by simp) z h6
  obtain ⟨z₂, h2, e2⟩ := step 11 (by simp) z₁ h1
  rw [show (11 + 1 : ℤ) = 12 from rfl, H.stage_93 (by lia : (12 : ℤ) ≤ 13) (by decide)] at h2
  obtain ⟨m, hm⟩ := H.eta_of_13 h2
  have hu : 2 • H.u = 0 := by
    have h := H.raises_L 12 _ (H.u_mem)
    obtain ⟨M, hM⟩ := (filtration H.finite_L).exists_stage_eq_bot
    have h3 : (filtration H.finite_L).stage 13 ≤ ⊥ := by
      rcases le_total 13 M with h | h
      · rw [stage_eq_of_page H.finite_L H.finite_92 h fun s h1 _ ↦
          ⟨200, by lia, H.gone_92 s h1⟩, hM]
      · exact hM ▸ (filtration H.finite_L).antitone h
    exact AddSubgroup.mem_bot.1 (h3 h)
  exact ⟨m • H.u, by rw [nsmul_left_comm, hu, nsmul_zero], by
    rw [map_nsmul, map_nsmul, ← hm, e2, e1]⟩

/-- *The doubles are $`F^{16}`.* -/
theorem multiples_eq : multiples H.S.Group 2 = H.F.stage 16 := by
  refine le_antisymm ?_ fun d hd ↦ ?_
  · rintro _ ⟨x, rfl⟩
    exact H.two_nsmul_mem_16 x
  · obtain ⟨u, hu, rfl⟩ := H.exists_eta_eta hd
    exact eta_eta_mem_multiples H.exact_W H.two_W H.extend hu

/-- *The group*, if the hypotheses hold. -/
theorem nonempty_addEquiv : Nonempty (G ≃+ (Fin 5 → ZMod 2) × ZMod 4) := by
  obtain ⟨e⟩ := nonempty_addEquiv_of_two_layers (G := H.S.Group) (p := 2) (n := 5) (k := 1)
    H.card_eq H.four_nsmul (by rw [H.multiples_eq, H.card_16, pow_one])
  exact ⟨H.equiv.symm.trans (e.trans
    ((AddEquiv.refl _).prodCongr (AddEquiv.piUnique fun _ : Fin 1 ↦ ZMod (2 ^ 2))))⟩

end Stem94Two

/-- *Conditional: the 2-primary part of the stem $`94` is
$`\mathbb{Z}/4 \oplus (\mathbb{Z}/2)^5`*, if the hypotheses `Stem94Two` hold. -/
theorem twoPrimary_stableStem_94 (H : Stem94Two (TwoPrimaryStem 94)) :
    Nonempty (TwoPrimaryStem 94 ≃+ (Fin 5 → ZMod 2) × ZMod 4) :=
  H.nonempty_addEquiv

end AtlasOfSpheres.Conditional
