import AtlasOfSpheres.TauCeti
import AtlasOfSpheres.Theory.Conditional.ImagesAndLayers
import AtlasOfSpheres.Theory.Conditional.Rows

/-!
# Conditional: the 2-primary part of the stem 110 from named hypotheses

*Conditional.* The theorem of this file has hypotheses that are not proved in Lean: rows of the
tables of Lin, Wang and Xu, their reading in homotopy, and one fact about $`\mathit{tmf}`. So
nothing here proves the stem, and no statement of the atlas uses this file. It shows what the value
rests on, and Lean checks the steps from there: if the hypotheses hold, the 2-primary part of the
stable stem 110 is $`(\mathbb{Z}/2)^8 \oplus (\mathbb{Z}/4)^2`.

*The hypotheses.*

* `HasRows E 110 rows110`: the 68 lines of the table for the stem 110, literally.
* `ConvergesTo E 110 _`: the spectral sequence converges to the 2-primary part. For the Adams
  spectral sequence this is standard; neither it nor its convergence is formalized.
* `Doubles`: two multiplications by $`2`, from filtration 10 to 11 and from 18 to 22.
* `CofibreRows`: the exact sequence of $`S/2`, ten rows for $`S \to S/2`, and that the targets of
  these rows are not hit in $`S/2`. The last point is a field of its own (`Reading.not_hit`).
* `TmfDetection`: a map to a group killed by $`4` that is not zero on an element of filtration 22.

*The deduction.* The rows give twelve classes, so the order is $`2^{12}`. The kernel of
$`\pi_{110}(S) \to \pi_{110}(S/2)` is $`2\pi`, and the image has at least $`2^{10}` elements, so
$`|2\pi| \leq 4`. The two doubles are different and not zero, so $`|2\pi| = 4`. This leaves
$`(\mathbb{Z}/2)^8 \oplus (\mathbb{Z}/4)^2` and $`(\mathbb{Z}/2)^9 \oplus \mathbb{Z}/8`. In the
second case the element of filtration 22 is four times another one, and then its image in
$`\pi_{110}(\mathit{tmf}) \cong \mathbb{Z}/4` is zero (`four_nsmul_eq_zero`).

*What it does not say.* As in `ThreePrimary.lean`, $`E` is any spectral sequence with these
properties. `TwoPrimary110Model.lean` shows that the hypotheses do not contradict each other, and
that without `TmfDetection` they allow an element of order 8.

## Generality

The list of rows and the filtrations are those of the stem 110. The counting is general
(`Rows.lean`), and so is the group theory (`ImagesAndLayers.lean`).

## References

* W. Lin, G. Wang, Z. Xu, _Machine proofs for Adams differentials and extension problems_,
  arXiv 2412.10876v2, Notations 3.5 and 3.6; their tables, Zenodo 14875701: `S0_AdamsE2_ss.csv`,
  `C2_AdamsE2_ss.csv`, `cofseq_S0__C2__S0.csv`.
* R. Bruner, J. Rognes, _The Adams spectral sequence for topological modular forms_, Proposition
  11.83 and Table 9.4.
-/

namespace AtlasOfSpheres.Conditional

open TauCeti

/-- *The rows of the stem 110* in `S0_AdamsE2_ss.csv`, in the order of the file: the filtration, and
whether the class is a permanent cycle that is not hit (level 9000), is hit by a $`d_r` (level
$`r`), or supports a $`d_r` (level $`10000 - r`). No line of the stem is left open there. -/
def rows110 : List Row :=
  [(6, .permanent), (7, .hit 2), (8, .permanent), (9, .permanent), (10, .permanent),
   (10, .permanent), (10, .supports 2), (11, .hit 2), (11, .permanent), (13, .supports 3),
   (13, .supports 2), (14, .hit 3), (14, .hit 5), (14, .supports 3), (15, .permanent),
   (15, .supports 3), (16, .permanent), (16, .permanent), (16, .supports 3),
   (16, .supports 3), (17, .hit 2), (17, .permanent), (18, .hit 2), (18, .permanent),
   (18, .supports 2), (18, .supports 2), (19, .hit 4), (19, .hit 4), (19, .supports 2),
   (19, .supports 2), (20, .hit 2), (20, .supports 2), (20, .supports 2), (21, .supports 2),
   (21, .supports 2), (21, .supports 2), (22, .hit 3), (22, .permanent), (22, .supports 2),
   (23, .supports 3), (23, .supports 2), (24, .supports 2), (24, .supports 2), (25, .hit 2),
   (25, .supports 3), (25, .supports 2), (26, .supports 2), (27, .supports 2),
   (27, .supports 2), (28, .hit 2), (28, .hit 4), (28, .supports 2), (29, .hit 2),
   (29, .supports 3), (31, .hit 2), (34, .hit 2), (34, .supports 4), (34, .supports 3),
   (35, .hit 2), (36, .hit 2), (37, .supports 4), (39, .hit 4), (40, .hit 4), (43, .hit 4),
   (46, .supports 3), (47, .hit 2), (48, .hit 2), (49, .hit 2), (50, .hit 2), (51, .hit 2),
   (52, .hit 4), (53, .hit 3), (54, .hit 3)]

/-- All differentials of the table have length at least $`2`. -/
lemma alive_two_rows110 : ∀ x ∈ rows110, x.2.Alive 2 := by decide +kernel

/-- From the page $`6` on only permanent lines are left. -/
lemma permanent_of_alive_six_rows110 : ∀ x ∈ rows110, x.2.Alive 6 → x.2 = .permanent := by
  decide +kernel

/-- The number of permanent lines in the filtration $`s`. -/
def permanent110 (s : ℕ) : ℕ := rows110.count ((s : ℤ), .permanent)

/-- Twelve classes survive. -/
lemma prod_permanent110 : ∏ s ∈ Finset.range 23, 2 ^ permanent110 s = 2 ^ 12 := by decide +kernel

/-- *The rows for $`S \to S/2`* in `cofseq_S0__C2__S0.csv` (column `iC` equal to $`0`, level
$`10000 - j`): the filtration of the class in $`S` and the jump $`j` to the filtration of its image.
The jump is $`0` except for the class in filtration 17. -/
def imageRows110 : List (ℤ × ℤ) :=
  [(6, 0), (8, 0), (9, 0), (10, 0), (10, 0), (15, 0), (16, 0), (16, 0), (17, 1), (18, 0)]

/-- The number of these rows with target in the filtration $`t`. -/
def targets110 (t : ℕ) : ℕ := imageRows110.countP fun x ↦ x.1 + x.2 = (t : ℤ)

/-- There are ten rows. -/
lemma prod_targets110 : ∏ t ∈ Finset.range 19, 2 ^ targets110 t = 2 ^ 10 := by decide +kernel

section Hypotheses

variable {E : StemSpectralSequence} {G : Type*} [AddCommGroup G]

/-- *Two multiplications by 2* (table): `cofseq_S0__C2__S0.csv`, column `iC` equal to $`2`, the rows
from filtration 10 to 11 (jump 1) and from 18 to 22 (jump 4). The targets are permanent lines of
`rows110`, so they are not hit. -/
structure Doubles (C : ConvergesTo E 110 G) : Prop where
  /-- Some $`2z` has filtration exactly $`11`. -/
  from_ten : ∃ z ∈ C.stage 10, 2 • z ∈ C.stage 11 ∧ 2 • z ∉ C.stage 12
  /-- Some $`2z` with $`z` of filtration at least $`18` has filtration exactly $`22`. -/
  from_eighteen : ∃ z ∈ C.stage 18, 2 • z ∈ C.stage 22 ∧ 2 • z ∉ C.stage 23

/-- *The cofibre of 2 in the stem 110*: the exact sequence
$`\pi_{110}(S) \xrightarrow{2} \pi_{110}(S) \xrightarrow{i} \pi_{110}(S/2)` at the 2-primary part,
and ten rows of a table with their reading. -/
structure CofibreRows (G : Type*) [AddCommGroup G] where
  /-- The group $`\pi_{110}(S/2)`. -/
  P : Type
  [groupP : AddCommGroup P]
  /-- Its Adams filtration. -/
  D : FiniteFiltration P
  /-- The map $`i`. -/
  i : G →+ P
  /-- *Exactness* (print). -/
  exact : ∀ y, i y = 0 ↔ ∃ z, 2 • z = y
  /-- *The rows* `imageRows110` (table), read as in `Reading`: the rows themselves, and that their
  targets are not hit in $`S/2`. For the second, `C2_AdamsE2_ss.csv` has level 9000 at all ten
  targets; the one open differential out of the stem 111 of $`S/2`, a $`d_5` or longer from
  filtration 15, ends in filtration 20 or higher, above all of them. -/
  reading : ∀ t : ℕ, Nonempty (Reading D i.range t (targets110 t))

/-- *Detection in $`\mathit{tmf}`* (print): a map from the stem to a group killed by $`4` that is
not zero on some element of filtration at least $`22`.

Source: $`\pi_{110}(\mathit{tmf})` is $`\mathbb{Z}/4` at $`2`, and the image of $`\bar\kappa\{w\}^2`
is twice a generator (Bruner–Rognes, Proposition 11.83 and Table 9.4, row 110). The classes of
$`\bar\kappa` and $`\{w\}` have the filtrations $`4` and $`9`, so the product has filtration at
least $`4 + 9 + 9 = 22`; this step is ours. -/
structure TmfDetection (C : ConvergesTo E 110 G) where
  /-- The group $`\pi_{110}(\mathit{tmf})` at $`2`. -/
  T : Type
  [groupT : AddCommGroup T]
  /-- The Hurewicz map. -/
  h : G →+ T
  /-- The target is killed by $`4`. -/
  four_nsmul : ∀ t : T, 4 • t = 0
  /-- An element of filtration at least $`22` is detected. -/
  detects : ∃ c ∈ C.stage 22, h c ≠ 0

end Hypotheses

section Groups

variable {E : StemSpectralSequence} {G : Type*} [AddCommGroup G]

/-- *The order alone*: from the rows and convergence, $`|G| = 2^{12}`, and $`F^{22}` has order
$`2`, with $`F^{23} = 0`. -/
theorem card_twoPrimary_110 (h : HasRows E 110 rows110) (C : ConvergesTo E 110 G) :
    Nat.card G = 2 ^ 12 ∧ Nat.card (C.stage 22) = 2 ∧ C.stage 23 = ⊥ := by
  have hg : ∀ s, Nat.card (C.Gr s) = 2 ^ rows110.count (s, .permanent) :=
    h.card_gr alive_two_rows110 permanent_of_alive_six_rows110 C
  have hle : ∀ x ∈ rows110, x.2 = .permanent → x.1 ≤ 22 := by decide +kernel
  have h23 : C.stage 23 = ⊥ := C.stage_eq_bot fun s hs ↦ by
    rw [hg, List.count_eq_zero.2 fun hx ↦ absurd (hle _ hx rfl) (by lia), pow_zero]
  refine ⟨?_, ?_, h23⟩
  · rw [C.card_eq_prod (N := 23) h23, ← prod_permanent110]
    exact Finset.prod_congr rfl fun s _ ↦ hg s
  · rw [C.card_step 22, hg, show (22 : ℤ) + 1 = 23 from rfl, h23, AddSubgroup.card_bot, mul_one]
    decide +kernel

/-- The rows for $`S \to S/2` give $`|2G| \leq 4`. -/
theorem CofibreRows.card_multiples_le (K : CofibreRows G) (hG : Nat.card G = 2 ^ 12) :
    Nat.card (multiples G 2) ≤ 4 := by
  let _ := K.groupP
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  have : Finite K.i.range := Set.finite_range K.i
  have h1 : 2 ^ 10 ≤ Nat.card K.i.range := by
    rw [← prod_targets110]
    exact K.D.prod_le_card K.i.range fun t _ ↦ (K.reading t).some.le_card
  have h2 := StemSpectralSequence.card_ker_mul_card_range K.i
  have h3 : K.i.ker = multiples G 2 := AddSubgroup.ext fun y ↦ K.exact y
  rw [h3, hG] at h2
  by_contra h4
  have := Nat.mul_le_mul (Nat.succ_le_of_lt (not_le.1 h4)) h1
  lia

/-- The two doubles give $`|2G| \geq 3`. -/
theorem Doubles.three_le {C : ConvergesTo E 110 G} [Finite G] (d : Doubles C) :
    3 ≤ Nat.card (multiples G 2) := by
  obtain ⟨y, -, -, hy⟩ := d.from_ten
  obtain ⟨z, -, hz, hz'⟩ := d.from_eighteen
  have h12 : C.stage 22 ≤ C.stage 12 := C.antitone (by lia)
  let f : Fin 3 → multiples G 2 := ![0, ⟨2 • y, y, rfl⟩, ⟨2 • z, z, rfl⟩]
  have hf : Function.Injective f := by
    have h1 : 2 • y ≠ 0 := fun h ↦ hy (h ▸ zero_mem _)
    have h2 : 2 • z ≠ 0 := fun h ↦ hz' (h ▸ zero_mem _)
    have h3 : 2 • y ≠ 2 • z := fun h ↦ hy (h ▸ h12 hz)
    intro a b hab
    have hab := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;>
      first | rfl | exact (h1 hab).elim | exact (h1 hab.symm).elim | exact (h2 hab).elim |
        exact (h2 hab.symm).elim | exact (h3 hab).elim | exact (h3 hab.symm).elim
  simpa using Nat.card_le_card_of_injective f hf

/-- *The 2-primary stem 110 from the hypotheses*, for any group to which $`E` converges. -/
theorem nonempty_addEquiv_twoPrimary_110 (h : HasRows E 110 rows110) (C : ConvergesTo E 110 G)
    (d : Doubles C) (K : CofibreRows G) (t : TmfDetection C) :
    Nonempty (G ≃+ (Fin 8 → ZMod 2) × (Fin 2 → ZMod 4)) := by
  let _ := t.groupT
  obtain ⟨hG, h22, h23⟩ := card_twoPrimary_110 h C
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; positivity)
  have hle := K.card_multiples_le hG
  have h4 : Nat.card (multiples G 2) = 4 := by
    have h3 := d.three_le
    have hd := hG ▸ AddSubgroup.card_addSubgroup_dvd_card (multiples G 2)
    by_contra hne
    rw [show Nat.card (multiples G 2) = 3 by lia] at hd
    exact absurd hd (by decide)
  -- the element of filtration 22 that is detected is the double from filtration 18
  obtain ⟨c, hc, hhc⟩ := t.detects
  obtain ⟨z, -, hz, hz'⟩ := d.from_eighteen
  have hc0 : c ≠ 0 := fun h0 ↦ hhc (by rw [h0, map_zero])
  have hz0 : 2 • z ≠ 0 := fun h0 ↦ hz' (h0 ▸ zero_mem _)
  have hcz : 2 • z = c := by
    obtain ⟨a, b, hab⟩ := Nat.card_eq_two_iff.1 h22
    have ha : ∀ u : C.stage 22, u = a ∨ u = b := fun u ↦ by
      have := hab.2 ▸ Set.mem_univ u
      simpa using this
    have key : ∀ u v : C.stage 22, u ≠ 0 → v ≠ 0 → u = v := fun u v hu hv ↦ by
      rcases ha u with rfl | rfl <;> rcases ha v with rfl | rfl <;>
        rcases ha 0 with h0 | h0 <;> simp_all
    exact congrArg Subtype.val (key ⟨_, hz⟩ ⟨c, hc⟩ (fun h0 ↦ hz0 (congrArg Subtype.val h0))
      fun h0 ↦ hc0 (congrArg Subtype.val h0))
  have h2c : 2 • c = 0 := by
    have := card_nsmul_eq_zero' (x := (⟨c, hc⟩ : C.stage 22))
    rw [h22] at this
    exact congrArg Subtype.val this
  exact nonempty_addEquiv_of_two_layers (p := 2) (n := 8) (k := 2) hG
    (four_nsmul_eq_zero hle hcz h2c t.h t.four_nsmul hhc) h4

end Groups

/-- The 2-primary part of the stable stem $`\pi^s_n` of the atlas: its elements of order a power of
$`2`. -/
abbrev TwoPrimaryStem (n : ℤ) : Type := AddCommGroup.primaryComponent (StableStem n) 2

/-- *Conditional: the 2-primary part of $`\pi^s_{110}` is
$`(\mathbb{Z}/2)^8 \oplus (\mathbb{Z}/4)^2`*, if a spectral sequence with the rows `rows110`
converges to it and `Doubles`, `CofibreRows` and `TmfDetection` hold. The group in the conclusion is
that of the atlas; the hypotheses are not proved in Lean. -/
theorem twoPrimary_stableStem_110 {E : StemSpectralSequence} (h : HasRows E 110 rows110)
    (C : ConvergesTo E 110 (TwoPrimaryStem 110)) (d : Doubles C)
    (K : CofibreRows (TwoPrimaryStem 110)) (t : TmfDetection C) :
    Nonempty (TwoPrimaryStem 110 ≃+ (Fin 8 → ZMod 2) × (Fin 2 → ZMod 4)) :=
  nonempty_addEquiv_twoPrimary_110 h C d K t

end AtlasOfSpheres.Conditional
