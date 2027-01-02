# The hypotheses of the conditional stems, as cards

*Written by `scripts/conditional_cards.py` from `conditional-inputs.yaml` and the Lean files; do not edit.*

The theorems in `lean/AtlasOfSpheres/Theory/Conditional/` say what follows if these 279 statements hold. None is proved in Lean, so what the
theorems are worth is decided here. What such a theorem gives and does not give: [`conditional-stems.md`](conditional-stems.md).

"Read again" means: by a reader who saw the claim, the Lean statement and the source, but not our notes. The readers so far are language models; no expert has
read this. *confirmed*: the source says it. *partly*: the source says less, or a step is missing; the note says which. *not checked*: the source was not at hand.
State: 247 confirmed, 6 not read again, 26 partly.

## `rows-110`

The Adams spectral sequence of the sphere at 2 has in stem 110 these 73 classes on its page 2, with these fates. Twelve are permanent cycles that are not hit.

- Kind: table
- Used in: `twoPrimary_stableStem_110`, `twoPrimary_stableStem_110_of_map`, `stableStem_110`, `stableStem_110_of_map`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 110
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **partly**. The Lean list agrees with the file line by line (compared by program) and with the size of the basis. But it has 73 classes, not 68 as the claim says; twelve are permanent and not hit, as claimed. The hits also match the differentials out of stem 111, and no differential into or out of stem 110 is undetermined. *Since then:* The number in the claim is corrected.

In Lean (`TwoPrimary110.lean`, `rows110`, fingerprint `3fb5a564bae3`):

```lean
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
```

<details><summary>The comment in Lean</summary>

*The rows of the stem 110* in `S0_AdamsE2_ss.csv`, in the order of the file: the filtration, and whether the class is a permanent cycle that is not hit (level 9000), is hit by a $`d_r` (level $`r`), or supports a $`d_r` (level $`10000 - r`). No line of the stem is left open there.

</details>

## `rows-form`

What a list of lines says: the order of each group on page 2, and the orders of the images of the differentials into and out of the stem.

- Kind: table
- Used in: `twoPrimary_stableStem_110`, `twoPrimary_stableStem_110_of_map`, `stableStem_110`, `stableStem_110_of_map`, `twoPrimary_stem‹n›`, `stableStem_‹n›`
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. A line gives a basis element of Z_{r-1}/Z_r or of B_r/B_{r-1}, so counting lines gives the orders in Lean. This needs that no differential into or out of the stem is undetermined ([NULL] with a level other than 9000); that holds for 110, 15 and 31, but the table has such lines in some stems from 67 on, so it must be tested for every n used.

In Lean (`Rows.lean`, `HasRows`, fingerprint `60d5d323b7e9`):

```lean
structure HasRows (E : StemSpectralSequence) (n : ℤ) (L : List Row) : Prop where
  /-- The basis of the page $`2`. -/
  card_two : ∀ s, Nat.card (E.group 2 (n, s)) = 2 ^ L.countP (·.1 = s)
  /-- The differentials out of the stem. -/
  card_out : ∀ r (hr : 2 ≤ r) s,
    Nat.card (E.diff r (n, s) (n - 1, s + r)).range = 2 ^ L.count (s, .supports r)
  /-- The differentials into the stem. -/
  card_in : ∀ r (hr : 2 ≤ r) s,
    Nat.card (E.diff r (n + 1, s - r) (n, s)).range = 2 ^ L.count (s, .hit r)
```

<details><summary>The comment in Lean</summary>

*The table $`L` is right for the stem $`n`.* The page $`2` has one basis element for each line; the image of the $`d_r` out of $`(n, s)` has one for each line there that supports a $`d_r`; the image of the $`d_r` into $`(n, s)` has one for each line there that is hit by a $`d_r`.

</details>

## `convergence`

The spectral sequence converges to the 2-primary or the 3-primary part of the stable stem, which is finite, with a finite filtration in each stem.

- Kind: standard
- Used in: `all`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 2.2.3 (p. 50) and Theorem 4.4.1 (p. 128); finite by Theorem 1.1.8 (p. 3); the vanishing in high filtration, 3.4.5 (p. 87) at 2 and 5.1.23(a) (p. 166) at 3
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **partly**. The two cited theorems give a filtration whose graded group is E_infinity (at 2 of the completed group, at 3 for a p-local spectrum). They do not say that the group is finite, that the filtration is finite in a stem, or that E_r is constant for large r. These need Serre's theorem and the vanishing of Ext in high filtration. *Since then:* The three missing places are added to the sources.

In Lean (`PageOrders.lean`, `ConvergesTo`, fingerprint `b1f9f7e28bdd`):

```lean
structure ConvergesTo (E : StemSpectralSequence) (n : ℤ) (G : Type*) [AddCommGroup G]
    extends FiniteFiltration G where
  /-- The quotients of the filtration are the groups on all late pages. -/
  gr_equiv : ∀ s, ∃ r₀, ∀ r (hr : 2 ≤ r), r₀ ≤ r →
    Nonempty (toFiniteFiltration.Gr s ≃+ E.group r (n, s))
```

<details><summary>The comment in Lean</summary>

The spectral sequence $`E` *converges to* the group $`G` in the stem $`n`: $`G` has a finite filtration, and for each $`s` the quotient $`F^s/F^{s+1}` is $`E_r^{n,s}` for all large $`r`.

</details>

## `two-raises`

Multiplication by 2 raises the Adams filtration by at least 1, because 2 has filtration 1.

- Kind: standard
- Used in: `twoPrimary_stem‹n›`, `stableStem_‹n›`
- Source: Ravenel, Complex cobordism, 2nd ed., Lemma 3.1.3(b) (p. 60) with Theorem 2.3.3 (p. 54)
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The card names no source, but Ravenel has it: h_0 represents 2, and the pairing of the spectral sequences is compatible with the product in homotopy, so filtrations add.

In Lean (`Reader.lean`, `Hypotheses.two_nsmul`, fingerprint `5dc34cc07dc2`):

```lean
  two_nsmul : ∀ s, ∀ x ∈ conv.stage s, 2 • x ∈ conv.stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*$`2` raises the filtration* (standard): $`2` has filtration $`1`.

</details>

## `doubles-110`

Some element of filtration 10 in stem 110 has a double of filtration exactly 11, and some element of filtration 18 has one of filtration exactly 22.

- Kind: table
- Used in: `twoPrimary_stableStem_110`, `twoPrimary_stableStem_110_of_map`, `stableStem_110`, `stableStem_110_of_map`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 110, iC = 2
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The lines are (iC 2, s 10, [2] to [1], level 9999) and (iC 2, s 18, [2] to [0], level 9996), so jumps 1 and 4; both targets are permanent and not hit in S0_AdamsE2_ss.csv. Notation 3.6 spells out only iC = 1; the reading of iC = 2 as multiplication by 2 is the analogous one, and the matching iC = 0 lines (levels 1 and 4) agree with it.

In Lean (`TwoPrimary110.lean`, `Doubles`, fingerprint `2e507b58905f`):

```lean
structure Doubles (C : ConvergesTo E 110 G) : Prop where
  /-- Some $`2z` has filtration exactly $`11`. -/
  from_ten : ∃ z ∈ C.stage 10, 2 • z ∈ C.stage 11 ∧ 2 • z ∉ C.stage 12
  /-- Some $`2z` with $`z` of filtration at least $`18` has filtration exactly $`22`. -/
  from_eighteen : ∃ z ∈ C.stage 18, 2 • z ∈ C.stage 22 ∧ 2 • z ∉ C.stage 23
```

<details><summary>The comment in Lean</summary>

*Two multiplications by 2* (table): `cofseq_S0__C2__S0.csv`, column `iC` equal to $`2`, the rows from filtration 10 to 11 (jump 1) and from 18 to 22 (jump 4). The targets are permanent lines of `rows110`, so they are not hit.

</details>

## `tower`

The same for a list of doubles; where one row ends in the filtration in which the next begins, both speak of the same class. That is not automatic, and the program that writes the stems compares the classes in each stem.

- Kind: table
- Used in: `twoPrimary_stem‹n›`, `stableStem_‹n›`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **partly**. The form is right, and in stems 15 and 31 every doubling ends on the same class as the next begins (15: filtrations 4 to 8; 31: 11 to 16). In stems 1-126 every pair of determined lines that meets in a filtration agrees modulo hit classes. It is not a general rule: in stem 127 the line from filtration 15 ends on [4], while one of the two lines starting in 16 begins on [0], another class (the other, on [4], has an undetermined target), so the classes must be compared for every stem used; I did not see the Lean lists of the single stems. *Since then:* The program compares the classes for every stem that is used, and none of the 70 stems lies beyond 89.

In Lean (`CyclicTower.lean`, `Tower`, fingerprint `e672e68b2d2e`):

```lean
structure Tower (F : FiniteFiltration G) (L : List (ℤ × ℤ)) where
  /-- The element of each row. -/
  z : ℕ → G
  /-- *The rows*: the source. -/
  mem : ∀ k (hk : k < L.length), z k ∈ F.stage L[k].1
  /-- *The rows*: the target is reached. -/
  double_mem : ∀ k (hk : k < L.length), 2 • z k ∈ F.stage (L[k].1 + L[k].2)
  /-- *The rows*: the target is not hit. -/
  double_not_mem : ∀ k (hk : k < L.length), 2 • z k ∉ F.stage (L[k].1 + L[k].2 + 1)
  /-- *The rows*: if the next row begins where a row ends, then the target of the one and the source
  of the other are the same class. -/
  next : ∀ k (hk : k + 1 < L.length), L[k + 1].1 = L[k].1 + L[k].2 →
    2 • z k - z (k + 1) ∈ F.stage (L[k + 1].1 + 1)
```

<details><summary>The comment in Lean</summary>

*The rows of a tower.* A row $`(s, j)` of the list says: some $`z` in $`F^s` has $`2z` in $`F^{s + j}` and not in $`F^{s + j + 1}`. The last field says that two rows of which one ends where the next begins speak of the same class there.

</details>

## `exact-moore`

An element of the stable stem maps to zero in the homotopy of S/2 if and only if it is twice an element, also on the 2-primary parts.

- Kind: standard
- Used in: `twoPrimary_stableStem_110`, `stableStem_110`
- Source: none named; a standard fact
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. Standard: the long exact sequence of the cofibre sequence of 2, and localization is exact. The card names no source; I read it only for the prime 3.

In Lean (`Reader.lean`, `CofibreRows.exact`, fingerprint `b356b0c13210`):

```lean
  exact : ∀ y, i y = 0 ↔ ∃ z, 2 • z = y
```

<details><summary>The comment in Lean</summary>

*Exactness* (standard).

</details>

## `image-rows-110`

Ten classes of stem 110 have a nonzero image under S -> S/2, in the given filtrations; the targets are independent. For the class in filtration 17 the image has filtration 18, for the others the same filtration.

- Kind: table
- Used in: `twoPrimary_stableStem_110`, `twoPrimary_stableStem_110_of_map`, `stableStem_110`, `stableStem_110_of_map`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 110, iC = 0
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The ten lines of iC = 0 with a level above 5000 are those of Lean: nine of level 10000 and one of level 9999 (filtration 17 to 18). The targets in filtrations 10, 16 and 18 are independent, also modulo classes that are hit.

In Lean (`TwoPrimary110.lean`, `imageRows110`, fingerprint `d343af0aa28b`):

```lean
def imageRows110 : List (ℤ × ℤ) :=
  [(6, 0), (8, 0), (9, 0), (10, 0), (10, 0), (15, 0), (16, 0), (16, 0), (17, 1), (18, 0)]
```

<details><summary>The comment in Lean</summary>

*The rows for $`S \to S/2`* in `cofseq_S0__C2__S0.csv` (column `iC` equal to $`0`, level $`10000 - j`): the filtration of the class in $`S` and the jump $`j` to the filtration of its image. The jump is $`0` except for the class in filtration 17. The targets are not hit in $`S/2` (`Reading.not_hit`): `C2_AdamsE2_ss.csv` has level 9000 at all ten; the one open differential out of the stem 111 of $`S/2`, a $`d_5` or longer from filtration 15, ends in filtration 20 or higher, above all of them.

</details>

## `not-hit`

The targets of these rows are not hit by a differential of S/2, and no combination of them is. For stem 110 all ten have level 9000, and no open differential out of stem 111 of S/2 can reach filtration 18 or lower.

- Kind: table
- Used in: `twoPrimary_stableStem_110`, `stableStem_110`
- Source: Lin, Wang, Xu, Zenodo 14875701, C2_AdamsE2_ss.csv, stems 110 and 111
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. All ten targets lie in the span of lines of level 9000, and no combination of them lies in the span of the hit classes of its filtration. The only undetermined differential out of stem 111 starts in filtration 15 and has length at least 5, so it lands in filtration 20 or higher. Level 9000 alone says only 'permanent cycle'; 'not hit' follows from the complete list of hit classes.

In Lean (`ImagesAndLayers.lean`, `Reading.not_hit`, fingerprint `36a0cd3efd7c`):

```lean
  not_hit : ∀ b ∈ R, symbol b = 0 → b = 0

structure Reading {P : Type*} [AddCommGroup P] (D : FiniteFiltration P) (K : AddSubgroup P)
    (t : ℤ) (m : ℕ) where
  /-- The permanent cycles of $`E_2(S/2)` in the filtration $`t`. -/
  Z : Type
  [groupZ : AddCommGroup Z]
  /-- The class of a permanent cycle in $`F^t/F^{t+1}`; it is zero if and only if it is hit. -/
  symbol : Z →+ D.Gr t
  /-- The span of the targets of the rows. -/
  R : AddSubgroup Z
  /-- The targets are independent. -/
  card_R : Nat.card R = 2 ^ m
  /-- *The rows.* A target is the class of an element of $`K`, the image of $`i`. -/
  row : ∀ b ∈ R, symbol b ∈ D.classes K t
  /-- *The other table.* No target but zero is hit by a differential of $`S/2`. -/
  not_hit : ∀ b ∈ R, symbol b = 0 → b = 0
```

<details><summary>The comment in Lean</summary>

*The other table.* No target but zero is hit by a differential of $`S/2`.

</details>

## `moore-map`

For a stem n >= 1: the map S -> S/2 gives a map of the Adams spectral sequences that converges to the map of the homotopy groups; both filtrations are finite; the sphere's sequence has the 2-primary stem as its limit; and an element goes to zero in S/2 if and only if it is twice an element. The last field, the rows, has cards of its own.

- Kind: standard
- Used in: `twoPrimary_stableStem_23`, `stableStem_23`, `twoPrimary_stableStem_45`, `stableStem_45`, `twoPrimary_stableStem_66`, `stableStem_66`, `twoPrimary_stableStem_72`, `stableStem_72`, `twoPrimary_stableStem_110_of_map`, `stableStem_110_of_map`, `twoPrimary_stem‹n›`, `stableStem_‹n›`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 2.1.1 (pp. 41-42), Lemma 2.1.12 (p. 46), Theorem 3.4.5 (p. 87): convergence and finiteness. That a map of spectra gives a map of the sequences is standard; no page found
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. True for n >= 1; for n = 0 it is false (the 2-adic integers, an infinite filtration), and no stem 0 is used. The kernel is right because 2 is bijective on the odd part. No page was found that states the naturality of the sequence as a theorem; it is immediate from the construction. *Since then:* n >= 1 and the places in Ravenel are added.

In Lean (`MapOfStems.lean`, `CofibreMap`, fingerprint `6c82aa55ab57`):

```lean
structure CofibreMap (n : ℤ) (L : List (ℤ × ℤ)) (G : Type*) [AddCommGroup G] where
  /-- The Adams spectral sequence of $`S` (standard), converging in the stem $`n`. -/
  X : ConvergingStem n
  /-- The one of $`S/2` (standard). -/
  Y : ConvergingStem n
  /-- The map $`i`, as a map of converging spectral sequences (standard). -/
  φ : X ⟶ Y
  /-- Finiteness of the filtration for $`S` (standard). -/
  finite_X : X.IsFinite
  /-- Finiteness of the filtration for $`S/2` (standard). -/
  finite_Y : Y.IsFinite
  /-- The limit is $`G`. -/
  e : X.Group ≃+ G
  /-- *Exactness* (standard). -/
  exact : ∀ y, onGroups φ y = 0 ↔ ∃ z, 2 • z = y
  /-- *The rows for $`i`* (two tables), on the page $`2` except for those with a jump. -/
  rows : ∀ t : ℕ, MapRows φ L t
```

<details><summary>The comment in Lean</summary>

*The cofibre of $`2`, as a map of converging spectral sequences.* The group $`G` is the limit for $`S`; the fields are the hypotheses.

</details>

## `map-rows`

For the rows of S -> S/2 (for the stems 108 and 109: of S/2 -> S^1) with target in one filtration: the targets are independent; a target of a row of jump 0 is the image, on page 2, of a permanent cycle; no combination of the targets but zero is hit in the target of the map.

- Kind: table
- Used in: `twoPrimary_stableStem_23`, `stableStem_23`, `twoPrimary_stableStem_45`, `stableStem_45`, `twoPrimary_stableStem_66`, `stableStem_66`, `twoPrimary_stableStem_72`, `stableStem_72`, `twoPrimary_stableStem_110_of_map`, `stableStem_110_of_map`, `twoPrimary_stem‹n›`, `stableStem_‹n›`, `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 0; C2_AdamsE2_ss.csv. For the stem 109: iC = 1 in stem 110; S0_AdamsE2_ss.csv
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15; (3.4) gives a target only modulo boundaries
- Source: this atlas, scripts/conditional_map.py computes the image on page 2 from the relations of the data set; it is the target, not only modulo boundaries, in all rows of jump 0 that are used
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. (3.4) gives a target only modulo boundaries, Lean asks for equality on page 2. The reader computed the images with a program of its own: equality in all 174 rows of jump 0 and in the four for the stem 109. The targets are independent and not hit; open differentials of S/2 out of the next stem (for 61 and 110) end above all of them. *Since then:* The rows for the stem 109 and the remark on boundaries are added.

In Lean (`MapOfStems.lean`, `MapRows`, fingerprint `aef53a6d580f`):

```lean
structure MapRows (φ : X ⟶ Y) (L : List (ℤ × ℤ)) (t : ℕ) where
  /-- The span of the targets of the rows. -/
  R : AddSubgroup ((Y.E.page 2).X (n, (t : ℤ)))
  /-- The targets are independent, one for each row. -/
  card_R : Nat.card R = 2 ^ targets L t
  /-- The span of the targets of the rows with a jump. -/
  J : AddSubgroup ((Y.E.page 2).X (n, (t : ℤ)))
  /-- Without such a row it is zero. No proof uses this; it keeps the rows of jump $`0` from being
  entered as statements about homotopy. -/
  J_eq_bot : (∀ x ∈ L, x.1 + x.2 = t → x.2 = 0) → J = ⊥
  /-- *The rows of jump $`0`*: up to rows with a jump, a target is $`f_*(a)` on the page $`2`, for a
  permanent cycle $`a`. -/
  row : ∀ b ∈ R, ∃ a ∈ permanentCycles X.E (n, (t : ℤ)), b - onPageTwo φ t a ∈ J
  /-- *The rows with a jump*: a target detects some $`f(y)`. This is about homotopy. -/
  jump : ∀ b ∈ J, ∃ y, DetectsAt t b (onGroups φ y)
  /-- *The table of the target*: no target but zero is hit. -/
  not_hit : ∀ b ∈ R, b ∈ boundaries Y.E (n, (t : ℤ)) → b = 0
```

<details><summary>The comment in Lean</summary>

*The rows for a map with target in the filtration $`t`*, on the page $`2`.

</details>

## `map-rows-jump`

For a row with a jump: the target detects the image of some element of the stem. This is a statement about homotopy and cannot be seen on page 2. There is one such row in the stem 110 and there are 20 in 19 of the other stems.

- Kind: table
- Used in: `twoPrimary_stableStem_23`, `stableStem_23`, `twoPrimary_stableStem_66`, `stableStem_66`, `twoPrimary_stableStem_72`, `stableStem_72`, `twoPrimary_stableStem_110_of_map`, `stableStem_110_of_map`, `twoPrimary_stem‹n›`, `stableStem_‹n›`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 0, levels below 10000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Lin, Wang, Xu, arXiv 2412.10879v2, Proposition 2.5(1), p. 8: what an extension says about elements
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. The statement about elements is Proposition 2.5(1) of the companion paper; (3.3) alone does not explain it. The numbers are right: one row in the stem 110, 20 in 19 other stems. *Since then:* The proposition is added to the sources.

In Lean (`MapOfStems.lean`, `MapRows.jump`, fingerprint `96178f316657`):

```lean
  jump : ∀ b ∈ J, ∃ y, DetectsAt t b (onGroups φ y)
```

<details><summary>The comment in Lean</summary>

*The rows with a jump*: a target detects some $`f(y)`. This is about homotopy.

</details>

## `tmf`

The 2-primary part of the 110th homotopy group of tmf is Z/4, and an element of Adams filtration at least 22 in stem 110 has a nonzero image there. The element is kappa-bar times the square of an element w of stem 45; ours is that its filtration is at least 4 + 9 + 9.

- Kind: print, one step ours
- Used in: `twoPrimary_stableStem_110`, `twoPrimary_stableStem_110_of_map`, `stableStem_110`, `stableStem_110_of_map`
- Source: Bruner, Rognes, The Adams spectral sequence for topological modular forms, Proposition 11.83 with its proof (p. 499); Table 9.4, row 110 (p. 340); Theorems 9.26 and 9.27 (pp. 337–338) for the whole group; Table 11.3 (p. 458) for the filtrations
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The proposition names degree 110 expressly: 2 kappa_4 is nonzero and is the image of kappa-bar times the square of {w}, and Table 9.4 gives Z/4 generated by kappa_4. That table lists only the B-power torsion; that this is the whole group needs Theorems 9.26 and 9.27, whose torsion-free part is zero in degree 110. Table 11.3 gives g in filtration 4 and w in filtration 9, so the filtration is at least 22.

In Lean (`TwoPrimary110.lean`, `TmfDetection`, fingerprint `2a7a5813a8e7`):

```lean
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
```

<details><summary>The comment in Lean</summary>

*Detection in $`\mathit{tmf}`* (print): a map from the stem to a group killed by $`4` that is not zero on some element of filtration at least $`22`. Source: $`\pi_{110}(\mathit{tmf})` is $`\mathbb{Z}/4` at $`2`, and the image of $`\bar\kappa\{w\}^2` is twice a generator (Bruner–Rognes, Proposition 11.83 and Table 9.4, row 110). The classes of $`\bar\kappa` and $`\{w\}` have the filtrations $`4` and $`9`, so the product has filtration at least $`4 + 9 + 9 = 22`; this step is ours.

</details>

## `primes-from-5`

The stable stem 110 has no element of prime order 5 or more; the same for 105, 108 and 109.

- Kind: print
- Used in: `stableStem_110`, `stableStem_110_of_map`, `stableStem_109`, `stableStem_108`, `stableStem_105`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 1.1.13 (image of J) and Theorem 1.1.14 (cokernel, in dimensions up to 3pq - 6), p. 5
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. At 5 the range 3pq-6 is 114, so 110 is inside, and it grows with p. The listed cokernel is in stems 38, 45, 76, 83, 86, 93, 114 at 5 and 82, 93 below 114 at 7, nothing in 110; for larger p the first class is above 110. The image of J has no odd torsion in degree 110. *Since then:* The stem 108 was added later; the reader of the cards for 108 confirms it: nothing there at 5, at 7 or from 11 on. The stem 105 was added on 2026-12-27; the reader of the cards for 105 confirms it. im J at an odd prime lies only in stems 4k-1, and 105 is not one. At 5 the range is stem 114 and the cokernel has stems 38, 45, 76, 83, 86, 93, 114; at 7 the first ones are 82 and 93, both ranges contain 105; at 11 and higher the first class is above 105.

In Lean (`Stem110.lean`, `OnlyTwoAndThree.no_order`, fingerprint `4d738faa40b9`):

```lean
  no_order : ∀ p, p.Prime → 5 ≤ p → ∀ x : G, addOrderOf x ≠ p
```

<details><summary>The comment in Lean</summary>

There is nothing at the primes from $`5` on.

</details>

## `orders-3`

The Adams–Novikov E_2 page at 3 has in the stems 107 to 111 these orders and nothing else.

- Kind: table
- Used in: `threePrimary_stableStem_109`, `threePrimary_stableStem_110`, `stableStem_110`, `stableStem_110_of_map`, `stableStem_109`, `threePrimary_stableStem_108`, `stableStem_108`
- Source: this atlas, data/ext/adams-novikov-3.json for s from 2 on; line 1 is the image of J (Ravenel, Theorem 1.1.13, p. 5, with Theorem 5.3.7(a), p. 167)
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **partly**. The Lean list agrees with the file, which says it is complete to stem 261 and starts at s = 2; line 1 is Z/81 in 107, Z/3 in 111 and zero between, from the orders of the image of J. The table is the atlas's own computation, and I found no printed table of E_2 in these stems to compare with. That s = 0 is zero here is used but not said. *Since then:* Open: no second source for these stems. Line 0 is zero by the vanishing in positive stems.

In Lean (`ThreePrimary.lean`, `PageInputs.order_E2`, fingerprint `7e3d0b2a56bb`):

```lean
  order_E2 : ∀ n s, 107 ≤ n → n ≤ 111 → Nat.card (E.group 2 (n, s)) = orderE2 (n, s)

def tableE2 : List ((ℤ × ℤ) × ℕ) :=
  [((107, 1), 81), ((107, 5), 3), ((107, 13), 3), ((107, 17), 3),
   ((108, 4), 3), ((108, 12), 9),
   ((109, 3), 9), ((109, 7), 9), ((109, 19), 3),
   ((110, 2), 3), ((110, 6), 3), ((110, 14), 3), ((110, 22), 3),
   ((111, 1), 3), ((111, 9), 9), ((111, 13), 3)]
```

<details><summary>The comment in Lean</summary>

(T) *Table.* The page $`2` in the stems 107 to 111 has the orders of `tableE2`.

</details>

## `d5-108`

d_5 from (108,12) to (107,17) is not zero.

- Kind: print, linearity, table
- Used in: `threePrimary_stableStem_109`, `stableStem_109`, `threePrimary_stableStem_108`, `stableStem_108`
- Source: Ravenel, Complex cobordism, 2nd ed., p. 280, d_5(beta_4)
- Source: Belmont, Shimomura, arXiv 2109.01059v2, Table 1 (p. 7)
- Source: this atlas, data/ext/adams-novikov-3.json, the products by alpha_1 and beta_1: alpha_1 beta_1^7 beta_{3/3} is not zero
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. Both sources give d_5(beta_4), in Belmont-Shimomura as alpha_1 beta_1^2 beta_{3/3}. The claim is beta_1^5 times this, in (108,12) and (107,17). That the product alpha_1 beta_1^7 beta_{3/3} is nonzero is in neither source at that place; it is in the products of the atlas's table, where it generates (107,17).

In Lean (`ThreePrimary.lean`, `PageInputs.d5_108_12`, fingerprint `5fd41df2f6c5`):

```lean
  d5_108_12 : E.diff 5 (108, 12) (107, 17) ≠ 0
```

<details><summary>The comment in Lean</summary>

(D1) *Print and table.* $`d_5(\beta_1^5\beta_4) = \alpha_1\beta_1^7\beta_{3/3} \neq 0`: print is $`d_5(\beta_4) = \alpha_1\beta_1^2\beta_{3/3}` (Ravenel, p. 280), the rest is linearity over the permanent cycle $`\beta_1` and a product of the table.

</details>

## `d5-109`

d_5 from (109,7) to (108,12) is not zero.

- Kind: print, linearity, table
- Used in: `threePrimary_stableStem_109`, `stableStem_109`, `threePrimary_stableStem_108`, `stableStem_108`
- Source: Belmont, Shimomura, arXiv 2109.01059v2, Lemma 3.4 (p. 8)
- Source: this atlas, data/ext/adams-novikov-3.json, the products by alpha_1 and beta_1: alpha_1 beta_1^3 x_75 is not zero
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The lemma gives d_5(x_96) = beta_1^2 x_75; the claim is alpha_1 beta_1 times this. The paper says only that alpha_1 beta_1^2 x_75 is nonzero; that alpha_1 beta_1^3 x_75 in (108,12) is nonzero comes from the products of the atlas's table.

In Lean (`ThreePrimary.lean`, `PageInputs.d5_109_7`, fingerprint `4b6a25475093`):

```lean
  d5_109_7 : E.diff 5 (109, 7) (108, 12) ≠ 0
```

<details><summary>The comment in Lean</summary>

(D2) *Print and table.* $`d_5(\alpha_1\beta_1x_{96}) = \alpha_1\beta_1^3x_{75} \neq 0`: print is $`d_5(x_{96}) = \beta_1^2x_{75}` (Belmont–Shimomura, Lemma 3.4).

</details>

## `d5-110`

d_5 from (110,14) to (109,19) is not zero.

- Kind: print, linearity, table
- Used in: `threePrimary_stableStem_109`, `threePrimary_stableStem_110`, `stableStem_110`, `stableStem_110_of_map`, `stableStem_109`
- Source: Ravenel, Complex cobordism, 2nd ed., p. 280, d_5(eta_1)
- Source: this atlas, data/ext/adams-novikov-3.json, the products by alpha_1 and beta_1: alpha_1 beta_1^8 beta_2 is not zero
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The source gives d_5(eta_1) = beta_1^3 beta_2 and that alpha_1 beta_1^3 beta_2 is nonzero. The claim is alpha_1 beta_1^5 times the differential; that alpha_1 beta_1^8 beta_2 is nonzero in (109,19) comes only from the atlas's table.

In Lean (`ThreePrimary.lean`, `PageInputs.d5_110_14`, fingerprint `07de6e020ea5`):

```lean
  d5_110_14 : E.diff 5 (110, 14) (109, 19) ≠ 0
```

<details><summary>The comment in Lean</summary>

(D3) *Print and table.* $`d_5(\alpha_1\beta_1^5x_{57}) = \pm\alpha_1\beta_1^8\beta_2 \neq 0`: print is $`d_5(x_{57}) = \beta_1^3\beta_2` (Ravenel, p. 280).

</details>

## `d9-111`

d_9 from (111,13) to (110,22) is not zero, so beta_1^11 is still there on page 9.

- Kind: print, linearity
- Used in: `threePrimary_stableStem_110`, `stableStem_110`, `stableStem_110_of_map`
- Source: Ravenel, Complex cobordism, 2nd ed., p. 280, d_9(alpha_1 beta_4)
- Source: Belmont, Shimomura, arXiv 2109.01059v2, proof of Lemma 2.5 (p. 5)
- Source: this atlas, data/ext/adams-novikov-3.json, the products by alpha_1 and beta_1: beta_1^11 is not zero, and (111,17) is zero, so nothing hits it before
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. Both give d_9(alpha_1 beta_4) = beta_1^6; the claim is beta_1^5 times this. That beta_1^11 is nonzero on page 9, which neither source says, follows from the table: it generates (110,22), the only possible earlier source (111,17) is zero, and so is its own target (109,27). Table 1 prints filtration 6 for alpha_1 beta_4; it must be 3.

In Lean (`ThreePrimary.lean`, `PageInputs.d9_111_13`, fingerprint `42b0561d72d9`):

```lean
  d9_111_13 : E.diff 9 (111, 13) (110, 22) ≠ 0
```

<details><summary>The comment in Lean</summary>

(D4) *Print and table.* $`d_9(\alpha_1\beta_1^5\beta_4) = \beta_1^{11} \neq 0` on the page $`9`: print is $`d_9(\alpha_1\beta_4) = \beta_1^6` (Ravenel, p. 280).

</details>

## `beta-9-8`

beta_{9/8} in (110,2) is a permanent cycle, so d_5 is zero on it.

- Kind: print
- Used in: `threePrimary_stableStem_109`, `threePrimary_stableStem_110`, `stableStem_110`, `stableStem_110_of_map`, `stableStem_109`, `threePrimary_stableStem_108`, `stableStem_108`
- Source: Belmont, Shimomura, arXiv 2109.01059v2, Theorem 5.1 (pp. 2 and 15) and its proof (p. 17), Lemma 4.3 (p. 13)
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The theorem with t = 0 and j = 8 says it, and the degree 16*9 - 4*8 - 2 = 110 is right. Lean says it for the whole group (110,2), which is right because the table gives this group order 3, generated by beta_{9/8}.

In Lean (`ThreePrimary.lean`, `PageInputs.d5_110_2`, fingerprint `e90de91e4af0`):

```lean
  d5_110_2 : E.diff 5 (110, 2) (109, 7) = 0
```

<details><summary>The comment in Lean</summary>

(P1) *Print.* $`\beta_{9/8}` is a permanent cycle (Belmont–Shimomura, Theorem 5.1 with Lemma 4.3), so $`d_5` is zero on it.

</details>

## `image-j-111`

The class in (111,1) is in the image of J and a permanent cycle.

- Kind: print
- Used in: `threePrimary_stableStem_110`, `stableStem_110`, `stableStem_110_of_map`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 5.3.7(a) (p. 167)
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. For odd p every element of Ext^1 is a permanent cycle represented in the image of J. This covers the whole group (111,1).

In Lean (`ThreePrimary.lean`, `PageInputs.d5_111_1`, fingerprint `16bef7e41d23`):

```lean
  d5_111_1 : E.diff 5 (111, 1) (110, 6) = 0
```

<details><summary>The comment in Lean</summary>

(P2) *Print.* The class in $`(111, 1)` is in the image of $`J` and a permanent cycle (Ravenel, Theorem 5.3.7), so $`d_5` is zero on it.

</details>

## `lift-110`

Some element killed by 3 in the 3-primary stem 110 has Adams–Novikov filtration exactly 2.

- Kind: ours, from print
- Used in: `threePrimary_stableStem_110`, `stableStem_110`, `stableStem_110_of_map`
- Source: Belmont, Shimomura, arXiv 2109.01059v2, Lemma 4.3 (a permanent cycle of S/3 over beta_{9/8})
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 2.3.4(a) and (c) (p. 54), the geometric boundary theorem
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The class of Lemma 4.3 in (111,1) of S/3 converges to an element whose image under S/3 -> S^1 is killed by 3 by exactness and is detected by beta_{9/8} by Theorem 2.3.4(c). Two things are not said in the card: beta_{9/8} is nonzero in E_2 (the 2-line and the table), and it cannot be hit, because it is in filtration 2. With these the step is complete.

In Lean (`ThreePrimary.lean`, `Lift110`, fingerprint `786d909f1532`):

```lean
def Lift110 (C : ConvergesTo E 110 G) : Prop :=
  ∃ x : G, 3 • x = 0 ∧ x ∈ C.stage 2 ∧ x ∉ C.stage 3
```

<details><summary>The comment in Lean</summary>

*What is assumed about extensions in the stem 110* (ours, from print): some element killed by $`3` has filtration exactly $`2`. Source: $`\beta_{9/8}` is the image of a permanent cycle in the $`E_2` page of $`S/3` (Belmont–Shimomura, Lemma 4.3), so by the geometric boundary theorem (Ravenel, Theorem 2.3.4) it detects the image $`j(\xi)` of some $`\xi \in \pi_{111}(S/3)`; and $`3j(\xi) = 0`, because $`\pi_{111}(S/3) \to \pi_{110} \xrightarrow{3} \pi_{110}` is exact.

</details>

## `lifts-109`

Two elements killed by 3 in the 3-primary stem 109 have filtration 3, with independent classes there.

- Kind: ours, from print
- Used in: `threePrimary_stableStem_109`, `stableStem_109`
- Source: Belmont, Shimomura, arXiv 2109.01059v2, Lemma 5.6 and the proof of Theorem 5.1; Lemma 4.3
- Source: Ravenel, Complex cobordism, 2nd ed., Table A3.4 (p. 369, x_106); Theorems 2.3.3 and 2.3.4 (p. 54)
- Source: this atlas, data/ext/adams-novikov-3.json, the products by alpha_1 and beta_1: alpha_1 is injective on (106,2), so the two classes are independent
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **partly**. The sources give two elements killed by 3: alpha_1 x_106, because x_106 has order 3, and the element of alpha_1 beta_7, which factors through S/(3,v_1^2) and S/3. That their classes in (109,3) are independent is in none of the cited places; it needs that alpha_1 is injective on the group (106,2) of order 9, which I found only in the atlas's table (rank 2). Nothing can hit filtration 3 here, so independence in E_2 is enough. *Since then:* The table is added to the sources; the independence rests on it alone.

In Lean (`ThreePrimary.lean`, `Lifts109`, fingerprint `1b3514dd4549`):

```lean
def Lifts109 (C : ConvergesTo E 109 G) : Prop :=
  ∃ x y : G, 3 • x = 0 ∧ 3 • y = 0 ∧ x ∈ C.stage 3 ∧ y ∈ C.stage 3 ∧
    x ∉ C.stage 4 ∧ y ∉ C.stage 4 ⊔ AddSubgroup.zmultiples x
```

<details><summary>The comment in Lean</summary>

*What is assumed about extensions in the stem 109* (ours, from print): two elements killed by $`3` have filtration $`3`, and their classes in $`F^3/F^4` are independent. Source: $`x = \alpha_1\{x_{106}\}` with $`3\alpha_1 = 0`, where $`x_{106} = \beta_{9/9} + c\beta_7` is a permanent cycle (Ravenel, Table A3.4, as used in Belmont–Shimomura, Lemma 4.3); and $`y = j(j_2(u))`, detected by $`\alpha_1\beta_7`, where $`u \in \pi_{119}(S/(3, v_1^2))` is detected by $`\alpha_1v_1v_2^7` (Belmont–Shimomura, Lemma 5.6), and $`3j = 0`. They are independent because $`\alpha_1` is injective on $`E_2^{106,2}` (table) and nothing hits filtration $`3`.

</details>

## `rows-109`

The Adams spectral sequence of the sphere at 2 has in stem 109 these 67 classes on its page 2, with these fates. Six are permanent cycles that are not hit. The line of filtration 5 is open in the table: it says that d_2, d_3 and d_4 are zero, and the list writes a d_5 there, which the next card leaves out.

- Kind: table
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 109
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. All 67 lines agree, six of them permanent; their number in each filtration is that of the basis; the hits match the differentials out of stem 110 and into stem 108, but for the open one.

In Lean (`TwoPrimary109.lean`, `rows109`, fingerprint `67b72d804f6d`):

```lean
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
```

<details><summary>The comment in Lean</summary>

The lines of the stem $`109`. The line of filtration $`5` is open in the table: there it says that $`d_2`, $`d_3` and $`d_4` are zero.

</details>

## `rows-form-open`

What a list of lines says if one differential is open: as for a complete list, but nothing about the d_r out of one filtration from one page on. For the stem 109 it is filtration 5 from page 5 on. No other differential out of or into the stem is open.

- Kind: table
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 109 and 110: the only undetermined line is (109,5), level 9995
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. The line at (109,5) is the only undetermined one in the stems 109 and 110. The one at (108,7) goes to the stem 107 and is not used.

In Lean (`Transfer.lean`, `HasRowsExcept`, fingerprint `99760bf7b052`):

```lean
structure HasRowsExcept (E : StemSpectralSequence) (n : ℤ) (L : List Row) (s₀ r₀ : ℤ) :
    Prop where
  /-- The basis of the page $`2`. -/
  card_two : ∀ s, Nat.card (E.group 2 (n, s)) = 2 ^ L.countP (·.1 = s)
  /-- The differentials out of the stem that are known. -/
  card_out : ∀ r (hr : 2 ≤ r) s, (s = s₀ → r < r₀) →
    Nat.card (E.diff r (n, s) (n - 1, s + r)).range = 2 ^ L.count (s, .supports r)
  /-- The differentials into the stem. -/
  card_in : ∀ r (hr : 2 ≤ r) s,
    Nat.card (E.diff r (n + 1, s - r) (n, s)).range = 2 ^ L.count (s, .hit r)
```

<details><summary>The comment in Lean</summary>

*A table with one open differential.* As `HasRows`, but nothing is said about the $`d_r` out of the filtration $`s_0` for $`r \geq r_0`.

</details>

## `d2-108`

The group in stem 108 and filtration 9 has order 2 on page 2, and its class has a d_2 that is not zero.

- Kind: table
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 108, filtration 9: one line, level 9998
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. One class, level 9998. Isaksen-Wang-Xu have the same d_2.

In Lean (`TwoPrimary109.lean`, `Stem109Two.diff_108`, fingerprint `6ef3eea56db3`):

```lean
  diff_108 : Function.Injective (StemSpectralSequence.diff map.Y.E 2 (108, 9) (107, 11))
```

<details><summary>The comment in Lean</summary>

The class in $`(108, 9)` has a $`d_2` that is not zero (table of the stem $`108`).

</details>

## `tower-109`

Some element of filtration 13 in stem 109 has a double of filtration exactly 15. This is a statement about homotopy.

- Kind: table
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 109, iC = 2: from 13 to 15, level 9998
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.6 on p. 15
- Source: Lin, Wang, Xu, arXiv 2412.10879v2, Proposition 2.5(1), p. 8: what an extension says about elements
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. The table gives it: the target is permanent and not hit. It has only this one source, and the proof could not be checked: the list of machine proofs names a rule for it and no details. *Since then:* The proposition on elements is added to the sources.

In Lean (`TwoPrimary109.lean`, `Stem109Two.tower`, fingerprint `4059ed294251`):

```lean
  tower : (filtration map.finite_Y).Tower [(13, 2)]

structure Tower (F : FiniteFiltration G) (L : List (ℤ × ℤ)) where
  /-- The element of each row. -/
  z : ℕ → G
  /-- *The rows*: the source. -/
  mem : ∀ k (hk : k < L.length), z k ∈ F.stage L[k].1
  /-- *The rows*: the target is reached. -/
  double_mem : ∀ k (hk : k < L.length), 2 • z k ∈ F.stage (L[k].1 + L[k].2)
  /-- *The rows*: the target is not hit. -/
  double_not_mem : ∀ k (hk : k < L.length), 2 • z k ∉ F.stage (L[k].1 + L[k].2 + 1)
  /-- *The rows*: if the next row begins where a row ends, then the target of the one and the source
  of the other are the same class. -/
  next : ∀ k (hk : k + 1 < L.length), L[k + 1].1 = L[k].1 + L[k].2 →
    2 • z k - z (k + 1) ∈ F.stage (L[k + 1].1 + 1)
```

<details><summary>The comment in Lean</summary>

The multiplication by $`2` from filtration $`13` to $`15` (table).

</details>

## `lift-map`

The map from S/2 to the sphere S^1 (the top cell) gives a map of the Adams spectral sequences that converges to the map of homotopy groups; written with the stem of S/2 lowered by 1. The filtration for the sphere is finite, its limit is the 2-primary stem, and an element is killed by 2 if and only if it comes from S/2. The last field, the rows, has a card of its own.

- Kind: standard
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 2.1.1 (pp. 41-42), Lemma 2.1.12 (p. 46), Theorem 3.4.5 (p. 87): convergence and finiteness. That a map of spectra gives a map of the sequences is standard; no page found
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. The map onto the top cell keeps the filtration and lowers the stem by 1, as in Lean. Its image in the homotopy of S is what 2 kills. *Since then:* The places in Ravenel are added.

In Lean (`TwoPrimary109.lean`, `LiftMap`, fingerprint `b4d705e6b5d0`):

```lean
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
```

<details><summary>The comment in Lean</summary>

*The map $`S/2 \to S^1` in the stem $`n + 1`*, written as a map to the sphere in the stem $`n`. The group $`G` is the limit for the sphere; the fields are the hypotheses.

</details>

## `lifts-109-two`

In filtration 8, 9 and 10 of stem 109 there are one, one and two independent classes that are images, on page 2, of permanent cycles of S/2 in stem 110 and the same filtration. No combination of them but zero is hit in the sphere.

- Kind: table
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 110, iC = 1, the lines of level 10000 in filtrations 8, 9 and 10; S0_AdamsE2_ss.csv, stem 109; C2_AdamsE2_ss.csv, stem 110
- Source: this atlas, scripts/conditional_map.py computes the four images on page 2 from the relations of the data set and the names of its generators
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. The four classes of S/2 are permanent cycles in the table, as Lean needs. The reader computed the four images again and found the same; nothing is hit in these filtrations.

In Lean (`TwoPrimary109.lean`, `lifts109`, fingerprint `762859d3f736`):

```lean
def lifts109 : List (ℤ × ℤ) := [(8, 0), (9, 0), (10, 0), (10, 0)]
```

<details><summary>The comment in Lean</summary>

The four rows of jump $`0`. A fifth, with a jump from filtration $`14` to $`15`, is not needed.

</details>

## `c-sequence`

The motivic Adams spectral sequence over C of the sphere, in weight 57. Lean asks only for some spectral sequence M, and some T for the cofibre of tau, with the properties of the next cards.

- Kind: standard
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Section 1.1.2 (p. 3)
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. The differentials keep the weight, so one weight alone is a spectral sequence.

In Lean (`TwoPrimary109.lean`, `OverC.M`, fingerprint `e51906a7b684`):

```lean
  M : StemSpectralSequence
```

<details><summary>The comment in Lean</summary>

The Adams spectral sequence over $`\mathbb{C}`, in weight $`57`.

</details>

## `c-realization`

Realization gives a map from the motivic sequence over C, in one weight, to the classical one, which commutes with all differentials. On page 2 it sets tau to 1.

- Kind: standard
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Section 1.1.2 (p. 3): realization gives differentials in the classical sequence; step (7) of the summary (p. 2)
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. Realization from one weight commutes with all differentials. That it is injective where it is used is the card c-tau-free.

In Lean (`TwoPrimary109.lean`, `OverC.ρ`, fingerprint `9e82ab24472b`):

```lean
  ρ : M ⟶ E
```

<details><summary>The comment in Lean</summary>

Realization (standard): $`\tau` goes to $`1`.

</details>

## `c-cofibre`

The motivic Adams spectral sequence over C of the cofibre of tau, in weight 57.

- Kind: standard
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Section 1.1.2 (p. 3): the maps of spectral sequences for the cofibre sequence of tau
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. The map to the cofibre keeps the weight, so both sequences are in weight 57.

In Lean (`TwoPrimary109.lean`, `OverC.T`, fingerprint `d597a9fe0c2c`):

```lean
  T : StemSpectralSequence
```

<details><summary>The comment in Lean</summary>

The one of the cofibre of $`\tau`, in weight $`57`.

</details>

## `c-cofibre-map`

The map from the sphere to the cofibre of tau gives a map of the motivic Adams spectral sequences.

- Kind: standard
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Section 1.1.2 (p. 3): the maps of spectral sequences for the cofibre sequence of tau
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. The page has the diagram of the three spectral sequences.

In Lean (`TwoPrimary109.lean`, `OverC.q`, fingerprint `e4cb0cdb987f`):

```lean
  q : M ⟶ T
```

<details><summary>The comment in Lean</summary>

The map $`S \to C\tau` (standard).

</details>

## `c-orders`

Over C and in weight 57, page 2 has order 2 at (109,5).

- Kind: table
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: this atlas, data/ext/motivic-c-large.csv.gz, (109,5): one class, of weight 57, not killed by a power of tau
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. Both tables have one class, of weight 57, not killed by a power of tau.

In Lean (`TwoPrimary109.lean`, `OverC.card_M`, fingerprint `04175d0921a6`):

```lean
  card_M : Nat.card (M.group 2 (109, 5)) = 2
```

<details><summary>The comment in Lean</summary>

The class $`D_{11}` alone (table over $`\mathbb{C}`).

</details>

## `c-orders-zero`

Over C and in weight 57, page 2 is zero at (108,8).

- Kind: table
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: this atlas, data/ext/motivic-c-large.csv.gz: no class at (108,8)
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. No class at (108,8) in any weight, so also no multiple of tau.

In Lean (`TwoPrimary109.lean`, `OverC.card_M_108_8`, fingerprint `665a6ee2df21`):

```lean
  card_M_108_8 : Nat.card (M.group 2 (108, 8)) = 1
```

<details><summary>The comment in Lean</summary>

Nothing in $`(108, 8)` in this weight (table over $`\mathbb{C}`).

</details>

## `c-tau-free`

Over C and in weight 57 no class of page 2 at (109,5), (108,7), (108,9) or (108,10) is killed by a power of tau. So setting tau to 1 is injective there.

- Kind: table
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: this atlas, data/ext/motivic-c-large.csv.gz, these four positions, column tau_torsion
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. No torsion at the four positions in either table, and as many classes as in the classical sequence.

In Lean (`TwoPrimary109.lean`, `OverC.ρ_injective`, fingerprint `cfcfb380a800`):

```lean
  ρ_injective : ∀ x ∈ [((109, 5) : ℤ × ℤ), (108, 7), (108, 9), (108, 10)],
    Function.Injective (mapAt ρ 2 x)
```

<details><summary>The comment in Lean</summary>

No class at these positions is killed by a power of $`\tau` (table over $`\mathbb{C}`).

</details>

## `c-not-divisible`

No class of page 2 over C at (109,5) in weight 57 but zero is tau times another, because weight 58 is zero there. So the map to the cofibre of tau is injective.

- Kind: table
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`, `twoPrimary_stableStem_108`, `stableStem_108`
- Source: this atlas, data/ext/motivic-c-large.csv.gz, (109,5): one class, of weight 57
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. No class of weight 58 at (109,5); the kernel of the map to the cofibre is the image of tau.

In Lean (`TwoPrimary109.lean`, `OverC.q_injective`, fingerprint `d9c95bd3efd8`):

```lean
  q_injective : Function.Injective (mapAt q 2 (109, 5))
```

<details><summary>The comment in Lean</summary>

No class at $`(109, 5)` is $`\tau` times another: weight $`58` is zero there (table over $`\mathbb{C}`).

</details>

## `ctau-order`

Page 2 for the cofibre of tau has order 2 at (109,5) in weight 57.

- Kind: table
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
- Source: Isaksen, Wang, Xu, Zenodo 6987227, algNovikov-E2.csv: line 4748 is the only one at (109,5)
- Source: this atlas, data/ext/motivic-c-large.csv.gz: the same by the exact sequence of tau, from (109,5) and (108,6)
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. Line 4748 is the only one at (109,5); the exact sequence of tau gives the same.

In Lean (`TwoPrimary109.lean`, `OverC.card_T`, fingerprint `ca6f34c710ef`):

```lean
  card_T : Nat.card (T.group 2 (109, 5)) = 2
```

<details><summary>The comment in Lean</summary>

One class in the cofibre of $`\tau` (table of the algebraic Novikov spectral sequence).

</details>

## `ctau-d5`

In the Adams spectral sequence of the cofibre of tau the class at (109,5) in weight 57 has a d_5 that is not zero, in (108,10). The table gives it for the algebraic Novikov spectral sequence; that the two are the same is a theorem of Gheorghe, Wang and Xu.

- Kind: table, and print for its meaning
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
- Source: Isaksen, Wang, Xu, Zenodo 6987227, algNovikov-E2.csv, line 4748: DD11, d_5 = D h1 h6 g
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Section 1.1.2 (p. 3) and the beginning of Chapter 3 (p. 25), where the theorem is quoted, and Section 3.1 for the names
- Source: Gheorghe, Wang, Xu, arXiv 1809.09290v3, Definition 8.2 and Theorem 8.3 (p. 63): an isomorphism of tri-graded spectral sequences
- Read again on 2026-12-26 by a second fresh agent (claude-opus-5-6): **confirmed**. The theorem covers all differentials, at each prime, for the completed sphere mod tau over C. The file is already graded as the Adams sequence, so d_5 means d_5. Two limits: the line is machine data, beyond the stem 90 to which Isaksen, Wang and Xu worked by hand; and Theorem 4.13, on which the proof rests, was read without its proof. *Since then:* Gheorghe, Wang and Xu are added to the sources.

In Lean (`TwoPrimary109.lean`, `OverC.diff_T`, fingerprint `8fb6062f73ce`):

```lean
  diff_T : T.diff 5 (109, 5) (108, 10) ≠ 0
```

<details><summary>The comment in Lean</summary>

*It has a $`d_5` that is not zero* (the same table).

</details>

## `range-orders`

The Adams–Novikov E_2 page at 3 has in the stems 108 to 159 these orders (the exponent of 3 is listed) and nothing else.

- Kind: table
- Used in: `threePrimary_stem`, `threePrimary_stableStem_141`, `threePrimary_stableStem_129`
- Source: this atlas, data/ext/adams-novikov-3.json for s from 2 on (a test compares)
- Source: Ravenel, Complex cobordism, 2nd ed., line 1 is the image of J: Theorem 5.2.6(b) (p. 160) with (a), and Theorem 1.1.13 (p. 5)
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. All 214 entries agree with the file and, on line 1, with the orders of the image of J. The longer run of the same program has the same dimensions; independent are only Figure 4 (stems 140 to 144) and Lemma 3.1 (two zeros).

In Lean (`RankTable.lean`, `Holds.order`, fingerprint `20d93d927943`):

```lean
  order : ∀ n s, T.first - 1 ≤ n → n ≤ T.last + 1 →
    Nat.card (E.group 2 (n, s)) = p ^ T.length (n, s)

def lengths3 : List ((ℤ × ℤ) × ℕ) :=
  [((108, 4), 1), ((108, 12), 2), ((109, 3), 2), ((109, 7), 2), ((109, 19), 1), ((110, 2), 1),
   ((110, 6), 1), ((110, 14), 1), ((110, 22), 1), ((111, 1), 1), ((111, 9), 2), ((111, 13), 1),
   ((112, 4), 1), ((112, 8), 2), ((112, 16), 1), ((113, 3), 1), ((113, 11), 1), ((113, 23), 1),
   ((114, 2), 1), ((114, 10), 2), ((114, 18), 1), ((115, 1), 1), ((115, 5), 3), ((115, 9), 1),
   ((115, 13), 1), ((115, 17), 1), ((116, 4), 3), ((116, 8), 1), ((116, 12), 1), ((116, 20), 1),
   ((117, 3), 2), ((117, 7), 1), ((117, 15), 1), ((117, 19), 1), ((118, 2), 1), ((118, 6), 1),
   ((118, 14), 2), ((119, 1), 2), ((119, 5), 2), ((119, 9), 2), ((119, 21), 1), ((120, 4), 1),
   ((120, 8), 1), ((120, 16), 1), ((120, 24), 1), ((121, 3), 1), ((121, 11), 2), ((121, 15), 1),
   ((122, 2), 2), ((122, 6), 1), ((122, 10), 2), ((122, 18), 1), ((123, 1), 1), ((123, 5), 1),
   ((123, 13), 1), ((123, 25), 1), ((124, 12), 2), ((124, 20), 1), ((125, 3), 1), ((125, 7), 2),
   ((125, 11), 1), ((125, 15), 1), ((125, 19), 1), ((126, 2), 1), ((126, 6), 2), ((126, 10), 1),
   ((126, 14), 1), ((126, 22), 1), ((127, 1), 1), ((127, 5), 1), ((127, 9), 1), ((127, 17), 1),
   ((127, 21), 1), ((128, 8), 1), ((128, 16), 2), ((129, 3), 2), ((129, 7), 1), ((129, 11), 2),
   ((129, 23), 1), ((130, 2), 2), ((130, 6), 2), ((130, 10), 1), ((130, 18), 1), ((130, 26), 1),
   ((131, 1), 2), ((131, 5), 1), ((131, 13), 2), ((131, 17), 1), ((132, 4), 1), ((132, 8), 1),
   ((132, 12), 2), ((132, 20), 1), ((133, 3), 2), ((133, 7), 1), ((133, 15), 1), ((133, 27), 1),
   ((134, 2), 1), ((134, 14), 2), ((134, 22), 1), ((135, 1), 1), ((135, 9), 2), ((135, 13), 1),
   ((135, 17), 1), ((135, 21), 1), ((136, 4), 1), ((136, 8), 1), ((136, 12), 1), ((136, 16), 1),
   ((136, 24), 1), ((137, 3), 1), ((137, 11), 1), ((137, 19), 1), ((137, 23), 1), ((138, 2), 1),
   ((138, 6), 2), ((138, 10), 1), ((138, 18), 2), ((139, 1), 1), ((139, 5), 1), ((139, 9), 1),
   ((139, 13), 2), ((139, 25), 1), ((140, 4), 2), ((140, 8), 1), ((140, 12), 1), ((140, 20), 1),
   ((140, 28), 1), ((141, 3), 3), ((141, 7), 1), ((141, 15), 2), ((141, 19), 1), ((142, 6), 1),
   ((142, 10), 1), ((142, 14), 2), ((142, 22), 1), ((143, 1), 3), ((143, 5), 2), ((143, 9), 1),
   ((143, 17), 1), ((143, 29), 1), ((144, 4), 2), ((144, 16), 2), ((144, 24), 1), ((145, 7), 1),
   ((145, 11), 2), ((145, 15), 1), ((145, 19), 1), ((145, 23), 1), ((146, 6), 2), ((146, 10), 1),
   ((146, 14), 1), ((146, 18), 1), ((146, 26), 1), ((147, 1), 1), ((147, 5), 1), ((147, 13), 1),
   ((147, 21), 1), ((147, 25), 1), ((148, 4), 1), ((148, 8), 1), ((148, 12), 1), ((148, 20), 2),
   ((149, 7), 2), ((149, 11), 1), ((149, 15), 2), ((149, 27), 1), ((150, 6), 1), ((150, 10), 1),
   ((150, 14), 1), ((150, 22), 1), ((150, 30), 1), ((151, 1), 1), ((151, 5), 1), ((151, 9), 1),
   ((151, 17), 2), ((151, 21), 1), ((152, 8), 1), ((152, 12), 1), ((152, 16), 2), ((152, 24), 1),
   ((153, 3), 1), ((153, 7), 3), ((153, 11), 1), ((153, 19), 1), ((153, 31), 1), ((154, 2), 1),
   ((154, 6), 1), ((154, 18), 2), ((154, 26), 1), ((155, 1), 2), ((155, 13), 2), ((155, 17), 1),
   ((155, 21), 1), ((155, 25), 1), ((156, 4), 1), ((156, 8), 2), ((156, 12), 1), ((156, 16), 1),
   ((156, 20), 1), ((156, 28), 1), ((157, 3), 1), ((157, 7), 1), ((157, 15), 1), ((157, 23), 1),
   ((157, 27), 1), ((158, 10), 1), ((158, 14), 1), ((158, 22), 2), ((159, 1), 1), ((159, 5), 1),
   ((159, 9), 1), ((159, 13), 1), ((159, 17), 2), ((159, 29), 1)]
```

<details><summary>The comment in Lean</summary>

The orders on the page $`2`.

</details>

## `range-ranks`

These 89 differentials have an image of order 3 to the listed rank. 77 are products of six printed differentials with permanent cycles, or sums of such; six follow by division, three by the product rule with beta_{3/3}, three by a count of ranks.

- Kind: print, linearity, table; twelve lines ours
- Used in: `threePrimary_stem`, `threePrimary_stableStem_141`, `threePrimary_stableStem_129`
- Source: this atlas, research/conditional-three-primary.csv, a reason and a source for each line; the ledger of proofs/stems-push.md §7
- Source: Ravenel, Complex cobordism, 2nd ed., 4.4.22; p. 280; Theorem 7.5.3, for eta_3
- Source: Belmont, Shimomura, arXiv 2109.01059v2, Table 1 (p. 7), Lemma 3.4 (p. 8)
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. All 89 lines hold, given the products in E_2: each target product is nonzero at its place, and the reader solved for all d_5 at once by linearity and the product rule and found exactly these ranks. The products themselves are not checked. The claim said eight printed differentials; six are used. The list did not say why the rank is not larger in six lines, nor why the two terms of the product rule do not cancel. *Since then:* The number and the reasons in the list are corrected.

In Lean (`RankTable.lean`, `Holds.rank`, fingerprint `1a6f3dbc5958`):

```lean
  rank : ∀ e ∈ T.ranks, ∀ hr : 2 ≤ e.1.1,
    Nat.card (E.diff e.1.1 e.1.2 (e.1.2 + (-1, e.1.1))).range = p ^ T.rank e.1.1 e.1.2

def ranks3 : List ((ℤ × ℤ × ℤ) × ℕ) :=
  [((5, 108, 12), 1), ((5, 109, 7), 1), ((5, 110, 14), 1), ((9, 111, 13), 1), ((5, 112, 4), 1),
   ((5, 113, 11), 1), ((5, 114, 18), 1), ((5, 115, 5), 2), ((5, 116, 4), 1), ((5, 116, 8), 1),
   ((5, 116, 12), 1), ((5, 117, 15), 1), ((5, 118, 14), 1), ((5, 119, 9), 1), ((5, 120, 16), 1),
   ((9, 121, 15), 1), ((9, 122, 2), 1), ((5, 122, 6), 1), ((5, 123, 5), 1), ((5, 123, 13), 1),
   ((5, 124, 20), 1), ((5, 125, 7), 2), ((5, 126, 6), 1), ((5, 126, 10), 1), ((5, 126, 14), 1),
   ((5, 127, 17), 1), ((5, 128, 16), 1), ((5, 129, 3), 1), ((5, 129, 11), 1), ((5, 130, 2), 1),
   ((5, 130, 6), 1), ((5, 130, 18), 1), ((5, 131, 5), 1), ((9, 131, 17), 1), ((9, 132, 4), 1),
   ((5, 132, 8), 1), ((9, 133, 3), 1), ((5, 133, 7), 1), ((5, 133, 15), 1), ((5, 134, 22), 1),
   ((5, 135, 9), 2), ((5, 136, 8), 1), ((5, 136, 12), 1), ((5, 136, 16), 1), ((5, 137, 19), 1),
   ((5, 138, 6), 1), ((5, 138, 18), 1), ((5, 139, 5), 1), ((5, 139, 13), 1), ((5, 140, 4), 1),
   ((5, 140, 8), 1), ((5, 140, 20), 1), ((5, 141, 7), 1), ((9, 141, 19), 1), ((9, 142, 6), 1),
   ((5, 142, 10), 1), ((9, 143, 5), 1), ((5, 143, 9), 1), ((5, 143, 17), 1), ((5, 144, 24), 1),
   ((5, 145, 11), 2), ((5, 146, 10), 1), ((5, 146, 14), 1), ((5, 146, 18), 1), ((5, 147, 21), 1),
   ((5, 148, 8), 1), ((5, 148, 20), 1), ((5, 149, 7), 1), ((5, 149, 15), 1), ((5, 150, 6), 1),
   ((5, 150, 10), 1), ((5, 150, 22), 1), ((5, 151, 9), 1), ((9, 151, 21), 1), ((9, 152, 8), 1),
   ((5, 152, 12), 1), ((9, 153, 7), 1), ((5, 153, 11), 1), ((5, 153, 19), 1), ((5, 154, 26), 1),
   ((5, 155, 13), 2), ((5, 156, 12), 1), ((5, 156, 16), 1), ((5, 156, 20), 1), ((5, 157, 23), 1),
   ((5, 158, 10), 1), ((5, 158, 22), 1), ((5, 159, 9), 1), ((5, 159, 17), 1)]
```

<details><summary>The comment in Lean</summary>

The differentials that are not zero.

</details>

## `range-zeros`

These 22 differentials are zero, because the whole group at the source consists of permanent cycles: image of J (9), beta_{9/8}, beta_{9/6}, x_153, beta_10 and products (9).

- Kind: print, table
- Used in: `threePrimary_stem`, `threePrimary_stableStem_141`, `threePrimary_stableStem_129`
- Source: this atlas, research/conditional-three-primary.csv, a reason and a source for each line; the ledger of proofs/stems-push.md §7
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 5.3.7(a) (p. 167); Table A3.4
- Source: Belmont, Shimomura, arXiv 2109.01059v2, Theorem 5.1 (pp. 2 and 15), Lemma 4.3 (p. 13), Lemmas 3.3 and 3.4 (p. 8)
- Source: Wan, arXiv 2611.26621, Theorem 1.1, for x_153; as the ledger cites it, no copy at hand
- Source: Behrens, Pemmaraju 2004, Corollary 1.2, for beta_10; as Belmont and Shimomura cite it (p. 15), no copy at hand
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. At each place the named classes span the whole group. The places (153,3), (154,2) and (157,3) rest on Wan (a preprint of 2026, proof not checked) and on Behrens-Pemmaraju alone. The list cited a Corollary 1.2 of Belmont and Shimomura that does not exist; it is that of Behrens and Pemmaraju. *Since then:* The citation is corrected.

In Lean (`RankTable.lean`, `Holds.zero`, fingerprint `5177fdbfa61f`):

```lean
  zero : ∀ z ∈ T.zeros, ∀ hr : 2 ≤ z.1, E.diff z.1 z.2 (z.2 + (-1, z.1)) = 0

def zeros3 : List (ℤ × ℤ × ℤ) :=
  [(5, 110, 2), (5, 111, 1), (5, 112, 8), (5, 113, 3), (5, 118, 2), (5, 119, 1), (5, 120, 4),
   (5, 121, 3), (5, 122, 10), (9, 123, 1), (5, 127, 1), (5, 131, 1), (5, 132, 12), (5, 139, 1),
   (5, 142, 14), (5, 143, 1), (5, 147, 1), (5, 152, 16), (5, 153, 3), (5, 154, 2), (5, 155, 1),
   (5, 157, 3)]
```

<details><summary>The comment in Lean</summary>

The differentials that are assumed to be zero.

</details>

## `range-killed`

From filtration 2 on, 3 kills the E_2 page in the stems 109 to 158 except at (129,3), (130,2) and (141,3).

- Kind: table
- Used in: `threePrimary_stem`, `threePrimary_stableStem_141`, `threePrimary_stableStem_129`
- Source: this atlas, data/ext/adams-novikov-3.json, the exponents of the groups (a test compares)
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The exponents above 1 are at these three places only.

In Lean (`ThreePrimaryRange.lean`, `RangeInputs.killed`, fingerprint `ab3766c60484`):

```lean
  killed : ∀ n s, 109 ≤ n → n ≤ 158 → 2 ≤ s → (n, s) ∉ notKilled3 →
    ∀ g : E.group 2 (n, s), 3 • g = 0

def notKilled3 : List (ℤ × ℤ) :=
  [(129, 3), (130, 2), (141, 3)]
```

<details><summary>The comment in Lean</summary>

From filtration 2 on, $`3` kills the page $`2` except at three places.

</details>

## `range-cyclic`

Filtration 1 of the E_2 page is cyclic in each stem.

- Kind: print
- Used in: `threePrimary_stem`, `threePrimary_stableStem_141`, `threePrimary_stableStem_129`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 5.2.6(a) and (b) (p. 160)
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The formula in the book prints t = sp^i for a multiple of q; the orders used agree with 1.1.13. Where the group is zero the statement is trivial.

In Lean (`ThreePrimaryRange.lean`, `RangeInputs.cyclic`, fingerprint `d22aa8e64236`):

```lean
  cyclic : ∀ n, 109 ≤ n → n ≤ 158 → IsAddCyclic (E.group 2 (n, 1))
```

<details><summary>The comment in Lean</summary>

Filtration 1 is cyclic: it is the image of $`J`.

</details>

## `range-cyclic-141`

The group at (141,3) of the E_2 page is cyclic, of order 27.

- Kind: table
- Used in: `threePrimary_stem`, `threePrimary_stableStem_141`
- Source: this atlas, data/ext/adams-novikov-3.json, s = 3, t = 36
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. Figure 4 shows the group of order 27 independently.

In Lean (`ThreePrimaryRange.lean`, `RangeInputs.cyclic_141`, fingerprint `9785e451b447`):

```lean
  cyclic_141 : IsAddCyclic (E.group 2 (141, 3))
```

<details><summary>The comment in Lean</summary>

The group of order 27 at $`(141, 3)` is cyclic.

</details>

## `range-lifts`

In 15 stems every surviving class in the lower listed filtration is detected by an element killed by 3.

- Kind: ours, from print
- Used in: `threePrimary_stem`
- Source: this atlas, research/conditional-three-primary.csv, a reason and a source for each line; the ledger of proofs/stems-push.md §7
- Source: Belmont, Shimomura, arXiv 2109.01059v2, Lemma 4.3 (p. 13), for beta_{9/j} from S/3; Lemma 5.6 (p. 17)
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 2.3.4(a) and (c) (p. 54); Table A3.4
- Source: Wan, arXiv 2611.26621, Theorem 1.1, for x_153; as the ledger cites it, no copy at hand
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The statement holds at all 15 places, but the reason given at (119,5) was wrong: the two named classes are proportional. Another reason works: beta_1 maps (109,3) isomorphically onto (119,5). At (154,2) order 3 was ascribed to Behrens and Pemmaraju, whose corollary does not speak of orders. *Since then:* Both reasons are replaced; for (154,2) by an argument of ours with alpha_1, which the reader has not seen. We computed both again with our own program.

In Lean (`RankTable.lean`, `Extensions.lifts`, fingerprint `0829713cb794`):

```lean
  lifts : ∀ s ∈ P.lifts, C.stage s ≤ C.stage (s + 1) ⊔ killedBy G p

def plans3 : List StemPlan :=
  [⟨109, 1, 0, 3, [3]⟩, ⟨110, 1, 0, 2, [2]⟩, ⟨111, 1, 1, 1, []⟩, ⟨112, 1, 0, 2, []⟩,
   ⟨113, 1, 0, 1, []⟩, ⟨114, 1, 0, 1, []⟩, ⟨115, 1, 1, 1, []⟩, ⟨116, 1, 0, 2, []⟩,
   ⟨117, 1, 0, 3, [3]⟩, ⟨118, 1, 0, 2, [2]⟩, ⟨119, 1, 2, 3, [5]⟩, ⟨120, 1, 0, 2, [4]⟩,
   ⟨121, 1, 0, 1, []⟩, ⟨122, 1, 0, 2, [2]⟩, ⟨123, 1, 1, 0, []⟩, ⟨124, 1, 0, 0, []⟩,
   ⟨125, 1, 0, 1, []⟩, ⟨126, 1, 0, 2, [2]⟩, ⟨127, 1, 1, 2, [5]⟩, ⟨128, 1, 0, 0, []⟩,
   ⟨129, 1, 0, 1, []⟩, ⟨130, 1, 0, 2, [2]⟩, ⟨131, 1, 2, 0, []⟩, ⟨132, 1, 0, 0, []⟩,
   ⟨133, 1, 0, 1, []⟩, ⟨134, 1, 0, 1, []⟩, ⟨135, 1, 1, 0, []⟩, ⟨136, 1, 0, 1, []⟩,
   ⟨137, 1, 0, 1, []⟩, ⟨138, 1, 0, 2, [2]⟩, ⟨139, 1, 1, 0, []⟩, ⟨140, 1, 0, 1, []⟩,
   ⟨141, 3, 3, 0, []⟩, ⟨142, 1, 0, 0, []⟩, ⟨143, 1, 3, 1, []⟩, ⟨144, 1, 0, 2, []⟩,
   ⟨145, 1, 0, 1, []⟩, ⟨146, 1, 0, 2, []⟩, ⟨147, 1, 1, 1, []⟩, ⟨148, 1, 0, 1, []⟩,
   ⟨149, 1, 0, 1, []⟩, ⟨150, 1, 0, 0, []⟩, ⟨151, 1, 1, 1, []⟩, ⟨152, 1, 0, 0, []⟩,
   ⟨153, 1, 0, 3, [3]⟩, ⟨154, 1, 0, 2, [2]⟩, ⟨155, 1, 2, 0, []⟩, ⟨156, 1, 0, 3, [4]⟩,
   ⟨157, 1, 0, 2, [3]⟩, ⟨158, 1, 0, 0, []⟩]
```

<details><summary>The comment in Lean</summary>

In the filtrations of the list every class is detected by an element killed by $`p`.

</details>

## `range-split`

The image of J splits off: a generator of filtration 1 is represented by an element of the same order. Used in the stems 111, 115, 119, 127, 143, 147 and 151.

- Kind: print
- Used in: `threePrimary_stem`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 5.3.7(a) (p. 167); that im J is a direct summand is also said on p. 5, after 1.1.13
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. The seven stems are those with a cyclic summand and something above it. 5.3.7(a) gives the element that Lean asks for.

In Lean (`RankTable.lean`, `Extensions.split`, fingerprint `72f6147ea61b`):

```lean
  split : P.k ≠ 0 → P.m ≠ 0 →
    ∃ x : G, p ^ P.k • x = 0 ∧ C.stage (P.cyclic + 1) ⊔ .zmultiples x = ⊤

def plans3 : List StemPlan :=
  [⟨109, 1, 0, 3, [3]⟩, ⟨110, 1, 0, 2, [2]⟩, ⟨111, 1, 1, 1, []⟩, ⟨112, 1, 0, 2, []⟩,
   ⟨113, 1, 0, 1, []⟩, ⟨114, 1, 0, 1, []⟩, ⟨115, 1, 1, 1, []⟩, ⟨116, 1, 0, 2, []⟩,
   ⟨117, 1, 0, 3, [3]⟩, ⟨118, 1, 0, 2, [2]⟩, ⟨119, 1, 2, 3, [5]⟩, ⟨120, 1, 0, 2, [4]⟩,
   ⟨121, 1, 0, 1, []⟩, ⟨122, 1, 0, 2, [2]⟩, ⟨123, 1, 1, 0, []⟩, ⟨124, 1, 0, 0, []⟩,
   ⟨125, 1, 0, 1, []⟩, ⟨126, 1, 0, 2, [2]⟩, ⟨127, 1, 1, 2, [5]⟩, ⟨128, 1, 0, 0, []⟩,
   ⟨129, 1, 0, 1, []⟩, ⟨130, 1, 0, 2, [2]⟩, ⟨131, 1, 2, 0, []⟩, ⟨132, 1, 0, 0, []⟩,
   ⟨133, 1, 0, 1, []⟩, ⟨134, 1, 0, 1, []⟩, ⟨135, 1, 1, 0, []⟩, ⟨136, 1, 0, 1, []⟩,
   ⟨137, 1, 0, 1, []⟩, ⟨138, 1, 0, 2, [2]⟩, ⟨139, 1, 1, 0, []⟩, ⟨140, 1, 0, 1, []⟩,
   ⟨141, 3, 3, 0, []⟩, ⟨142, 1, 0, 0, []⟩, ⟨143, 1, 3, 1, []⟩, ⟨144, 1, 0, 2, []⟩,
   ⟨145, 1, 0, 1, []⟩, ⟨146, 1, 0, 2, []⟩, ⟨147, 1, 1, 1, []⟩, ⟨148, 1, 0, 1, []⟩,
   ⟨149, 1, 0, 1, []⟩, ⟨150, 1, 0, 0, []⟩, ⟨151, 1, 1, 1, []⟩, ⟨152, 1, 0, 0, []⟩,
   ⟨153, 1, 0, 3, [3]⟩, ⟨154, 1, 0, 2, [2]⟩, ⟨155, 1, 2, 0, []⟩, ⟨156, 1, 0, 3, [4]⟩,
   ⟨157, 1, 0, 2, [3]⟩, ⟨158, 1, 0, 0, []⟩]
```

<details><summary>The comment in Lean</summary>

If there is a cyclic summand and something above it, then some element that is killed by $`p^k` generates the group modulo the higher filtration.

</details>

## `rows-108`

The Adams spectral sequence of the sphere at 2 has in stem 108 these 53 classes on its page 2, one of them in filtration 7. The differentials out of the stem have these ranks, but nothing is said about d_r on filtration 7 for r >= 4. The lines that are hit are used for their number on page 2 only: that they are hit is deduced from the table of the stem 109. The d_5 onto filtration 10 is not in the file; it is that deduction.

- Kind: table
- Used in: `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 108; the one undetermined line is (108,7), level 9996
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-26 by a fourth fresh agent (claude-opus-5-6): **confirmed**. 53 lines. The Lean list differs from the file only in the open line of filtration 7 and in the hit line of filtration 10, and the claim names both. The orders are right for every r and s that the statement covers. The only other open differential at this stem is that of D_11, coming in.

In Lean (`TwoPrimary108.lean`, `rest108`, fingerprint `2eed792db18d`):

```lean
def rest108 : List Row :=
  [(6, .permanent), (6, .supports 2), (9, .supports 2), (10, .permanent), (10, .hit 5),
    (11, .hit 2), (11, .supports 3), (13, .permanent), (14, .supports 2), (15, .hit 3),
    (15, .supports 2), (16, .hit 2), (16, .hit 2), (16, .supports 2), (17, .hit 2),
    (17, .supports 2), (17, .supports 4), (18, .supports 2), (19, .hit 2), (19, .supports 3),
    (20, .hit 2), (20, .supports 2), (21, .hit 2), (21, .supports 4), (22, .hit 2), (22, .hit 2),
    (23, .supports 2), (24, .hit 2), (24, .hit 3), (26, .supports 2), (27, .hit 2), (27, .hit 4),
    (30, .hit 2), (30, .supports 4), (31, .hit 2), (32, .supports 2), (33, .hit 3),
    (33, .supports 2), (33, .supports 4), (34, .hit 2), (34, .supports 2), (35, .hit 2),
    (35, .hit 4), (36, .hit 2), (36, .hit 3), (37, .hit 2), (38, .hit 2), (39, .hit 4),
    (42, .supports 3), (48, .hit 4), (49, .hit 2), (50, .hit 2)]

def rows108 (r : ℤ) : List Row := (7, .supports r) :: rest108

  card_two : ∀ s, Nat.card (StemSpectralSequence.group map.Y.E 2 (108, s)) =
    2 ^ (rows108 4).countP (·.1 = s)

  card_out : ∀ r (hr : 2 ≤ r) s, (s = 7 → r < 4) →
    Nat.card (StemSpectralSequence.diff map.Y.E r (108, s) (107, s + r)).range =
      2 ^ (rows108 4).count (s, .supports r)
```

<details><summary>The comment in Lean</summary>

The lines of the stem $`108`, without the open one in filtration $`7`.

</details>

## `ten-108`

Both classes of stem 108 in filtration 10 come from S/2: h_1 Delta h_6 g is the image on page 2 of a permanent cycle in (109,10) of S/2, and h_0 h_3 x_{101,8} detects the image of an element of S/2 that is detected in (109,9). The second is a row with a jump, a statement about homotopy. One combination of the two classes is hit; Lean does not need to know which.

- Kind: table
- Used in: `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 109, iC = 1: (109,10) level 10000 and (109,9) level 9999; C2_AdamsE2_ss.csv, stem 109; S0_AdamsE2_ss.csv, (108,10): two permanent classes
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Lin, Wang, Xu, arXiv 2412.10879v2, Proposition 2.5(1), p. 8: what an extension says about elements
- Read again on 2026-12-26 by a fourth fresh agent (claude-opus-5-6): **confirmed**. Take for J the span of h_0 h_3 x_{101,8}. The table gives the jump only up to images of jump 0, but the other class also lifts, so this can be repaired. All four permanent cycles are covered, and a target that is hit does no harm.

In Lean (`TwoPrimary108.lean`, `Stem108Two.ten`, fingerprint `ca914c548804`):

```lean
  ten : FilledRows map.φ 10

structure FilledRows {n : ℤ} {X Y : ConvergingStem n} (φ : X ⟶ Y) (t : ℤ) where
  /-- The span of the targets of the rows with a jump. -/
  J : AddSubgroup ((Y.E.page 2).X (n, t))
  /-- *The rows of jump $`0`*: up to rows with a jump, a permanent cycle is $`f_*(a)` on the page
  $`2`, for a permanent cycle $`a`. -/
  row : ∀ b ∈ permanentCycles Y.E (n, t), ∃ a ∈ permanentCycles X.E (n, t),
    b - onPageTwo φ t a ∈ J
  /-- *The rows with a jump*: a target detects some $`f(y)`. This is about homotopy. -/
  jump : ∀ b ∈ J, ∃ y, DetectsAt t b (onGroups φ y)
```

<details><summary>The comment in Lean</summary>

Both classes in filtration $`10` come from $`S/2` (table).

</details>

## `lifts-108-two`

In filtration 6 and in filtration 13 of stem 108 there is one class that is the image, on page 2, of a permanent cycle of S/2 in stem 109 and the same filtration; neither is hit in the sphere. For filtration 13 this uses that the d_5 on D_{11} is not zero (the cards on the facts over C): the table alone would allow a d_8 from (109,5).

- Kind: table
- Used in: `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 109, iC = 1, the lines of level 10000 in filtrations 6 and 13; S0_AdamsE2_ss.csv, stem 108; C2_AdamsE2_ss.csv, stem 109
- Source: this atlas, scripts/conditional_map.py computes the images on page 2 from the relations of the data set and the names of its generators
- Read again on 2026-12-26 by a fourth fresh agent (claude-opus-5-6): **partly**. The two images, computed again, are right and the classes of S/2 are permanent. That nothing hits (108,13) does not follow from the table: it leaves D_11 in (109,5) open from d_5 on, so a d_8 is not excluded. It needs that d_5(D_11) is not zero. *Since then:* The claim names this now. The fact is a hypothesis of the same theorem, so nothing is added.

In Lean (`TwoPrimary108.lean`, `lifts108`, fingerprint `4e1d3c7b684b`):

```lean
def lifts108 : List (ℤ × ℤ) := [(6, 0), (13, 0)]
```

<details><summary>The comment in Lean</summary>

The two rows of jump $`0` outside the filtration $`10`.

</details>

## `tower-step`

Two steps of the Adams tower of the sphere and the multiplication by 2 between them: the groups, the boundaries, that the multiplication factors through the next step and commutes with the boundaries, and two pieces of exactness. For the stem 108 it is s = 6, n = 108, and a = x_{108,6}. The fields reads and lifts have cards of their own.

- Kind: standard
- Used in: `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Ravenel, Complex cobordism, 2nd ed., 2.1.3 (p. 42), (2.1.5) and (2.1.6) (p. 43), the diagram (2.1.9) and the text after it (p. 44), 2.2.10 (p. 51): the tower and its exact sequences. No place found for the multiplication by 2 that is compatible with the tower; proof in conditional-stems.md, section 16
- Read again on 2026-12-26 by a fourth fresh agent (claude-opus-5-6): **confirmed**. True for the canonical tower, by a proof of the reader. The places named in Ravenel did not support it: Lemma 3.1.3(b) is about h_0 times a permanent cycle, and x_{108,6} is not one. Lean does not tie the six groups to the spectral sequences. *Since then:* The sources are corrected, and the proof is in conditional-stems.md, section 16.

In Lean (`DoublingLemma.lean`, `DoublingStep`, fingerprint `79a3927e9c95`):

```lean
structure DoublingStep (E C : StemSpectralSequence) (x z : ℤ × ℤ) where
  /-- $`\pi_n(S_{s+1})`. -/
  A : Type
  /-- $`\pi_n(S_s/S_{s+2})`. -/
  Q₀ : Type
  /-- $`\pi_n(S_{s+1}/S_{s+3})`. -/
  Q₁ : Type
  /-- $`\pi_n(S_{s+2}/S_{s+3})`. -/
  L : Type
  /-- $`\pi_{n-1}(S_{s+2})`. -/
  B₀ : Type
  /-- $`\pi_{n-1}(S_{s+3})`. -/
  B₁ : Type
  [groupA : AddCommGroup A]
  [groupQ₀ : AddCommGroup Q₀]
  [groupQ₁ : AddCommGroup Q₁]
  [groupL : AddCommGroup L]
  [groupB₀ : AddCommGroup B₀]
  [groupB₁ : AddCommGroup B₁]
  /-- The boundary of the first quotient. -/
  δ₀ : Q₀ →+ B₀
  /-- The boundary of the second quotient. -/
  δ₁ : Q₁ →+ B₁
  /-- The multiplication by $`2`, which raises the filtration, on the quotients. -/
  m : Q₀ →+ Q₁
  /-- The same on $`S_{s+2} \to S_{s+3}`. -/
  m' : B₀ →+ B₁
  /-- The projection $`S_{s+1} \to S_{s+1}/S_{s+3}`. -/
  j : A →+ Q₁
  /-- The inclusion of $`S_{s+2}/S_{s+3}`. -/
  k : L →+ Q₁
  /-- The map of the tower, $`S_{s+3} \to S_{s+2}`. -/
  i : B₁ →+ B₀
  /-- The multiplication commutes with the boundaries (standard). -/
  comm : ∀ q, δ₁ (m q) = m' (δ₀ q)
  /-- Followed by the map of the tower it is the multiplication by $`2` (standard). -/
  i_m' : ∀ y, i (m' y) = 2 • y
  /-- Exactness (standard). -/
  δ₁_j : ∀ ξ, δ₁ (j ξ) = 0
  /-- Exactness (standard): the boundary of $`S_{s+2}/S_{s+3}` goes to zero in $`S_{s+2}`. -/
  i_δ₁_k : ∀ l, i (δ₁ (k l)) = 0
  /-- A lift of $`a`; it exists because $`a` is a class on the page $`2`. -/
  a : Q₀
  /-- *How $`x` is read* (standard): twice the lift of $`a` stands for $`h_0a`. So if $`x` detects
  $`\xi`, the two differ by something of higher filtration, after a change of $`\xi`. -/
  reads : ∀ c ∈ permanentCycles E x, c ≠ 0 → ∃ ξ l, m a = j ξ + k l
  /-- *How $`b` is read* (standard; uses $`b \neq 0`): the boundary of the lift of $`a` is detected
  by $`b`. If it is killed by $`2`, it lifts to $`S/2`, and the class of the lift is over $`b`. -/
  lifts : 2 • δ₀ a = 0 → ∃ c ∈ permanentCycles C z, c ≠ 0
```

<details><summary>The comment in Lean</summary>

*Two steps of the Adams tower and the multiplication by $`2`.* The tower is $`S = S_0 \leftarrow S_1 \leftarrow \dots`, and $`a` is a class of filtration $`s` in the stem $`n`. `E` is the spectral sequence of $`S`, with $`x = h_0a` at the position `x`; `C` is that of $`S/2`, with the classes over $`b = d_2(a)` at the position `z`.

</details>

## `tower-reads`

Let the lift of a class a to the quotient of two steps of the tower be given. If h_0 a is not zero on page 2 and a permanent cycle, then twice the lift is, up to an element of the next filtration, the image of a homotopy element. For the stem 108: a = x_{108,6}, h_0 a is the one class of (108,7), and twice the lift stands for it.

- Kind: ours, from standard facts
- Used in: `twoPrimary_stableStem_108`, `stableStem_108`
- Source: this atlas, proofs/stems-push.md, section 12, the lemma and its proof
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_basis.csv and _relations.csv: h_0 x_{108,6} is the basis element of (108,7)
- Read again on 2026-12-26 by a fourth fresh agent (claude-opus-5-6): **confirmed**. Confirmed by a proof of the reader, made without ours. It uses that h_0 x_{108,6} is the only class of (108,7) but zero; with a second class the statement could fail.

In Lean (`DoublingLemma.lean`, `DoublingStep.reads`, fingerprint `8decd43387ad`):

```lean
  reads : ∀ c ∈ permanentCycles E x, c ≠ 0 → ∃ ξ l, m a = j ξ + k l
```

<details><summary>The comment in Lean</summary>

*How $`x` is read* (standard): twice the lift of $`a` stands for $`h_0a`. So if $`x` detects $`\xi`, the two differ by something of higher filtration, after a change of $`\xi`.

</details>

## `tower-lifts`

The boundary y of the lift of a is detected by b = d_2(a). If 2y = 0, then y lifts to S/2 smash the tower, and the lift is detected by a permanent cycle of S/2 that goes to b on the top cell; it is not zero because b is not. For the stem 108: b = h_0 x_{107,7} in (107,8), and the class of S/2 is in (108,8), written (107,8) in Lean.

- Kind: ours, from standard facts
- Used in: `twoPrimary_stableStem_108`, `stableStem_108`
- Source: this atlas, proofs/stems-push.md, section 12, the lemma and its proof
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (108,6): d_2 of the class 0 is the class of (107,8)
- Read again on 2026-12-26 by a fourth fresh agent (claude-opus-5-6): **confirmed**. Confirmed by a proof of the reader, made without ours. It uses only that d_2(x_{108,6}) = h_0 x_{107,7} is not zero. That h_0 kills this class holds, but is not needed.

In Lean (`DoublingLemma.lean`, `DoublingStep.lifts`, fingerprint `702d9a159b21`):

```lean
  lifts : 2 • δ₀ a = 0 → ∃ c ∈ permanentCycles C z, c ≠ 0
```

<details><summary>The comment in Lean</summary>

*How $`b` is read* (standard; uses $`b \neq 0`): the boundary of the lift of $`a` is detected by $`b`. If it is killed by $`2`, it lifts to $`S/2`, and the class of the lift is over $`b`.

</details>

## `moore-108-order`

The page 2 of S/2 has one class in stem 108 and filtration 8; it lies over h_0 x_{107,7}. In Lean the stem is lowered by 1.

- Kind: table
- Used in: `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Lin, Wang, Xu, Zenodo 14875701, C2_AdamsE2_basis.csv, (108,8): one line, the generator with the name (h_0 (x_{107,7})[1])
- Read again on 2026-12-26 by a fourth fresh agent (claude-opus-5-6): **confirmed**. The order is right, also by the long exact sequence. The class is a generator with this name, not h_0 times a class, which does not exist. *Since then:* The wording of the source is corrected.

In Lean (`TwoPrimary108.lean`, `Stem108Two.card_moore`, fingerprint `f54b73d42962`):

```lean
  card_moore : Nat.card (StemSpectralSequence.group map.X.E 2 (107, 8)) = 2
```

<details><summary>The comment in Lean</summary>

One class of $`S/2` in the stem $`108` and filtration $`8` (table).

</details>

## `moore-108-d5`

The class of S/2 in stem 108 and filtration 8 supports a d_5 that is not zero, into (107,13). The whole claim that h_0 x_{108,6} is not a permanent cycle rests on it.

- Kind: table, one machine proof
- Used in: `twoPrimary_stableStem_108`, `stableStem_108`
- Source: Lin, Wang, Xu, Zenodo 14875701, C2_AdamsE2_ss.csv, (108,8): level 9995; Table of Proofs, rows 2434785 and 2434786, and 2419584 and 2419585 (the last two: d_5(x_{111,9,2}) = h_2 x_{107,13} in the sphere)
- Read again on 2026-12-26 by a fourth fresh agent (claude-opus-5-6): **confirmed**. In the table. That the class is no permanent cycle also follows from the d_5 of x_{111,9,2} in the sphere, since h_2 times the class is the image of x_{111,9,2}. That differential has a machine proof through another spectrum, which was not traced. *Since then:* The two rows with the reasons are added to the sources. The machine proof is traced since (conditional-stems.md, section 16): five steps, of which one, a d_3 in the cofibre of sigma^2, was not followed in detail.

In Lean (`TwoPrimary108.lean`, `Stem108Two.diff_moore`, fingerprint `acf85af10265`):

```lean
  diff_moore : StemSpectralSequence.diff map.X.E 5 (107, 8) (106, 13) ≠ 0
```

<details><summary>The comment in Lean</summary>

*It supports a $`d_5`* (table).

</details>

## `d9-108`

At 3 the class of (108,4) is beta_2 beta_{6/3}, a product of permanent cycles, so d_9 from it to (107,13) is zero. A second reason needs no name for the class: (107,13) is gone from page 6 on.

- Kind: print
- Used in: `threePrimary_stableStem_108`, `stableStem_108`
- Source: Ravenel, Complex cobordism, 2nd ed., Table A3.4 (p. 369), stem 108: beta_2 beta_{6/3} is in the list of the cokernel of J
- Source: Belmont, Shimomura, arXiv 2109.01059v2, (1.1), for beta_{6/3}
- Read again on 2026-12-26 by a fourth fresh agent (claude-opus-5-6): **confirmed**. Both factors are permanent cycles. No source read says that the product generates the group. It is not needed: beta_1^8 beta_2 in (106,18) must be hit by a d_5 from (107,13), which has order 3 and is so gone from page 6 on. *Since then:* The second reason is added to the claim.

In Lean (`TwoPrimary108.lean`, `D9Zero`, fingerprint `6ca71b53e30e`):

```lean
def D9Zero (E : StemSpectralSequence) : Prop := E.diff 9 (108, 4) (107, 13) = 0
```

<details><summary>The comment in Lean</summary>

(P3) *Print.* The class $`\beta_2\beta_{6/3}` in filtration $`4` is a product of permanent cycles, so its $`d_9` is zero. The table alone would allow a $`d_9` onto $`(107, 13)`.

</details>

## `rows-105`

The Adams spectral sequence of the sphere at 2 has in stem 105 these 49 classes on its page 2, with these ranks of differentials. Nothing is said about d_r from (106,6) for r >= 12: this is the one open line that can reach the stem.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 105 and 106; the open line is (106,6), level 9988
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. all 49 rows agree, and so do the ranks into and out of the stem, read a second time from the rows of 104 and 106. No row of 105 is open; the only open row of 106 is (106,6)[0], level 9988, so d_r is zero for r < 12 as `card_in` says. Stem 106 is empty below filtration 6 and has one class there.

In Lean (`TwoPrimary105.lean`, `rows105`, fingerprint `e399ed87fdf6`):

```lean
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

  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (105, s)) =
    2 ^ rows105.countP (·.1 = s)

  card_out : ∀ r (hr : 2 ≤ r) s, Nat.card (StemSpectralSequence.diff S.E r (105, s)
    (104, s + r)).range = 2 ^ rows105.count (s, .supports r)

  card_in : ∀ r (hr : 2 ≤ r) s, ¬ (s - r = 6 ∧ 12 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (106, s - r) (105, s)).range =
      2 ^ rows105.count (s, .hit r)

  card_106_low : ∀ s, 0 ≤ s → s < 6 → Nat.card (StemSpectralSequence.group S'.E 2 (106, s)) = 1

  card_106_6 : Nat.card (StemSpectralSequence.group S'.E 2 (106, 6)) = 2
```

<details><summary>The comment in Lean</summary>

The lines of the stem $`105`.

</details>

## `gap-98`

In stem 98 nothing is left on the last page in the filtrations 7, 9, 10, 12, 13 and 16 to 49.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 98; no open line in the stem, and the open ones of stem 99 end elsewhere
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. no row in the listed filtrations is permanent or open. The open line (99,7)[0] (level 9993) can reach (98,14) and (98,15), which are not in the list; so "end elsewhere" is right, but these two positions are not certain to survive. No card needs that they survive.

In Lean (`TwoPrimary105.lean`, `Stem98.gap`, fingerprint `ace1147b4320`):

```lean
  gap : ∀ s, s ∈ [(7 : ℤ), 9, 10, 12, 13] ∨ 16 ≤ s ∧ s < 50 →
    Nat.card (StemSpectralSequence.group B.E 200 (98, s)) = 1
```

<details><summary>The comment in Lean</summary>

*Nothing is left in these filtrations* (table).

</details>

## `nu-tilde`

Since sigma nu = 0, nu lifts to an element of pi_11(C sigma), of Adams filtration 1. The product with it is a map from the stem 95 of the sphere to the stem 106 of C sigma, raises the filtration by 1 and is on page 2 the product with a class over h_2. Followed by the map to the top cell it is the product with nu. The structure ShiftMap says only: a homomorphism, maps on page 2, and that an element on a class goes to one on its image.

- Kind: standard
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: this atlas, standard; sigma nu = 0, for instance by Toda. No place is named for the lift
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. the table itself gives the lift: a permanent class of filtration 1 over h_2. The rule `detects` is the usual one for a product with an element of filtration 1; I did not look up sigma nu = 0 in Toda.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.nuTilde`, fingerprint `3c64ffeebf6f`):

```lean
  nuTilde : ShiftMap A T 1

  q : ShiftMap T P.B 0
```

<details><summary>The comment in Lean</summary>

The product with $`\tilde\nu \in \pi_{11}(C\sigma)` over $`\nu`, of filtration $`1` (standard; it exists because $`\sigma\nu = 0`). Followed by `q` it is the product with $`\nu`.

</details>

## `sigma-exact`

The sequence S -> C sigma -> S^8 -> S^1 is exact on homotopy: what goes to zero on the top cell comes from the sphere, and sigma times an image from C sigma is zero.

- Kind: standard
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: this atlas, the long exact sequence of a cofibre sequence
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. this is the long exact sequence.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.exact`, fingerprint `a2c4e7b6acb0`):

```lean
  exact : ∀ y, q.hom y = 0 → ∃ z, onGroups i z = y

  σ_q : ∀ y, σ (q.hom y) = 0
```

<details><summary>The comment in Lean</summary>

Exactness (standard).

</details>

## `c-nu-eight`

The map S -> C nu is zero on the multiples of nu. It is not zero on an element of stem 98 of filtration exactly 8. So no multiple of nu has filtration exactly 8. The row has a jump: the image has filtration 9.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Cnu__S0.csv, iC = 0, (98,8), base 1: target (98,9)[0,2], level 9999; Cnu_AdamsE2_ss.csv, (98,9)[0,2]: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. [1] is the only class left in (98,8), and elements of filtration 11 and higher go to filtration 11 and higher, so the statement holds for every such x. The target is not hit: the open lines of stem 99 of C nu start too late to reach filtration 9.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.j_eight`, fingerprint `6cf1201f07f3`):

```lean
  j_eight : ∀ x ∈ P.F.stage 8, x ∉ P.F.stage 9 → j x ≠ 0

  j_nu : ∀ y, j (q.hom (nuTilde.hom y)) = 0
```

<details><summary>The comment in Lean</summary>

*An element of filtration exactly $`8` is not zero in $`C\nu`* (table: the row of $`h_2x_{95,7}`, with jump $`1`).

</details>

## `h2g3-permanent`

h_2 g_3 in (95,5) is a permanent cycle. The table of Lin, Wang and Xu leaves one differential open, a d_11 to (94,16). Over C the class has a lift of weight 50, and Ext over C is zero in (94,16) in weight 50. So it is enough that the lift reaches this page in weight 50; the places with tau-torsion before are looked at one by one, with the table of the cofibre of tau.

- Kind: ours, from tables over C
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (95,5), base 1: open, level 9989
- Source: this atlas, data/ext/motivic-c-large.csv.gz, stem 94; proofs/stems-push.md; the reasoning of a second reader of the stem 105
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. With our own computed tables of the cofibre of tau. h_2 g_3 has weight 50, and (94,16) is zero in weight 50. Before page 11 the tau-torsion of weight 50 is at two places only: (94,13)[1] is hit by a d_3 (d_2 of the weight 51 class of (95,10) is the torsion class (94,12)[2], and in Ctau the lift of that class has a d_2 onto (94,13)[1]); and (94,14)[2] is not zero in Ctau and not hit there, so it cannot be a d_9 of our class. From page 12 on nothing is left classically in stem 94, filtration 17 and higher.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.g_mem`, fingerprint `feae497f4187`):

```lean
  g_mem : g ∈ permanentCycles A.E (95, 5)

  g : (A.E.page 2 le_rfl).X (95, 5)
```

<details><summary>The comment in Lean</summary>

*It is a permanent cycle* (ours, by comparison with $`\mathbb{C}` and the cofibre of $`\tau`).

</details>

## `h2-h2g3`

h_2 times h_2 g_3 is zero in Ext.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_basis.csv and _relations.csv: the product h_2^2 g_3; S0_AdamsE2_ss.csv, (98,6)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. h_2 g_3 = (95,5)[1], and h_2 times it reduces to zero. The other class [0] = d_1 h_6 has a nonzero product, so g must be [1], as the card says.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.h2_g`, fingerprint `9e5edd808a00`):

```lean
  h2_g : q.page (5 + 1) (nuTilde.page 5 g) = 0
```

<details><summary>The comment in Lean</summary>

$`h_2 \cdot h_2g_3 = 0` (product in Ext).

</details>

## `c1-in-c-sigma`

The product of the lift of nu with h_2 g_3 is the image of C_1 in (106,6) of C sigma, and is not hit: the stem 107 of C sigma begins in filtration 5.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, Csigma_AdamsE2_ss.csv, stem 107, the lowest filtration; Csigma_AdamsE2_basis.csv, (106,6)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. I computed h_2 g_3 times h_2[8] = (106,6)[1] = C_1 on the bottom cell, so it is not zero. Stem 107 has nothing below filtration 5, so no d_r with r >= 2 reaches filtration 6.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.g_not_hit`, fingerprint `fd2c2b33adb4`):

```lean
  g_not_hit : nuTilde.page 5 g ∉ boundaries T.E (106, 5 + 1)
```

<details><summary>The comment in Lean</summary>

*Its image $`i(C_1)` in $`C\sigma` is not hit* (table).

</details>

## `h1x94-8`

There is an element on h_1 x_{94,8} in (95,9), so the class is a permanent cycle. The table leaves a d_7 to (94,16) open; the reason is that of the card on h_2 g_3, with the same weight.

- Kind: ours, from tables over C
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (95,9), base 0: open, level 9993
- Source: this atlas, data/ext/motivic-c-large.csv.gz, stem 94
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. With the same computed tables. the argument is the same. (94,11) and (94,12) have no torsion of weight 50 that matters, (94,13)[1] is already gone on page 4, (94,14)[2] survives in Ctau, (94,16) is zero in weight 50. Classically nothing is left for d_8 and longer.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.y_mem`, fingerprint `c65fa983b4a8`):

```lean
  y_mem : y ∈ (filtration finite_A).stage 9
```

<details><summary>The comment in Lean</summary>

It has this filtration; the class is a permanent cycle (ours, as for $`h_2g_3`).

</details>

## `nu-y`

The product of this element with nu has filtration exactly 11: it is on h_2 x_{95,10}. The product h_1 h_2 x_{94,8} is zero in Ext, and the class over h_1 x_{94,8} in C nu has a d_3 onto a class over h_1^2 x_{92,10} = (94,12)[1]. This class is d_2 of x_{95,10}, so a cycle on h_1 x_{94,8} needs a correction by x_{95,10}, and the correction gives the product on h_2 x_{95,10}, which is not hit.

- Kind: ours, from a table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, Cnu_AdamsE2_ss.csv, (99,9)[0]: d_3 onto (98,12)[0], level 9997, and (98,12)[0]: hit by a d_3; Cnu_AdamsE2_basis.csv; S0_AdamsE2_ss.csv, (98,11)
- Source: this atlas, the comparison is the 3x3 argument for a boundary in a cofibre sequence
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The Lean statement is confirmed; the reason on the card has a wrong step. (98,12)[0] of C nu is **not** the image of a class of the sphere: it is h_1 x_{92,10} on h_1[4] and lies over h_1^2 x_{92,10} = (94,12)[1], which is not zero on page 2. The right argument: (94,12)[1] is d_2 of x_{95,10}, so a cycle on h_1 x_{94,8} needs a correction by x_{95,10}, and this correction gives nu y on h_2 x_{95,10} = (98,11)[0], which is not hit. So filtration exactly 11 is true, for every y on this class; the card should be rewritten. *Since then:* The reason in the claim is rewritten after this reading.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.nu_y_mem`, fingerprint `1f8d65fbf8fb`):

```lean
  nu_y_mem : q.hom (nuTilde.hom y) ∈ P.F.stage 11

  nu_y_not_mem : q.hom (nuTilde.hom y) ∉ P.F.stage 12
```

<details><summary>The comment in Lean</summary>

*Its product with $`\nu` has filtration at least $`11`* (ours).

</details>

## `eleven-98`

In stem 98 and filtration 11 one class is left from page 7 on. (There are two on page 2; the other one supports a d_6.)

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (98,11): levels 9000 and 9994
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. [1] is gone from page 7 on. The open line (99,7)[0] starts with d_7 and cannot hit filtration 11, so the order is 2 on every page from 7 on.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.card_eleven`, fingerprint `5bce81a6f2f6`):

```lean
  card_eleven : ∀ r (_ : 2 ≤ r), 7 ≤ r →
    Nat.card (StemSpectralSequence.group P.B.E r (98, 11)) = 2
```

<details><summary>The comment in Lean</summary>

One class is left in $`(98, 11)` (table).

</details>

## `fourteen-98`

A multiple of nu in filtration at least 14 of stem 98 is on zero or on e_0 g A, and that class is the image of a permanent cycle in (106,14) of C sigma. The other class, x_{98,14}, does not occur. It has weight 51 over C. An element x of stem 95 lifts to weight 49, up to the image of J, and nu x to weight 51; this lift goes to zero in the cofibre of tau, so it is tau times an element of weight 52, where x_{98,14} has no multiple by a power of tau. A second reason: in weight 50 an element on tau x_{98,14} is not zero in the cofibre of tau.

- Kind: ours, from tables over C; table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (98,14); cofseq_S0__Csigma__S0.csv, iC = 1, (106,14), base 1, level 10000; the product h_2 x_{98,14} is the class of (101,15)
- Source: this atlas, data/ext/motivic-c-large.csv.gz, stem 98, weights; computed tables of the cofibre of tau in stem 95
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The Lean statement is confirmed by my own argument; the reason on the card is not enough and one sentence is wrong. "Multiples of nu lift to weight 52" fails for the element on Delta h_1 h_3 h_6 = (95,7)[1], whose class has weight 49; and "h_2 kills what they can be on" does not exclude a hidden product with nu. What works: up to the image of J (its product with nu is in filtration 50) every x of stem 95 has Adams-Novikov filtration at least 3, so it lifts to weight 49 and nu x to weight 51, hence tau^k nu x in weight 50 is divisible by tau. But x_{98,14} has weight 51 and a d_4 onto the torsion class (97,18)[3] (Ctau, (98,14), weight 51), so an element on tau x_{98,14} is seen in Ctau by the class of (98,17), weight 50, which survives; so it is not divisible by tau, also after adding the class e_0 g A. *Since then:* The claim is rewritten. The first reason in it, for the product and not for x, is that of a reader of the stem 106; the second is that of this reader. So the statement now has two arguments, and neither is in print.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.fourteen`, fingerprint `583c32354925`):

```lean
  fourteen : ∀ x, q.hom (nuTilde.hom x) ∈ P.F.stage 14 →
    ∃ a ∈ permanentCycles T.E (106, 14), DetectsAt (14 + 0) (q.page 14 a) (q.hom (nuTilde.hom x))
```

<details><summary>The comment in Lean</summary>

*A multiple of $`\nu` in filtration $`14` lies on a class that comes from $`C\sigma`* (ours, by weights over $`\mathbb{C}`; table).

</details>

## `fifteen-98`

Every permanent cycle in stem 98 and filtration 15 is the image of a permanent cycle in (106,15) of C sigma.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Csigma__S0.csv, iC = 1, stem 106, filtration 15, the row to (98,15); Csigma_AdamsE2_ss.csv, (106,15)[0,2]: level 9000
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. (98,15) has one class on page 2, so "every permanent cycle" is this class and zero.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.fifteen`, fingerprint `2471cf9b21c0`):

```lean
  fifteen : ∀ b ∈ permanentCycles P.B.E (98, 15 + 0), ∃ a ∈ permanentCycles T.E (106, 15),
    q.page 15 a = b
```

<details><summary>The comment in Lean</summary>

*Every permanent cycle in $`(98, 15)` comes from $`C\sigma`* (table).

</details>

## `fifty-98`

On the part of stem 98 in filtration at least 50 (one class, from the image of J) the product with sigma is injective.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`, `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Csigma__S0.csv, iC = 2, (98,50): target (105,52), level 9998; S0_AdamsE2_ss.csv, (105,52)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. filtration 50 and higher has order 2. It also follows from theory: the element is eta mu, and sigma eta mu = eta^2 rho is not zero in the K(1)-local sphere.

In Lean (`TwoPrimary105.lean`, `CSigmaLift.fifty`, fingerprint `c668981ea6d7`):

```lean
  fifty : ∀ x ∈ P.F.stage 50, σ x = 0 → x = 0
```

<details><summary>The comment in Lean</summary>

*On $`F^{50}` the product with $`\sigma` is injective* (table: a row with jump $`2`; the image of $`J`).

</details>

## `two-u`

Let u be an element of stem 98 on h_2 x_{95,7} in filtration 8. Then 2u has filtration at least 10, because h_0 h_2 x_{95,7} = 0.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_basis.csv and _relations.csv, h_0 h_2 = 0; S0_AdamsE2_ss.csv, (98,8), base 1
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. true for every u on this class.

In Lean (`TwoPrimary105.lean`, `SigmaMultiple.two_u_mem`, fingerprint `84695f3387d6`):

```lean
  two_u_mem : 2 • u ∈ P.F.stage 10

  u : P.B.Group
```

<details><summary>The comment in Lean</summary>

$`2u` has filtration at least $`10` ($`h_0h_2x_{95,7} = 0`).

</details>

## `two-nu-u`

2 nu u = 0. The product nu u is on (101,9)[1], and in filtration 9 and higher the stem 101 has enough elements of order 2: they come from permanent classes of S/2 in stem 102, in the filtrations 9, 10, 14 and 15.

- Kind: table, read by us
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, stem 102; C2_AdamsE2_ss.csv, stem 102, (102,9)[1], (102,10)[1], (102,14)[0], (102,15)[0]; S0_AdamsE2_ss.csv, stem 101; cofseq_S0__Cnu__S0.csv, iC = 2, (98,8)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. what is left in stem 101 above filtration 9 is (101,11)[1], (101,14)[0], (101,15)[0], and each carries an element of order 2, as does (101,9)[1]. So 2 nu u = 0 for every u on the class; the second class (101,9)[2], whose double is open, does not enter.

In Lean (`TwoPrimary105.lean`, `SigmaMultiple.nu_u`, fingerprint `7a546170fb5e`):

```lean
  nu_u : 2 • ν.hom u = 0
```

<details><summary>The comment in Lean</summary>

*$`2\nu u = 0`* (table: lifts of the classes of the stem $`101` to $`S/2`).

</details>

## `nu-eleven`

An element of stem 98 of filtration exactly 11 has a product with nu that is not zero; it is on (101,14). The row has a jump, so it is a statement about homotopy.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Cnu__S0.csv, iC = 2, (98,11), base 0: target (101,14), level 9997; S0_AdamsE2_ss.csv, (101,14): level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. b may be changed only by elements of filtration 14 and higher, whose products have filtration 15 and higher, so the statement holds for every b. The one open row of stem 102 is (102,30).

In Lean (`TwoPrimary105.lean`, `SigmaMultiple.nu_eleven`, fingerprint `c1c959b25a1f`):

```lean
  nu_eleven : ∀ b ∈ P.F.stage 11, b ∉ P.F.stage 12 → ν.hom b ≠ 0
```

<details><summary>The comment in Lean</summary>

*An element of filtration exactly $`11` has a product with $`\nu` that is not zero* (table: a row with jump $`3`).

</details>

## `e0ga`

e = kappa-bar times an element on e_0 A in stem 78 is on e_0 g A in (98,14).

- Kind: table (product in Ext)
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_basis.csv and _relations.csv: g times e_0 A is the class (98,14)[1]; S0_AdamsE2_ss.csv, stem 78
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. the factor must be [1] = e_0 A; the other class x_{78,10} supports a d_2.

In Lean (`TwoPrimary105.lean`, `SigmaMultiple.detects_e`, fingerprint `32a0d144c034`):

```lean
  detects_e : DetectsAt 14 c e

  c : (P.B.E.page 2 le_rfl).X (98, 14)

  e : P.B.Group
```

<details><summary>The comment in Lean</summary>

The class detects it (product in Ext).

</details>

## `nu-fourteen`

If a permanent cycle b in (98,14) has a product with h_2 that is hit in (101,15), then b is zero or the class of e, up to boundaries. For h_2 x_{98,14} is the class of (101,15), and it is not hit.

- Kind: table (product in Ext)
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_basis.csv, (101,15): h_2 times the generator of (98,14); S0_AdamsE2_ss.csv, (98,14) and (101,15)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. the permanent cycles are 0, [0], [1], [0]+[1]; those with a product that is hit are 0 and [1] = c. This is the statement, with the c of the card `e0ga`.

In Lean (`TwoPrimary105.lean`, `SigmaMultiple.nu_fourteen`, fingerprint `2290668520db`):

```lean
  nu_fourteen : ∀ b ∈ permanentCycles P.B.E (98, 14), ν.page 14 b ∈ boundaries C.E (101, 14 + 1) →
    b ∈ boundaries P.B.E (98, 14) ∨ b - c ∈ boundaries P.B.E (98, 14)
```

<details><summary>The comment in Lean</summary>

*In filtration $`14` the product with $`h_2` sees every class but this one* (product in Ext; table of the stem $`101`).

</details>

## `k1-98`

K is the kernel of the map from stem 98 to the K(1)-local sphere. The element u can be chosen in K, and e lies in K because kappa-bar does.

- Kind: ours; standard
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 5.3.7 (the image of J and its like at 2) and the list on p. 366
- Source: this atlas, u can be changed by an element on the class of filtration 50
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. u can be corrected by the element of filtration 50, which is not zero K(1)-locally; no other statement on u changes. kappa-bar goes to zero because the K(1)-local sphere has nothing in stem 20. Theorem 5.3.7 does not speak of the K(1)-local sphere, so the list on p. 366, or a source for its homotopy, should be named too. *Since then:* The list on p. 366 is now cited.

In Lean (`TwoPrimary105.lean`, `SigmaMultiple.u_mem`, fingerprint `80d5f3ea8459`):

```lean
  u_mem : u ∈ K

  K : AddSubgroup P.B.Group

  e_mem : e ∈ K
```

<details><summary>The comment in Lean</summary>

$`u` is one (ours).

</details>

## `sigma-kappa-bar`

sigma e = 0, because sigma kappa-bar = 0: it lies in K in stem 27, and stem 27 at 2 is the image of J.

- Kind: print
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Ravenel, Complex cobordism, 2nd ed., Table A3.3, stem 27
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. the table has no row for stem 27 and p. 366 gives Z/8 of im J there, so the kernel K is zero in this stem. sigma kappa-bar lies in K.

In Lean (`TwoPrimary105.lean`, `SigmaMultiple.σ_e`, fingerprint `ab1793182440`):

```lean
  σ_e : σ e = 0
```

<details><summary>The comment in Lean</summary>

$`\sigma e = 0`, because $`\sigma\bar\kappa = 0`: the stem $`27` has no such element (print).

</details>

## `sigma-k-15`

The product with sigma is zero on the elements of K in filtration at least 15 of stem 98. An element on (98,15) that sigma kills exists, by a permanent class of C sigma in (106,15); it lies in K, since sigma is injective on the class of filtration 50, and K has nothing in filtration 16 and higher.

- Kind: table; ours
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, Csigma_AdamsE2_ss.csv, (106,15)[0,2]: level 9000; cofseq_S0__Csigma__S0.csv, iC = 1; S0_AdamsE2_ss.csv, stem 98
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. some z on (98,15) comes from C sigma, so sigma z = 0; if z were not in K, sigma z would be sigma eta mu, not zero, K(1)-locally. K has nothing in filtration 16 and higher, so the part of K in filtration 15 is 0 and z.

In Lean (`TwoPrimary105.lean`, `SigmaMultiple.σ_K`, fingerprint `b9c1d5986fb9`):

```lean
  σ_K : ∀ b ∈ K, b ∈ P.F.stage 15 → σ b = 0
```

<details><summary>The comment in Lean</summary>

*On the part of `K` in filtration $`15` the product with $`\sigma` is zero* (table for $`C\sigma`).

</details>

## `sigma-u`

sigma u is on (105,10), on the sum of the two basis classes 0 and 1.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Csigma__S0.csv, iC = 2, (98,8), base 1: target (105,10)[0,1], level 9998; Csigma_AdamsE2_ss.csv, (106,8)[1]: d_2
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. a change of u by filtration 11 and higher moves sigma u only in filtration 12 and higher, so it holds for the same u as in `k1-98`. Nothing hits (105,10).

In Lean (`TwoPrimary105.lean`, `Stem105Two.detects_c`, fingerprint `e21fe749e9ce`):

```lean
  detects_c : DetectsAt 10 c (σ double.u)

  c : (S.E.page 2 le_rfl).X (105, 10)
```

<details><summary>The comment in Lean</summary>

*It detects $`\sigma u`* (table: a row with jump $`1`).

</details>

## `moore-exact-105`

The sequence S -> S/2 -> S^1 is exact on homotopy: the double of an element goes to zero in S/2, an element killed by 2 comes from S/2, and the composite of the two maps is zero.

- Kind: standard
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: this atlas, the long exact sequence of a cofibre sequence
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. this is the long exact sequence of S/2, with the right stems (106 -> 105).

In Lean (`TwoPrimary105.lean`, `Stem105Two.exact`, fingerprint `784a60484aa3`):

```lean
  exact : ∀ y, 2 • y = 0 → ∃ x, q.hom x = y

  i_two : ∀ y, onGroups i (2 • y) = 0

  q_i : ∀ z, q.hom (onGroups i' z) = 0
```

<details><summary>The comment in Lean</summary>

Exactness (standard).

</details>

## `not-over-105`

No class of S/2 in (106,10) goes to the class of sigma u on the top cell: h_0 times this class is not zero.

- Kind: table (product in Ext)
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_basis.csv, (105,10) and (105,11): h_0 times the basis classes 0 and 1 of (105,10) are the two basis classes of (105,11)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. c = [0]+[1], so h_0 c = [0]+[1] is not zero, and an image from the page 2 of S/2 is killed by h_0. This needs c to be the class of `sigma-u`, and it is.

In Lean (`TwoPrimary105.lean`, `Stem105Two.not_over`, fingerprint `6befd30261d7`):

```lean
  not_over : ∀ a, q.page 10 a ≠ c
```

<details><summary>The comment in Lean</summary>

*No class of $`S/2` in $`(106, 10)` lies over the class in filtration $`10`* ($`h_0c \neq 0` in Ext).

</details>

## `c1-in-moore`

The map S -> S/2 is injective on page 2 in (106,6): C_1 is not a multiple of h_0.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, C2_AdamsE2_basis.csv, (106,6): the one class is C_1 times the bottom cell
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. stem 106 has nothing in filtration 5, so C_1 is not a multiple of h_0.

In Lean (`TwoPrimary105.lean`, `Stem105Two.i_injective`, fingerprint `4006ffe09a0b`):

```lean
  i_injective : Function.Injective (onPageTwo i' 6)
```

<details><summary>The comment in Lean</summary>

$`C_1` does not go to zero ($`C_1` is not a multiple of $`h_0`).

</details>

## `moore-106`

S/2 has in stem 106 on page 2 below filtration 8 one class, in filtration 6; in filtration 8 nothing is left on page 3; in filtration 9 it has one class on page 2, whose differentials are open from d_7 on.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, C2_AdamsE2_ss.csv, stem 106, filtrations 0 to 9
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. the dimensions are 0 below 8 but for one in filtration 6, then 2 and 1. All four Lean fields agree.

In Lean (`TwoPrimary105.lean`, `Stem105Two.card_M_9`, fingerprint `0394b9109592`):

```lean
  card_M_9 : Nat.card (StemSpectralSequence.group M'.E 2 (106, 9)) = 2

  card_M_low : ∀ s, s < 8 → s ≠ 6 →
    Nat.card (StemSpectralSequence.group M'.E 2 (106, s)) = 1

  card_M_6 : Nat.card (StemSpectralSequence.group M'.E 2 (106, 6)) = 2

  card_M_8 : Nat.card (StemSpectralSequence.group M'.E 3 (106, 8)) = 1
```

<details><summary>The comment in Lean</summary>

One class in filtration $`9`; its differentials are open from $`d_7` on (table).

</details>

## `k1-105`

K is the kernel of the map from stem 105 to the K(1)-local sphere. Every double lies in K, because the image of the map is killed by 2. And K has no element but zero in filtration 22 and higher: the two classes there, in 52 and 53, are the image of J and its like.

- Kind: print
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 5.3.7, stems 8k + 1, and the list on p. 366: (Z/2)^2
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 105: the permanent classes in filtration 22 and higher are (105,52) and (105,53)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. the two classes are eta^2 rho and mu, and both are seen K(1)-locally, so K is zero there. As in `k1-98` the better place is the list on p. 366, since the statement needs that the group is (Z/2)^2 and not Z/4. *Since then:* The list on p. 366 is now cited.

In Lean (`TwoPrimary105.lean`, `Stem105Two.two_mem`, fingerprint `467abe179dd7`):

```lean
  two_mem : ∀ y, 2 • y ∈ K

  K : AddSubgroup S.Group

  K_inf : ∀ y ∈ K, y ∈ (filtration finite_S).stage 22 → y = 0
```

<details><summary>The comment in Lean</summary>

*Every double is one*: the rest of the stem is killed by $`2` (print, Adams).

</details>

## `not-hit-105`

A permanent cycle of (105,21) that is not hit goes to a class of S/2 in (105,21) that no d_r with r < 12 hits.

- Kind: table
- Used in: `twoPrimary_stableStem_105`, `stableStem_105`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 0, (105,21): target (105,21)[2], level 10000; S0_AdamsE2_ss.csv and C2_AdamsE2_ss.csv, (105,21); C2_AdamsE2_ss.csv, stem 106: the open lines are those of filtration 6 and 9
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. b is [0] or [0]+[1], with images [2] and [2]+[3]; known differentials hit exactly the span of [1]+[3] and [3], so neither is hit. A d_r with r < 12 would start in filtration 10 or higher, where stem 106 of S/2 has no open line.

In Lean (`TwoPrimary105.lean`, `Stem105Two.not_hit`, fingerprint `db1e375148ef`):

```lean
  not_hit : ∀ b ∈ permanentCycles S.E (105, 21), b ∉ boundaries S.E (105, 21) →
    onPageTwo i 21 b ∉ boundariesAt M.E (105, 21) 12 (by lia)
```

<details><summary>The comment in Lean</summary>

*In filtration $`21` the map to $`S/2` sees every class*, up to what is hit by a $`d_r` with $`r < 12` (tables for $`S` and $`S/2`, and the row of the map, of jump $`0`).

</details>

## `no-three-105`

The stable stem 105 has no element of order 3.

- Kind: print
- Used in: `stableStem_105`
- Source: Ravenel, Complex cobordism, 2nd ed., Table A3.4 (p. 369): no element in stem 105; the image of J is zero there because 106 is not divisible by 4
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. the table goes from 104 to 106, and im J at 3 lies in stems 4t-1. The one candidate by degree, alpha_1 beta_1^2 beta_{6/3} (3 + 20 + 82), is not in the table; from memory it is the target of the differential on beta_{9/9}, which fits the name x_106 = beta_7 +- beta_{9/9}.

In Lean (`TwoPrimary105.lean`, `NoThree105`, fingerprint `4ebfa53d2d08`):

```lean
def NoThree105 : Prop := ∀ x : StableStem 105, 3 • x = 0 → x = 0
```

<details><summary>The comment in Lean</summary>

The stem $`105` has nothing at $`3` (Ravenel, 2nd ed., Table A3.4, p. 369).

</details>

## `rows-106`

What is left of stem 106, or may be left, is one class in each of the filtrations 6, 8, 10, 12, 15 and 54. Below 6 there is nothing on page 2, in 6 and in 8 one class. In all other filtrations nothing is left on a late page.

- Kind: table
- Used in: `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 106: the lines with target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The lines with target [NULL] are (106,6)[0] at level 9988, and (106,8)[0], (106,10)[0], (106,12)[1], (106,15)[1], (106,54)[0] at level 9000. Every other line has a named source or target, and the differentials have length 5 at most. So page 200 is safe. The number of lines agrees with the number of basis elements in every filtration of the stem. Filtrations 6 and 8 have one class each on page 2 (C_1 and h_3 x_{99,7}), and nothing is below 6. Filtrations above 54 are empty in the table and also by the vanishing line, so the unbounded quantifier over s is fine. The level 9988 of C_1 means that the table leaves a d_12 or longer on C_1 open. The four fields of this card do not decide that. It is decided in the field `lift`, which has no card here.

In Lean (`TwoPrimary106.lean`, `Stem106Two.gone`, fingerprint `4671e05cf6f2`):

```lean
  gone : ∀ s, 7 ≤ s → s ∉ [(8 : ℤ), 10, 12, 15, 54] →
    Nat.card (StemSpectralSequence.group S.E 200 (106, s)) = 1

  card_low : ∀ s, 0 ≤ s → s < 6 → Nat.card (StemSpectralSequence.group S.E 2 (106, s)) = 1

  card_6 : Nat.card (StemSpectralSequence.group S.E 2 (106, 6)) = 2

  card_8 : Nat.card (StemSpectralSequence.group S.E 2 (106, 8)) = 2
```

<details><summary>The comment in Lean</summary>

*Nothing is left in the other filtrations* (table).

</details>

## `not-hit-106`

The class C_1 in (106,6) is not hit: the stem 107 begins in filtration 5.

- Kind: table
- Used in: `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 107, lowest filtration
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. A d_r into (106,6) starts in (107,6-r) with r at least 2, so in filtration 4 or lower. There is nothing there. The Lean statement says that only 0 is a boundary, which is the same.

In Lean (`TwoPrimary106.lean`, `Stem106Two.not_hit_6`, fingerprint `14c2921d5907`):

```lean
  not_hit_6 : ∀ a ∈ boundaries S.E (106, 6), a = 0
```

<details><summary>The comment in Lean</summary>

*It is not hit*: the stem $`107` begins in filtration $`5` (table).

</details>

## `lines-106`

In the filtrations 10, 12, 15 and 54 one class at most is left, up to classes that are hit, and it is the image of a permanent cycle of S/2 in stem 107 in the same filtration. The statement also holds if the classes in 12 and 15 are hit, which is open.

- Kind: table
- Used in: `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, stem 107: (10,0), (12,0), (15,1), (54,0), all of level 10000; C2_AdamsE2_ss.csv: these four are of level 9000; S0_AdamsE2_ss.csv, stem 106
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The lines are (107,10)[0] to [0], (107,12)[0] to [1], (107,15)[1] to [1], (107,54)[0] to [0], all at level 10000, and the four sources have level 9000 in S/2. I recomputed the images from the names of the basis: h_3 x_{99,9}; e_1 x_{68,8}, which the relations turn into h_3^2 x_{92,10}, basis element 1; Ph_1 x_{97,10}; h_1 x_{105,53}. All four agree. The permanent cycles of the sphere are then: in 10 and 12 only 0 and the class; in 15 the span of [1] and the hit class [0,1]; in 54 only 0 and the class. So the statement "hit, or differs from the image by a hit class" is right. The words "modulo hit classes" are really needed in filtration 15, and Lean has them. If an open differential hits the class in 12 or 15, the first alternative holds, so the statement is true in all open cases.

In Lean (`TwoPrimary106.lean`, `Stem106Two.lines`, fingerprint `763764672887`):

```lean
  lines : ∀ s ∈ [(10 : ℤ), 12, 15, 54], ∃ a ∈ permanentCycles M.E (107, s),
    ∀ b ∈ permanentCycles S.E (106, s + 0), b ∈ boundaries S.E (106, s + 0) ∨
      b - q.page s a ∈ boundaries S.E (106, s + 0)
```

<details><summary>The comment in Lean</summary>

*One class is left at most in each of these filtrations, and it comes from $`S/2`* (table: rows with jump $`0`).

</details>

## `ten-106`

The class in (106,10) is a permanent cycle and is not hit. The open lines of stem 107, in filtration 6, 7 and 9, can only reach filtration 12 and higher.

- Kind: table
- Used in: `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (106,10), base 0, and the open lines of stem 107: levels 9994, 9995, 9994
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. (106,10)[0] = h_3 x_{99,9} has level 9000, and no line says that it is hit. (107,5) supports a d_4 into (106,9). (107,6)[0] is open from d_6 on, (107,7)[0] from d_5 on, (107,9)[0] from d_6 on. So they reach filtrations 12, 12 and 15 at the lowest. (107,7)[1] is permanent and (107,8)[0] is itself hit. Nothing can reach (106,10).

In Lean (`TwoPrimary106.lean`, `Stem106Two.ten`, fingerprint `df85d8c96ce6`):

```lean
  ten : ∃ b ∈ permanentCycles S.E (106, 10), b ∉ boundaries S.E (106, 10)
```

<details><summary>The comment in Lean</summary>

*In filtration $`10` a class is left* (table).

</details>

## `high-106`

Stem 106 has an element of filtration at least 54 that is not zero: eta times the element mu of stem 105. The cited theorem says that it is not zero. For the filtration: mu of stem 8k + 1 is made with k copies of the self map of S/2 of filtration 4, so for k = 13 it has filtration at least 53, and eta adds 1. This step is a standard argument of ours; we name no place for it.

- Kind: print
- Used in: `twoPrimary_stableStem_106`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 5.3.7, stems 8k + 2
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (106,54): level 9000
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The statement is true, but the printed theorem does not give the filtration. Theorem 5.3.7 (b) with t = 53 gives eta times mu in stem 106, and 5.3.8 shows it survives. It speaks of the Adams-Novikov filtration, not of the Adams filtration, so "at least 54" is not in it. The table line gives a permanent class in (106,54), but level 9000 alone does not exclude the long open differentials from stem 107. A bridge is needed. Either: mu in stem 8k + 1 is built with k copies of the self map of S/2 of Adams filtration 4, so for k = 13 it has filtration at least 53, and eta adds 1. Or: the class h_1 x_{105,53} is P^13 h_1^2, it goes to a nonzero class in the Adams spectral sequence of ko, which has no differentials, so it is not hit. Both are standard, and I argued them myself; I did not read them in a source. Theorems 3.4.16 (b) and 3.4.21 (a) are the nearer places in the same book, but they speak of iterates of Pi_2. With the indexing of 3.4.6, Pi_2 moves the stem by 16, and h_1^2 then does not reach stem 106. This looks like a slip in the index, but it should not be cited without a remark. The Lean statement itself is true in all open cases. *Since then:* The claim now names the step from the element mu to its Adams filtration, and calls it a standard argument of ours.

In Lean (`TwoPrimary106.lean`, `Stem106Two.high`, fingerprint `2377096c5120`):

```lean
  high : ∃ y ∈ (filtration finite_S).stage 54, y ≠ 0
```

<details><summary>The comment in Lean</summary>

*In filtration $`54` too*: $`\eta` times the element $`\mu` of the stem $`105` (print).

</details>

## `moore-exact-106`

The sequence S/2 -> S^1 -> S^1 is exact on homotopy: the elements killed by 2 are the images from S/2.

- Kind: standard
- Used in: `twoPrimary_stableStem_106`
- Source: this atlas, the long exact sequence of a cofibre sequence
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. This is the long exact sequence of S -> S -> S/2 -> S^1 -> S^1 in stem 107 of S/2 and stem 106 of S. The indices are right: pi_107(S^1) is pi_106(S), and the map to the top cell keeps the filtration, so the shift is 0. The groups are finite 2-groups after completion at 2, and exactness is kept. No printed place is cited; it is a standard fact.

In Lean (`TwoPrimary106.lean`, `Stem106Two.exact`, fingerprint `e503b356c629`):

```lean
  exact : ∀ y, 2 • y = 0 → ∃ x, q.hom x = y

  two_q : ∀ x, 2 • q.hom x = 0
```

<details><summary>The comment in Lean</summary>

Exactness (standard).

</details>

## `moore-107`

S/2 has in stem 107 on page 2 nothing below filtration 5 and one class in filtration 5; the class in filtration 6, which lies over C_1, supports a d_2, so that nothing is left there on page 3.

- Kind: table
- Used in: `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, C2_AdamsE2_ss.csv, stem 107, filtrations 0 to 6
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The lowest line is (107,5), one class, h_4 g_3 on the bottom cell. (107,6) has one class, the generator C_1[1], which lies over C_1. It has level 9998 with target (106,8)[1], which is h_3 x_{99,7} on the bottom cell. The column d2 of the basis file says the same. So page 3 is zero in (107,6). The class h_0 h_4 g_3 of the sphere goes to zero in S/2 and does not add a second class.

In Lean (`TwoPrimary106.lean`, `Stem106Two.card_M_6`, fingerprint `79dc117f1cb3`):

```lean
  card_M_6 : Nat.card (StemSpectralSequence.group M.E 3 (107, 6)) = 1

  card_M_low : ∀ s, 0 ≤ s → s < 5 → Nat.card (StemSpectralSequence.group M.E 2 (107, s)) = 1

  card_M_5 : Nat.card (StemSpectralSequence.group M.E 2 (107, 5)) = 2
```

<details><summary>The comment in Lean</summary>

*The one class in filtration $`6` lies over $`C_1` and supports a $`d_2`* (table).

</details>

## `h4g3-106`

The class of S/2 in (107,5), the image of h_4 g_3, detects an element h, and h goes on the top cell to an element of filtration exactly 8, on h_3 x_{99,7}. The line has jump 3.

- Kind: table
- Used in: `twoPrimary_stableStem_106`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, (107,5), base 0: target (106,8)[0], level 9997; C2_AdamsE2_ss.csv, (107,5): level 9000; S0_AdamsE2_ss.csv, (106,8): level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The line is (107,5)[0] to (106,8)[0], level 9997, jump 3; the line for iC = 2 says the same from the other side. In S/2 the class is permanent, and it is not hit because stem 108 begins in filtration 6. In the sphere (106,8) is not hit: (107,5) supports a d_4, (107,6) is open only from d_6 on. The line speaks of some element h on the class, not of every one, and Lean also chooses one h, so this fits. I checked the jump by a second argument. The d_4 of h_4 g_3 in the sphere hits h_0 h_3 x_{99,7}, so h_4 g_3 is no permanent cycle there. If h went to filtration 9 or higher, one could correct h by the lifts of lines-106 until it goes to 0. Then h would come from the sphere, and h_4 g_3 would be permanent, a contradiction. h also cannot go to an element on C_1, because the d_2 of C_1[1] makes twice such an element nonzero of filtration 8. This argument takes from the table that the class is permanent in S/2.

In Lean (`TwoPrimary106.lean`, `Stem106Two.q_h_mem`, fingerprint `1e3f538a8e4a`):

```lean
  q_h_mem : q.hom h ∈ (filtration finite_S).stage 8

  q_h_not_mem : q.hom h ∉ (filtration finite_S).stage 9

  h_mem : h ∈ (filtration finite_M).stage 5

  h_not_mem : h ∉ (filtration finite_M).stage 6
```

<details><summary>The comment in Lean</summary>

*On the top cell it lies on $`h_3x_{99,7}`* (table: a row with jump $`3`).

</details>

## `rows-94`

The Adams spectral sequence of the sphere at 2 has in stem 94 these 58 classes on its page 2, with these ranks of differentials. Nothing is said about d_r from (95,5) for r >= 11 and from (95,9) for r >= 7: these are the two open lines that can reach the stem.

- Kind: table
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 94 and 95; the open lines are (95,5), base 1, level 9989, and (95,9), base 0, level 9993
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. A script compared the 58 rows of the Lean list with the 58 lines of the file: they are equal, with multiplicity. In the stems 93 to 96 every listed differential has as many sources as targets. The only open lines of stem 95 are (95,5)[1] from page 11 on and (95,9)[0] from page 7 on, and exactly these are left out in card_in (s - r = 5 with r >= 11, s - r = 9 with r >= 7). There is no open line in stem 94, so card_out decides nothing silently.

In Lean (`TwoPrimary94.lean`, `rows94`, fingerprint `553d075097a1`):

```lean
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

  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (94, s)) =
    2 ^ rows94.countP (·.1 = s)

  card_out : ∀ r (hr : 2 ≤ r) s, Nat.card (StemSpectralSequence.diff S.E r (94, s)
    (93, s + r)).range = 2 ^ rows94.count (s, .supports r)

  card_in : ∀ r (hr : 2 ≤ r) s, ¬ (s - r = 5 ∧ 11 ≤ r ∨ s - r = 9 ∧ 7 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (95, s - r) (94, s)).range =
      2 ^ rows94.count (s, .hit r)
```

<details><summary>The comment in Lean</summary>

The lines of the stem $`94`.

</details>

## `five-95`

Both classes of (95,5) are permanent cycles: d_1 h_6 by the table, h_2 g_3 by the argument of the card h2g3-permanent (the target (94,16) is zero over C in the weight 50 of the lift).

- Kind: ours, from tables over C; table
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (95,5): base 0 of level 9000, base 1 open, level 9989
- Source: this atlas, data/ext/motivic-c-large.csv.gz, stem 94; the card h2g3-permanent
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. [0] = d_1 h_6 has level 9000 and [1] = h_2 g_3 is open from page 11 on. Both motivic classes in (95,5) have weight 50. In (94,16) the generators have weights 55, 52 and 49, and the first two are killed by tau, so weight 50 is zero there. Earlier targets of weight 50 with tau-torsion on page 2 are only (94,13)[1] and (94,14)[2]. The second one is not zero and not hit in the cofibre of tau, so no class of the sphere hits it. For the first one the cofibre of tau has a d_2 from the lift in (95,11) onto it, and the d_2 of the weight 51 class in (95,10) is the torsion class (94,12)[2]; this gives a d_3 onto it in the sphere, by the usual zigzag, which I did not prove in detail. After page 11 nothing is left in stem 94 from filtration 17 on. So the statement holds, but it rests on computed tables of this atlas, not on a printed theorem.

In Lean (`TwoPrimary94.lean`, `Stem94Two.five`, fingerprint `349b318c839c`):

```lean
  five : permanentCycles A.E (95, 5) = ⊤
```

<details><summary>The comment in Lean</summary>

*$`h_2g_3` is a permanent cycle*, and so is the other class of filtration $`5`.

</details>

## `h1x94-8-95`

There is an element of filtration exactly 9 in stem 95, on h_1 x_{94,8}: the class is a permanent cycle by the argument of the card h1x94-8, and is not hit, because the product of the element with nu has filtration exactly 11 (card nu-y). On the page 7 it is the only class of (95,9).

- Kind: ours, from tables over C
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (95,9): base 0 open, level 9993; base 1 supports a d_2
- Source: this atlas, the cards h1x94-8 and nu-y
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The Lean fields hold; a shorter reason for "not hit" exists. x_{94,8} has weight 49, so h_1 x_{94,8} has weight 50, and the argument of five-95 applies again: the d_7 lands in a zero group, and the two torsion places are excluded as before. Filtration exactly 9 follows from "permanent and not hit". Not hit can be read directly in the table: below filtration 8 the stem 96 has only (96,5)[0], open from page 11 on, and (96,6)[0], permanent, and neither can reach (95,9). So the way over nu y is not needed here. On page 7 the group has order 2: [1] supports a d_2, and [0] has no differential before d_7.

In Lean (`TwoPrimary94.lean`, `Stem94Two.y_mem`, fingerprint `47a506757439`):

```lean
  y_mem : y ∈ (filtration finite_A).stage 9

  y_not_mem : y ∉ (filtration finite_A).stage 10

  card_95_9 : Nat.card (StemSpectralSequence.group A.E 7 (95, 9)) = 2
```

<details><summary>The comment in Lean</summary>

It has filtration $`9`: the class is a permanent cycle.

</details>

## `double-94`

Below filtration 16 every element of F^s is, up to F^{s+1}, one whose double lies in F^16. In the filtrations 4, 6 (one class of two) and 9 there are elements of order 2, from S/2. For the other class in 6 and the classes in 10 and 11 the table of the product with 2 is open only from the jumps 10, 6 and 5 on, and these reach filtration 16.

- Kind: table
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, stem 95: (4,0), (6,1), (9,0), of level 10000; iC = 2, stem 94: (6,0) level 9990, (10,0) level 9994, (11,0) level 9995, targets [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The column iC = 2 is indexed by the stem of the sphere itself, seen on low stems, so iC = 2 in stem 94 is the product with 2 on stem 94. An open row of level 10000-r says the class lies in Z_{r-1} of the extension spectral sequence. By the definition of these cycles there is an element x' on the class with 2x' in filtration s+r; this is about some x', not every one, and Lean also says only "there is". The jumps are 10 from 6, 6 from 10 and 5 from 11, and each sum is 16. The classes (94,4)[0], (94,6)[1] and (94,9)[1] are images of permanent classes of S/2 with jump 0, so they carry elements killed by 2. The cycles form a subgroup, so the sum of the two classes in filtration 6 is covered. If the class of x is hit or the position is empty, x' = 0 works. So the statement is right for every x in F^s and every s < 16. The real double may be zero or not; the statement leaves that open.

In Lean (`TwoPrimary94.lean`, `Stem94Two.double`, fingerprint `df8fea41ab5c`):

```lean
  double : ∀ s < 16, ∀ x ∈ (filtration finite_S).stage s, ∃ x' ∈ (filtration finite_S).stage s,
    x - x' ∈ (filtration finite_S).stage (s + 1) ∧ 2 • x' ∈ (filtration finite_S).stage 16
```

<details><summary>The comment in Lean</summary>

*Below filtration $`16` each class carries an element whose double has filtration $`16`* (table: from $`S/2`, or a row that is open only from this jump on).

</details>

## `c-eta-94`

In stem 94 of the cofibre of eta nothing is left in filtration 16 and higher.

- Kind: table
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Lin, Wang, Xu, Zenodo 14875701, Ceta_AdamsE2_ss.csv, stem 94, filtrations 16 to 46: no line has the target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. All lines of stem 94 from filtration 16 to 46 are hit or support a differential of length at most 5, and there is no line above 46. The open lines of stem 94 are in the filtrations 5, 7 and 8 only. Stem 95 of C eta has no open line at all, so no unknown d_r from there exists. Even if there were one, it could only make these groups smaller, and they are already trivial.

In Lean (`TwoPrimary94.lean`, `Stem94Two.gone_T`, fingerprint `89b419b23338`):

```lean
  gone_T : ∀ s, 16 ≤ s → Nat.card (StemSpectralSequence.group T.E 200 (94, s)) = 1
```

<details><summary>The comment in Lean</summary>

*From filtration $`16` on nothing is left* (table).

</details>

## `eta-exact-94`

The sequence S^1 -> S -> C eta -> S^2 is exact on homotopy: what goes to zero in C eta is a multiple of eta, and eta times an image from the top cell is zero. Also 2 eta = 0.

- Kind: standard
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: this atlas, the long exact sequence of a cofibre sequence
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The sequence is pi_93(S) by eta to pi_94(S), then to pi_94(C eta), and pi_95(C eta) to pi_93(S) by eta to pi_94(S). The top cell has dimension 2, so stem 95 of C eta goes to stem 93, and the filtration shift is 0; eta shifts it by 1. All indices in Lean agree. 2 eta = 0 is standard.

In Lean (`TwoPrimary94.lean`, `Stem94Two.exact`, fingerprint `80fa47e884a3`):

```lean
  exact : ∀ x, onGroups i x = 0 → ∃ z, η'.hom z = x

  eta_q : ∀ x, η'.hom (q.hom x) = 0

  two_eta : ∀ z, 2 • η'.hom z = 0
```

<details><summary>The comment in Lean</summary>

Exactness (standard).

</details>

## `rows-93`

In stem 93 classes are left on a late page only in the filtrations 5, 10, 11, 13, 14 and 15.

- Kind: table
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 93: the lines with target [NULL]; there is no open line in the stems 93 and 94
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The lines with target [NULL] are (5,0), (10,1), (11,1), (13,0), (13,2), (13,3), (14,0) and (15,0), all of level 9000. So the list 5, 10, 11, 13, 14, 15 is right. No line of the stems 93 and 94 is open, and all differentials are much shorter than 200.

In Lean (`TwoPrimary94.lean`, `Stem94Two.gone_93`, fingerprint `e70b76408a8b`):

```lean
  gone_93 : ∀ s, s ∉ [(5 : ℤ), 10, 11, 13, 14, 15] →
    Nat.card (StemSpectralSequence.group N.E 200 (93, s)) = 1
```

<details><summary>The comment in Lean</summary>

*In the other filtrations nothing is left* (table).

</details>

## `eta-five-93`

An element of stem 93 of filtration exactly 5 is on h_1 g_3, and its product with eta has filtration exactly 6: h_1^2 g_3 is not zero and is not hit.

- Kind: table
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Ceta__S0.csv, iC = 2, (93,5), base 0: target (94,6)[1], level 9999; S0_AdamsE2_ss.csv, (94,6), base 1: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. In (93,5) the only nonzero permanent cycle is [0] = h_1 g_3, because [1] supports a d_4 and nothing is hit there. I computed h_1 times it as (94,6)[1] = h_1^2 g_3. That class is of level 9000, and stem 95 has nothing below filtration 5, so it cannot be hit. So eta z is not in F^7, for every z of filtration exactly 5.

In Lean (`TwoPrimary94.lean`, `Stem94Two.eta_five`, fingerprint `fed2a9436059`):

```lean
  eta_five : ∀ z ∈ (filtration finite_N).stage 5, z ∉ (filtration finite_N).stage 6 →
    η'.hom z ∉ (filtration finite_S).stage 7
```

<details><summary>The comment in Lean</summary>

*An element on $`h_1g_3` has a product with $`\eta` in filtration $`6`* (table).

</details>

## `eta-lines-93`

In stem 93 in the filtrations 10 and 11 every permanent cycle is, up to classes that are hit, the image of a permanent cycle of the cofibre of eta in stem 95 in the same filtration.

- Kind: table
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Ceta__S0.csv, iC = 1, stem 95: (10,0) and (11,0) go to base 1, level 10000; Ceta_AdamsE2_ss.csv: both are of level 9000 (in (95,10) as the sum of base 0 and 2)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. In (93,10) the permanent cycles are spanned by [1] and nothing is hit. In (93,11) they are spanned by [1] and by [0], which is hit by a d_3. In C eta the classes (95,10)[0] and (95,11)[0] go to these two with jump 0. (95,11)[0] is of level 9000; for (95,10) the lines [0]+[2] and [2] are both of level 9000, so [0] is permanent too. The table gives targets modulo hit classes, and Lean asks for no more.

In Lean (`TwoPrimary94.lean`, `Stem94Two.lines`, fingerprint `3d8ff7e91fe6`):

```lean
  lines : ∀ s ∈ [(10 : ℤ), 11], ∀ b ∈ permanentCycles N.E (93, s + 0),
    ∃ a ∈ permanentCycles U.E (95, s), b - q.page s a ∈ boundaries N.E (93, s + 0)
```

<details><summary>The comment in Lean</summary>

*In filtration $`10` and $`11` what is left comes from the cofibre of $`\eta`* (table: rows with jump $`0`).

</details>

## `x92-12`

x_{92,12} is a permanent cycle in (92,12), and in stem 92 nothing is left in filtration 13 and higher.

- Kind: table
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (92,12), base 0: level 9000; the lines of stem 92 from filtration 13 on: none has the target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. (92,12)[0] = x_{92,12} is of level 9000. From filtration 13 on every line of stem 92 is hit or supports a differential, of length at most 6. The one open line of the stem is (92,4), a source, and does not matter here. I computed h_1 x_{92,12} = (93,13)[2], so detects_c holds if u is chosen on x_{92,12}. The field u_mem alone says only that u lies in F^12; the choice of u is fixed by detects_c together with thirteen.

In Lean (`TwoPrimary94.lean`, `Stem94Two.u_mem`, fingerprint `3f387759abaa`):

```lean
  u_mem : u ∈ (filtration finite_L).stage 12

  gone_92 : ∀ s, 13 ≤ s → Nat.card (StemSpectralSequence.group L.E 200 (92, s)) = 1

  detects_c : DetectsAt 13 c (η u)
```

<details><summary>The comment in Lean</summary>

It has filtration $`12`: the class is a permanent cycle (table).

</details>

## `two-g-93`

Stem 93 has an element, on h_0^4 Delta h_2^2 h_6 in filtration 11, whose double is detected in filtration 13, by P^2 d_0 h_6. The remark of the source leaves a possible error term M^2 h_2, which is h_0 x_{93,12} in the same filtration; it does no harm, because the card thirteen-93 names the three classes of (93,13) and holds with either class of the double.

- Kind: print
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Burklund, Isaksen, Xu, arXiv 2408.00987v1, Proposition 3.29 and Remark 3.30 (pp. 19-20)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The Lean field holds; the card's sentence on the error term is wrong. The source says there is a motivic and also classical 2 extension from h_0^4 Delta h_2^2 h_6 to P^2 d_0 h_6, so the claim on the double is right. But the possible error term of Remark 3.30, tau^2 M^2 h_2, is not in filtration 19. M^2 is in (90,12), so M^2 h_2 is in (93,13), the same filtration as P^2 d_0 h_6, and the weights agree (50 - 2 = 48). It is not zero classically: I computed h_2 M^2 = (93,13)[3] = h_0 x_{93,12}, of level 9000. So the comparison with the cofibre of tau alone leaves the class of the double open up to [3]. The synthetic proof of the Proposition names P^2 h_6 d_0 itself. The theorem does not suffer in either case: in Lean p is any class that detects 2g, and [3] is the class f, so p, c, f span the same group. The card should say this instead of "filtration 19, where the classical stem 93 has nothing". *Since then:* The sentence on the error term is corrected: it lies in filtration 13, and its class is one of the three of the card thirteen-93. The Lean statement did not change.

In Lean (`TwoPrimary94.lean`, `Stem94Two.detects_g`, fingerprint `873d9c2d3585`):

```lean
  detects_g : DetectsAt 13 p (2 • g)
```

<details><summary>The comment in Lean</summary>

*The double lies on $`P^2d_0h_6`* (print).

</details>

## `thirteen-93`

The permanent cycles of (93,13) are spanned, up to classes that are hit, by P^2 d_0 h_6, by h_1 x_{92,12}, which detects eta u, and by h_0 x_{93,12}, which detects the image of an element of the cofibre of eta.

- Kind: table
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (93,13): base 0, 2, 3 of level 9000, base 1 supports a d_6; S0_AdamsE2_basis.csv: the names; cofseq_S0__Ceta__S0.csv, iC = 1, (95,13), base 2: target base 3, level 10000; Ceta_AdamsE2_ss.csv, (95,13), base 2: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The permanent cycles of (93,13) are spanned by [0] = P^2 d_0 h_6, [2] = h_1 x_{92,12} and [3] = h_0 x_{93,12}; [1] supports a d_6 and nothing is hit. The products are computed. (95,13)[2] of C eta is of level 9000 and goes to [3] with jump 0, so detects_f holds. If 2g is detected by [0] plus any sum of [2] and [3], the three classes still span everything, so the statement holds whichever representative is taken, also with the error term M^2 h_2 = [3]. It would fail only if the class of 2g did not contain [0], and Proposition 3.29 excludes this.

In Lean (`TwoPrimary94.lean`, `Stem94Two.thirteen`, fingerprint `f4db08df196e`):

```lean
  thirteen : ∀ b ∈ permanentCycles N.E (93, 13), ∃ k m l : ℕ,
    b - (k • p + m • c + l • f) ∈ boundaries N.E (93, 13)

  detects_f : DetectsAt 13 f (q.hom x)
```

<details><summary>The comment in Lean</summary>

*What is left in filtration $`13`* is spanned by these three classes (table).

</details>

## `h0-lines-93`

In stem 93 what is left in the filtrations 14 and 15 is h_0 times a permanent cycle: h_0 P^2 d_0 h_6 and h_0^2 P^2 d_0 h_6.

- Kind: table (product in Ext)
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2, (93,13), base 0, and (93,14), base 0: level 9999, target base 0; S0_AdamsE2_ss.csv, (93,14) and (93,15)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. In (93,14) and (93,15) the class [1] is hit by a d_2 and [0] is of level 9000. I computed h_0 (93,13)[0] = (93,14)[0] and h_0 (93,14)[0] = (93,15)[0]. The rows with iC = 2 have level 9999 and target [0], as the card says. So modulo hit classes each permanent cycle is h_0 times a permanent cycle.

In Lean (`TwoPrimary94.lean`, `Stem94Two.h0_lines`, fingerprint `ec084cda98ae`):

```lean
  h0_lines : ∀ s ∈ [(13 : ℤ), 14], ∀ b ∈ permanentCycles N.E (93, s + 1),
    ∃ a ∈ permanentCycles N.E (93, s), b - t.page s a ∈ boundaries N.E (93, s + 1)

  t_hom : ∀ z, t.hom z = 2 • z
```

<details><summary>The comment in Lean</summary>

*In filtration $`14` and $`15` what is left is $`h_0` times a permanent cycle* (table).

</details>

## `moore-identity`

Twice the identity of S/2 is the composite S/2 -> S^1 -> S^0 -> S/2 with eta in the middle.

- Kind: print
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: Beaudry, Goerss, Henn, arXiv 1712.08182v4, Lemma 3.1.5 (p. 21), with 2j = 0
- Source: Toda, Composition methods in homotopy groups of spheres (1962), Corollary 3.7 (p. 51), the form with a Toda bracket
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The statement is true and a printed place gives it; the place named on the card was not found on this disk. I did not find Toda's paper of 1963 on this disk and did not read it. Lemma 3.1.5 says: if x in pi_n X has order 2, there is y in pi_{n+1}(X smash S/2) over x with 2y = j(x eta). This gives the Lean statement: for any w take x = r w, then w - y comes from the bottom cell, and 2j = 0, so 2w = j(eta r w). The proof there also has the universal case, that the group pi_1(S/2 smash S/2) is Z/4 with twice a generator equal to iota eta. Gheorghe states that multiplication by 2 on S/2 is not null, with pi_2(S/2) = Z/4, but not the formula. Toda's Corollary 3.7 is the bracket form: the bracket of 2, alpha, 2 contains alpha eta. The card should name Lemma 3.1.5. *Since then:* The card now names the lemma that was read, and Toda's book for the bracket.

In Lean (`TwoPrimary94.lean`, `Stem94Two.two_W`, fingerprint `a84669e18720`):

```lean
  two_W : ∀ w, 2 • w = j (η (r w))
```

<details><summary>The comment in Lean</summary>

*Twice the identity of $`S/2` is $`i\eta q`* (print, Toda).

</details>

## `moore-extension`

Since 2 eta = 0, eta extends over S/2: there is a map e from the suspension of S/2 to S whose composite with the bottom cell is eta. And an element killed by 2 comes from S/2.

- Kind: standard
- Used in: `twoPrimary_stableStem_94`, `stableStem_94`
- Source: this atlas, the long exact sequence of a cofibre sequence
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. 2 eta = 0 gives a map from the suspension of S/2 to S that is eta on the bottom cell. On homotopy it goes from pi_93(S/2) to pi_94(S), as in Lean, and e(j z) = eta z. An element of pi_92 killed by 2 lifts to pi_93(S/2). Signs do not matter because 2 eta = 0. The choice of the extension is not unique, but one fixed choice is enough.

In Lean (`TwoPrimary94.lean`, `Stem94Two.extend`, fingerprint `2af915f38c7a`):

```lean
  extend : ∀ z, e (j z) = η'.hom z

  exact_W : ∀ x, 2 • x = 0 → ∃ w, r w = x
```

<details><summary>The comment in Lean</summary>

It extends $`\eta` (standard).

</details>

## `rows-stem-93`

The Adams spectral sequence of the sphere at 2 has in stem 93 these 47 classes on its page 2, with these fates. Eight are permanent cycles that are not hit. No line of the stems 93 and 94 is open.

- Kind: table
- Used in: `twoPrimary_stableStem_93`, `stableStem_93`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 93 and 94
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. I compared the Lean list with the file by a program. Both have 47 lines and they are equal, and the basis file has 47 monomials in stem 93. The eight lines of level 9000 are in filtrations 5, 10, 11, 13 (three times), 14 and 15. No line of stem 93 or 94 has [NULL] at a level other than 9000. The one open line nearby is g_3 at (92,4), level 9995; its differential leaves stem 92 and does not touch stem 93, so HasRows decides nothing silently. A point that can confuse: IWX Lemma 5.65 has d_5(h_1 g_3) = h_1 h_6 d_0^2 over C, while the table has h_1 g_3 permanent. Both can hold. IWX also have d_3(Delta h_2^2 h_6) = tau h_1 h_6 d_0^2, and the classical file has the same as d_3 from (93,7) to (92,10), base 1. So on page 5 the target is killed by tau: h_1 g_3 does not survive over C, but tau h_1 g_3 can, and h_1 g_3 can classically.

In Lean (`TwoPrimary93.lean`, `rows93`, fingerprint `8da342c57826`):

```lean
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

  rows : HasRows S.E 93 rows93
```

<details><summary>The comment in Lean</summary>

The lines of the stem $`93`.

</details>

## `theta-maps-93`

Twice the identity of S/2 is the composite S/2 -> S^1 -> S^0 -> S/2 with eta in the middle. Since 2 theta_4 = 0, theta_4 extends over S/2, and since 2 theta_5 = 0, theta_5 lifts to S/2; the products with theta_4 and eta commute, and 2 eta = 0.

- Kind: print
- Used in: `twoPrimary_stableStem_93`, `stableStem_93`
- Source: Beaudry, Goerss, Henn, arXiv 1712.08182v4, Lemma 3.1.5 (p. 21), with 2j = 0
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Remark 7.11 (2 theta_5 = 0)
- Source: this atlas, the long exact sequence of a cofibre sequence
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The lemma gives one lift y with 2y = j(x) eta. Two lifts differ by j(z), and 2 j(z) = 0, so the formula holds for every w, as the Lean field says. The stems 62, 63, 92 and 93 of P, Q, R and B fit the maps. The extension of theta_4 exists because 2 theta_4 = 0. The order of theta_5 is no extra assumption: IWX Table 1 has 2^4 in stem 62, so every element of the 2-primary stem has order 2, and in the cofseq file all classes of stem 62 come from S/2.

In Lean (`TwoPrimary93.lean`, `ThetaBracket.two_W`, fingerprint `a957c10e4e1a`):

```lean
  two_W : ∀ w, 2 • w = j (η (r w))

  extend : ∀ x, e (j x) = θ' x

  comm : ∀ x, θ' (η x) = η' (θ x)

  two_eta : ∀ x, 2 • η' x = 0
```

<details><summary>The comment in Lean</summary>

*Twice the identity of $`S/2` is $`i\eta q`* (print, Toda).

</details>

## `theta-mul-93`

theta_4 theta_5 is divisible by 2, for an element theta_5 of the bracket of 2, theta_4, theta_4, 2, which has order 2.

- Kind: print
- Used in: `twoPrimary_stableStem_93`, `stableStem_93`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.83 with its proof
- Source: Burklund, Xu, arXiv 2302.11869v3, proof of Theorem 7.20: the same theta_5 lies in the bracket and has order 2
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. IWX say it as the card does: theta_4 theta_5 lies in theta_4 <2, theta_4, theta_4, 2> = <theta_4, 2, theta_4, theta_4> 2, so it is divisible by 2. The bracket is strictly defined because theta_4^2 = 0 and the 2-primary stem 61 is zero. Xu's Corollary 1.3 only says that some theta_5 has order 2, not that this one lies in the bracket. Burklund and Xu join the two facts without comment. This does no harm, because all of the 2-primary stem 62 has exponent 2. The proof in Lean uses only that eta theta_4 theta_5 = 0, which is weaker.

In Lean (`TwoPrimary93.lean`, `ThetaBracket.theta_mul`, fingerprint `08cda230d8d1`):

```lean
  theta_mul : ∃ x, θ (r w) = 2 • x
```

<details><summary>The comment in Lean</summary>

*$`\theta_4\theta_5` is divisible by $`2`* (print).

</details>

## `theta-bracket-93`

The product of a lift of theta_5 to S/2 with an extension of theta_4 over S/2, an element of the bracket of theta_4, 2, theta_5, is detected by h_1 g_3: it is not in filtration 6. This holds for every choice of lift and extension, because the indeterminacy has filtration at least 13 in the cofibre of tau. There the bracket is detected by h_0^3 h_4^2 h_6 in filtration 6: this is one sentence of the source, which gives no proof for it, so over C the element has filtration at most 6, and in weight 48 only tau h_1 g_3 is left there.

- Kind: ours, from print; tables over C
- Used in: `twoPrimary_stableStem_93`, `stableStem_93`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, proof of Lemma 5.65 (the detection); Example 3.1 (the bracket does not contain zero)
- Source: this atlas, data/ext/motivic-c-large.csv.gz, stem 93, weight 48, filtrations up to 6
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 93: the classes of the filtrations 3, 4, 5 and 6 other than h_1 g_3 support differentials
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The deduction holds, but the detection by h_0^3 h_4^2 h_6 is one sentence of IWX without a proof. (a) e(w) is a composite of a lift of theta_5 with an extension of theta_4, so it lies in the bracket up to sign. The indeterminacy modulo tau is theta_4 times degree (63,32) plus theta_5 times degree (31,16). In the atlas's table the survivors there start in filtration 26 and 11, so the indeterminacy has filtration at least 13. Hence if one element of the bracket modulo tau is detected by h_0^3 h_4^2 h_6 in filtration 6, all are, also the image of the element over C. The card says "for one choice", which is enough, but it holds for every choice of lift and extension. (b) Inclusion of the bottom cell does not lower the filtration, so the element over C has filtration at most 6. The classes of weight 48 there are h_4^2 h_6, h_0 h_4^2 h_6, h_0^2 h_4^2 h_6, tau h_1 g_3 and h_0^3 h_4^2 h_6; no class of the table in these places is tau-torsion. Classically all but h_1 g_3 support a d_4 or d_5 that is not zero, also in sums with h_1 g_3, so they are no permanent cycles over C either. So the element is on tau h_1 g_3, and after inverting tau it is on h_1 g_3, which is not hit: the filtration is exactly 5. (c) The choice of theta_5 does not matter. Modulo tau the other lifts from degree (62,32) to S/2 have filtration 9 or more, so they change the product only in filtration 10 or more. (d) The weak place is the input. IWX state the detection without proof or table entry. Example 3.1 gives, from computer data, only that the bracket does not contain zero in degree (93,48); the card should cite it. Burklund and Xu leave the point open: they say that the element is detected by h_1 g_3 or is further divisible by lambda. The atlas's table has other survivors in degree (93,48), in filtrations 10, 11, 13, 14, 15 and 17, so Example 3.1 alone does not give filtration 6. *Since then:* The card now says that the input is one sentence of the source without a proof there, names Example 3.1, and says that every element of the bracket has this filtration.

In Lean (`TwoPrimary93.lean`, `Stem93Two.y_not_mem`, fingerprint `ee17401f9349`):

```lean
  y_not_mem : bracket.y ∉ (filtration finite_S).stage 6
```

<details><summary>The comment in Lean</summary>

*It is on $`h_1g_3`* (print, and an argument on the indeterminacy).

</details>

## `moore-exact-93`

An element of stem 93 that comes from the top cell of S/2 is killed by 2.

- Kind: standard
- Used in: `twoPrimary_stableStem_93`, `stableStem_93`
- Source: this atlas, the long exact sequence of a cofibre sequence
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. S/2 -> S^1 -> S^1 with the second map 2 is part of the cofibre sequence. The map goes from stem 94 of S/2 to stem 93 of S, as in the Lean statement, and the composite is zero.

In Lean (`TwoPrimary93.lean`, `Stem93Two.two_q`, fingerprint `de6365f5bb29`):

```lean
  two_q : ∀ x, 2 • q.hom x = 0
```

<details><summary>The comment in Lean</summary>

Exactness (standard).

</details>

## `ten-93`

In stem 93 in filtration 10 every permanent cycle is, up to classes that are hit, the image of a permanent cycle of S/2 in stem 94 in the same filtration.

- Kind: table
- Used in: `twoPrimary_stableStem_93`, `stableStem_93`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, (94,10), base 1: target base 1, level 10000; C2_AdamsE2_ss.csv, (94,10), base 1: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. In (93,10) base 1 is permanent, base 0 supports a d_2 and base 2 a d_6, and nothing is hit. So the permanent cycles are 0 and base 1. The line 1,94,10,1,1,10000 sends the permanent class (94,10), base 1, to it with jump 0. The Lean statement says the same and allows a difference in the boundaries, as (3.4) needs.

In Lean (`TwoPrimary93.lean`, `Stem93Two.ten`, fingerprint `86b0b3f40452`):

```lean
  ten : ∀ b ∈ permanentCycles S.E (93, 10 + 0), ∃ a ∈ permanentCycles M.E (94, 10),
    b - q.page 10 a ∈ boundaries S.E (93, 10 + 0)
```

<details><summary>The comment in Lean</summary>

*In filtration $`10` what is left comes from $`S/2`* (table: a row with jump $`0`).

</details>

## `z-93`

Stem 93 has an element of filtration exactly 11, on h_0^4 Delta h_2^2 h_6, whose double is detected in filtration 13, by P^2 d_0 h_6, possibly plus h_0 x_{93,12}.

- Kind: print; table
- Used in: `twoPrimary_stableStem_93`, `stableStem_93`
- Source: Burklund, Isaksen, Xu, arXiv 2408.00987v1, Proposition 3.29 and Remark 3.30 (pp. 19-20)
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (93,11), base 1: level 9000
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. BIX claim the 2-extension to P^2 h_6 d_0 without an error term. The error term tau^2 M^2 h_2 belongs only to the other argument, by the cofibre of tau. The weights fit the card: M^2 h_2 has weight 50, and the only permanent classical class that comes from weight 50 is h_0 x_{93,12}. The Lean field leaves p free, so either value is allowed. There is a second argument from the LWX files alone. The class of P^2 d_0 h_6 goes to S/2 with jump at least 1, so into filtration 14 or more, and there only (93,14), base 2, is left, which is already the image of h_0 x_{93,12}. So P^2 d_0 h_6 or P^2 d_0 h_6 + h_0 x_{93,12} detects a double. If the element of filtration 5 has order 2, only an element of filtration 11 can have this double. The choice of z does not matter, since a change lies in filtration 13 or more and its double in filtration 14 or more.

In Lean (`TwoPrimary93.lean`, `Stem93Two.detects_z`, fingerprint `e61fba65ad58`):

```lean
  detects_z : DetectsAt 13 p (2 • z)

  z_mem : z ∈ (filtration finite_S).stage 11

  z_not_mem : z ∉ (filtration finite_S).stage 12
```

<details><summary>The comment in Lean</summary>

*The double lies on $`P^2d_0h_6`* (print).

</details>

## `h0-tower-93`

h_0^2 times the class of the double is h_0^2 P^2 d_0 h_6 in filtration 15, and is not hit.

- Kind: table (product in Ext)
- Used in: `twoPrimary_stableStem_93`, `stableStem_93`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2, (93,13), base 0, and (93,14), base 0: level 9999, target base 0; (93,13), base 3, comes from S/2, so its double is zero; S0_AdamsE2_ss.csv, (93,15), base 0: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The basis file writes (93,14), base 0, and (93,15), base 0, as h_0 and h_0^2 times the monomial of (93,13), base 0, so the product in Ext is read off directly. Both are permanent and not hit. If p contains h_0 x_{93,12}, its h_0^2-multiple is h_0^3 x_{93,12} = (93,15), base 1, which is hit by a d_2, so the sum is still not hit. A summand h_1 x_{92,12} would vanish because h_0 h_1 = 0. The statement holds for every possible p.

In Lean (`TwoPrimary93.lean`, `Stem93Two.h0_tower`, fingerprint `bf30410f56bb`):

```lean
  h0_tower : t.page 14 (t.page 13 p) ∉ boundaries S.E (93, 13 + 1 + 1)

  t_hom : ∀ x, t.hom x = 2 • x
```

<details><summary>The comment in Lean</summary>

*$`h_0^2P^2d_0h_6` is not hit* (table).

</details>

## `thirteen-stem-93`

The permanent cycles of (93,13) are spanned, up to classes that are hit, by the class of the double, by h_1 x_{92,12} and by h_0 x_{93,12}. The last two detect images of elements of S/2.

- Kind: table
- Used in: `twoPrimary_stableStem_93`, `stableStem_93`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (93,13): base 0, 2, 3 of level 9000, base 1 supports a d_6; cofseq_S0__C2__S0.csv, iC = 1: (94,13), base 1, goes to base 2 with level 10000, and (94,12), base 1, to base 3 with level 9999; C2_AdamsE2_ss.csv: both are of level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Bases 0, 2 and 3 are permanent, base 1 supports a d_6, and nothing in (93,13) is hit. So the permanent cycles are spanned by bases 0, 2, 3, and also by p, base 2 and base 3 when p contains base 0. The line of base 3 has jump 1, so by (3.3) its value is known only up to base 2, the image of jump 0. One corrects the element of S/2 by the one for base 2, so an x' as in the Lean field exists. Bases 2 and 3 are h_1 x_{92,12} and h_0 x_{93,12} by the generator file.

In Lean (`TwoPrimary93.lean`, `Stem93Two.thirteen`, fingerprint `b5e9ce15b510`):

```lean
  thirteen : ∀ b ∈ permanentCycles S.E (93, 13), ∃ k m l : ℕ,
    b - (k • p + m • c + l • f) ∈ boundaries S.E (93, 13)

  detects_c : DetectsAt 13 c (q.hom x)

  detects_f : DetectsAt 13 f (q.hom x')
```

<details><summary>The comment in Lean</summary>

*What is left in filtration $`13`* is spanned by these three classes (table).

</details>

## `rows-102`

The Adams spectral sequence of the sphere at 2 has in stem 102 these 59 classes on its page 2, with these ranks of differentials. Nothing is said about d_r from (103,7) for r >= 5 and from (103,9) for r >= 3: these are the two open lines that can reach the stem. The source leaves the target of base 0 in (102,30) open, with level 9996; it supports a d_4, because both classes of (101,34) are hit by a d_4 and only the two classes left in (102,30) can do this.

- Kind: table
- Used in: `twoPrimary_stableStem_102`, `stableStem_102`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 101, 102 and 103; the open lines are (103,7), base 0, level 9995, and (103,9), base 0, level 9997; for the d_4: (102,30), base 0 and 2, level 9996, and (101,34), base 0 and 1, level 4
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. A small program compared the 59 lines of rows102 with the 59 lines of the file: they are the same. The known differentials out of stem 102 match the hit classes of stem 101, and those out of stem 103 match the hit classes of stem 102, place by place and length by length. The only undetermined lines of stem 103 are (103,7) base 0 (level 9995, open from d_5) and (103,9) base 0 (level 9997, open from d_3), so the exception in card_in is exactly right. The d_4 is forced by the table: (101,34) has the bases 1 and 0 with level 4, so both are hit. A d_2 from (102,32) or a d_3 from (102,31) cannot do it, because these places hold only classes that are hit by a d_2, and nothing below (102,30) is left on E_5. In (102,30) one of three dimensions is hit by a d_2, so E_4 has dimension 2 and d_4 has rank 2 there. This rests on the entry that base 0 of (101,34) is hit; the source records this without a source class. If that entry were wrong, a class of (102,30) would survive and the order would be larger.

In Lean (`TwoPrimary102.lean`, `rows102`, fingerprint `d76551490c2f`):

```lean
def rows102 : List Row :=
  [(6, .permanent), (8, .permanent), (8, .permanent), (8, .supports 2), (9, .supports 2),
    (10, .permanent), (10, .permanent), (10, .supports 2), (11, .supports 2), (12, .permanent),
    (13, .permanent), (13, .permanent), (14, .hit 2), (14, .supports 3), (15, .supports 2),
    (16, .supports 2), (16, .supports 3), (16, .supports 3), (17, .permanent), (17, .supports 3),
    (18, .hit 3), (18, .hit 6), (19, .supports 2), (19, .supports 3), (20, .supports 2),
    (20, .supports 2), (21, .hit 2), (21, .supports 2), (21, .supports 3), (22, .supports 2),
    (23, .supports 2), (23, .supports 2), (24, .hit 2), (24, .hit 4), (24, .supports 2),
    (25, .hit 2), (25, .supports 3), (27, .hit 2), (30, .hit 2), (30, .supports 4),
    (30, .supports 4), (31, .hit 2), (32, .hit 2), (33, .supports 2), (33, .supports 4),
    (34, .supports 2), (35, .hit 4), (35, .supports 2), (36, .hit 4), (36, .supports 2),
    (37, .supports 2), (38, .supports 2), (39, .hit 4), (39, .supports 2), (40, .supports 2),
    (41, .supports 4), (48, .hit 4), (49, .hit 2), (50, .hit 2)]

  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (102, s)) =
    2 ^ rows102.countP (·.1 = s)

  card_out : ∀ r (hr : 2 ≤ r) s, Nat.card (StemSpectralSequence.diff S.E r (102, s)
    (101, s + r)).range = 2 ^ rows102.count (s, .supports r)

  card_in : ∀ r (hr : 2 ≤ r) s, ¬ (s - r = 7 ∧ 5 ≤ r ∨ s - r = 9 ∧ 3 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (103, s - r) (102, s)).range =
      2 ^ rows102.count (s, .hit r)
```

<details><summary>The comment in Lean</summary>

The lines of the stem $`102`.

</details>

## `x103-7`

x_{103,7} is a permanent cycle, by its weight and the table of the cofibre of tau; the other class of (103,7) is hit by a d_2.

- Kind: ours, from tables over C; table
- Used in: `twoPrimary_stableStem_102`, `stableStem_102`
- Source: this atlas, proofs/stem-bounds.md §6 (stem 103); data/ext/motivic-c-large.csv.gz
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (103,7): base 0 of level 9995, base 1 of level 2
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. By an argument of the atlas; the cited files do not contain all of its input. The table leaves only d_5 to (102,12), d_6 to (102,13) and d_10 to (102,17); everything else in stem 102 is gone on the page in question. The lift has weight 55. d_5: a value with class 1 alone supports a d_2; class 2 is killed by tau, so it is zero classically; the sum 1+2 has in the cofibre of tau the image 1+2 (in the basis there), which is a permanent cycle and is not hit (only class 1 is hit), while the lift is permanent there. d_6: only tau^2 times class 0 has weight 55, and it supports a d_2 on (101,15) class 0, which is killed only by tau^3. d_10: in weight 54 there are tau times class 1 and class 2; the first supports a d_2 on tau times (101,19) class 4, which is not zero. The note does not name the sum of the two; it is excluded too, because class 2 is a cycle. The run e112 has the same result: for tau times the class nothing is open before page 11. Weakest input: the machine tables over C and of the cofibre of tau, and the map between them. The file mod-tau-2.json of the repository ends in stem 96, so the table that is needed for stem 103 is not in data/ext; the card should name algnov-180.csv or the tables to stem 112. In Lean the statement for the whole place is right, since base 1 is hit and so is a cycle. If this class were not permanent, one class of filtration 12, 13 or 17 would be hit, the order would be 2^8, and the theorem would be false.

In Lean (`TwoPrimary102.lean`, `Stem102Two.seven`, fingerprint `424afa259db1`):

```lean
  seven : permanentCycles S.E (103, 7) = ⊤
```

<details><summary>The comment in Lean</summary>

*$`x_{103,7}` is a permanent cycle*, and the other class of $`(103, 7)` is hit.

</details>

## `h3-delta1-g2`

h_3 Delta_1 g_2 is a permanent cycle, as a product of two: Delta_1 g_2 in (96,8) is one by an argument of ours.

- Kind: ours, from tables over C and one machine row
- Used in: `twoPrimary_stableStem_102`, `stableStem_102`
- Source: this atlas, proofs/stems-push.md §13
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (103,9): one class, level 9997
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. By an argument of the atlas, with one machine row that has no proof by hand. Base 0 of (96,8) is Delta_1 g_2 and the only class of (103,9) is h_3 times it, so one permanent cycle gives the other. Step 1: A and A+B are excluded because h_2 Delta_1 g_2 is h_0^2 times generator 203 of (99,7), that is base 1 of (99,9), a permanent cycle, while h_2 A is not zero on E_3 and h_2 B = 0. Step 2: h_1 times the lift of B is not zero over C but is hit by a d_2 modulo tau; the table of C eta modulo tau has the d_3 from (97,10) to (96,13) of weight 52 that gives eta i(b) in filtration 13. Steps 3 and 4: in the table of groups modulo tau the class of filtration 8 goes under eta to an element of filtration 9 that eta kills, up to filtration 52, and eta G has filtration 12, as claimed. Step 5: tau times 98.10.1 is itself hit by the d_3 from (99,7), so eta z has filtration at least 11, and tau times 98.11.1 is the only candidate. Step 6: in C eta the image is base 0 of (98,11), level 9000; it is not hit if the row 2528046 (d_4 = 0 on base 3 of (99,7)) is right. I read this row but did not prove it. The weakest inputs are this row and the permanence over C of the class 97.9.1, which the note takes from its engine; the ledger e112, a different run, leaves this class open, and I did not find the entry in the runs that I opened. If the card failed with a d_3 on B, then h_3 B would be hit, the order would be 2^8 and sigma beta would lose its order 4 by this argument, so the theorem would be false.

In Lean (`TwoPrimary102.lean`, `Stem102Two.nine`, fingerprint `d16e190f462c`):

```lean
  nine : permanentCycles S.E (103, 9) = ⊤
```

<details><summary>The comment in Lean</summary>

*$`h_3\Delta_1g_2` is a permanent cycle.*

</details>

## `moore-exact-102`

An element of stem 102 that comes from the top cell of S/2 is killed by 2, and 2 raises the filtration.

- Kind: standard
- Used in: `twoPrimary_stableStem_102`, `stableStem_102`
- Source: this atlas, the long exact sequence of a cofibre sequence; 2 has filtration 1
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The composite of the map to the top cell with 2 is zero in the long exact sequence, and 2 has Adams filtration 1. The map q goes from stem 103 of S/2 to stem 102 of S and raises the filtration by 0. All three statements are standard and the indices are right.

In Lean (`TwoPrimary102.lean`, `Stem102Two.two_q`, fingerprint `1d358c6bfe82`):

```lean
  two_q : ∀ x, 2 • q.hom x = 0

  raises : ∀ s, ∀ x ∈ (filtration finite_S).stage s, 2 • x ∈ (filtration finite_S).stage (s + 1)

  raises_N : ∀ s, ∀ x ∈ (filtration finite_N).stage s, 2 • x ∈ (filtration finite_N).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

Exactness (standard).

</details>

## `lines-102`

In stem 102 in the filtrations 6, 8 and 12 every permanent cycle is, up to classes that are hit, the image of a permanent cycle of S/2 in stem 103 in the same filtration.

- Kind: table
- Used in: `twoPrimary_stableStem_102`, `stableStem_102`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, stem 103: (6,0), (8,0), (8,1), (12,0) go to the bases 0, 1, 2, 0 with level 10000; C2_AdamsE2_ss.csv: all four are of level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The four rows are (6,0) to 0, (8,0) to 1, (8,1) to 2 and (12,0) to 0, all of level 10000, so of jump 0; the four classes of S/2 have level 9000. In (102,8) base 0 supports a d_2, so the permanent cycles are spanned by the bases 1 and 2; in (102,6) and (102,12) there is one class. By linearity every permanent cycle is an image, and the statement in Lean allows classes that are hit as well.

In Lean (`TwoPrimary102.lean`, `Stem102Two.lines`, fingerprint `63640286da9d`):

```lean
  lines : ∀ s ∈ [(6 : ℤ), 8, 12], ∀ b ∈ permanentCycles S.E (102, s + 0),
    ∃ a ∈ permanentCycles M.E (103, s), b - q.page s a ∈ boundaries S.E (102, s + 0)
```

<details><summary>The comment in Lean</summary>

*In the filtrations $`6`, $`8` and $`12` what is left comes from $`S/2`* (table: rows with jump $`0`).

</details>

## `two-beta-95`

Stem 95 has an element beta on h_1 x_{94,8} (95,9) whose double is detected by h_0 x_{95,10} (95,11). If beta has filtration s and 2 beta lies in F^k, some lift of b to Ext(S/2) survives to the page k - s, and there its differential is the image of the class of 2 beta, up to classes that are hit and to elements of lower filtration. The lift is (96,9), base 0. Its d_3 is not zero, so 2 beta is not in F^12; its d_2 is zero, which excludes h_2 x_{92,10} and the sum. The elements of lower filtration can be subtracted because Delta_1 g_2 is a permanent cycle (the card h3-delta1-g2).

- Kind: ours, from table
- Used in: `twoPrimary_stableStem_102`, `stableStem_102`
- Source: this atlas, proofs/stems-push.md §16, step 1; the card h1x94-8 (the class is a permanent cycle)
- Source: Lin, Wang, Xu, Zenodo 14875701, C2_AdamsE2_ss.csv, (96,9), base 0: level 9997, target base 0 of (95,12)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The argument also needs Delta_1 g_2, which the card does not say, and the wording of the general step is misleading. The general step holds in this form: if beta has filtration s and 2 beta is in F^k, k > s, there is a class e in the homotopy of C2 modulo filtration k over beta; if its leading class is a lift of b in filtration s, this lift survives to E_{k-s} and d_{k-s} of it is the image in Ext(C2) of the class of 2 beta, up to classes that are hit. Here s = 9. Since (95,10) has nothing left, k = 11: d_2 of the lift is the image of the class of 2 beta. Both classes of (96,9) of C2 have d_2 = 0, the image of A = h_2 x_{92,10} is base 2 of (95,11) and is not zero, and the image of B is zero, so 2 beta is on B or in F^12; A and A+B are excluded. If 2 beta were in F^12 it would be in F^13, because (95,12) of the sphere is 0, and then a lift would have d_3 = 0. Every lift has d_3 not zero: base 0 goes to base 0 of (95,12), nothing hits this before, and the other class, base 1 = i(h_2 x_{93,8}), has a d_4 and so d_3 = 0. The d_3 can be seen by hand from d_3(x_{94,8}) = h_1 x_{92,10} in (93,11). So the d_3 is not "the image of the class of 2 beta", as the card can be read; it only excludes filtration 12 and more. Elements of lower filtration: a leading class in filtration 5 to 8 has image 0 on the top cell, so it comes from the bottom cell, and it can be subtracted if it lifts to the sphere modulo filtration 13. This holds for ph_6 (open only from d_11), (96,6) and base 1 of (96,8), but for Delta_1 g_2 it needs d_3 = 0, so it uses the card h3-delta1-g2. The Lean field survives even without this: if d_3(Delta_1 g_2) were B, then B would be hit and DetectsAt 11 B only says that 2 beta is in F^12, which is true; then h3_B would fail. The step holds for every beta on b, so also for some beta. It needs that h_1 x_{94,8} is a permanent cycle; the source leaves this open from d_7. The only possible target is (94,16), whose class that is not killed by tau has weight 49, below the weight 50 of the lift, and the argument of section 6 and the ledger e112 exclude it. *Since then:* The general step is now worded with the indices, and the card names what it needs from h3-delta1-g2.

In Lean (`TwoPrimary102.lean`, `Stem102Two.detects_B`, fingerprint `0f3a72e563ff`):

```lean
  detects_B : DetectsAt 11 B (2 • β)
```

<details><summary>The comment in Lean</summary>

*The double of `β` lies on $`h_0x_{95,10}`.*

</details>

## `h0h3x95-10`

The product of h_0 x_{95,10} with h_3 is the class of (102,12), and is not hit. The only sources that the table leaves open are those of the cards x103-7 and h3-delta1-g2.

- Kind: table; ours
- Used in: `twoPrimary_stableStem_102`, `stableStem_102`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Csigma__S0.csv, iC = 2, (95,11), base 1: target base 0, level 9999; S0_AdamsE2_ss.csv, (102,12), base 0: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The row (95,11), base 1, target base 0, level 9999 is a jump by 1, and the relation in Ext gives the same: h_0 h_3 x_{95,10} = h_0^2 g_2 D_2, the one class of (102,12). Level 9000 says that it is permanent, not that nothing hits it. Its only possible sources are d_3 from (103,9) and d_5 from (103,7); the other classes of stem 103 below filtration 11 are permanent, hit or have known differentials. So the card follows from x103-7 and h3-delta1-g2 and from nothing less. Since A is a multiple of h_2, h_3 A = 0, and a detection of 2 beta by A+B would give the same product.

In Lean (`TwoPrimary102.lean`, `Stem102Two.h3_B`, fingerprint `0301f6e91fc9`):

```lean
  h3_B : σ.page 11 B ∉ boundaries S.E (102, 11 + 1)
```

<details><summary>The comment in Lean</summary>

*$`h_0h_3x_{95,10}` is not hit* (table, and the two permanent cycles above).

</details>

## `ten-102`

The permanent cycles of (102,10) are spanned, up to classes that are hit, by h_1 h_3 x_{94,8}, which detects sigma beta, and by a class that detects the image of an element of S/2.

- Kind: table
- Used in: `twoPrimary_stableStem_102`, `stableStem_102`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (102,10): base 1 and 2 of level 9000, base 0 supports a d_2; S0_AdamsE2_basis.csv (base 2 is the product); cofseq_S0__C2__S0.csv, iC = 1, (103,10), base 0: target base 1, level 10000; C2_AdamsE2_ss.csv, (103,10), base 0: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Base 0 of (102,10) supports a d_2, the bases 1 and 2 have level 9000. Base 2 is the monomial h_1 h_3 x_{94,8}, and base 0 of (95,9) is h_1 x_{94,8}; so h_3 times the class of beta is c, in filtration 9 + 1 = 10. Base 0 of (103,10) of C2 is permanent and goes to base 1 with jump 0, so f detects the image of an element x. The coefficients k and l in Lean are natural numbers, which is enough in a space over F_2.

In Lean (`TwoPrimary102.lean`, `Stem102Two.ten`, fingerprint `e285ec2439a8`):

```lean
  ten : ∀ b ∈ permanentCycles S.E (102, 10), ∃ k l : ℕ,
    b - (k • c + l • f) ∈ boundaries S.E (102, 10)

  detects_c : DetectsAt 10 c (σ.hom β)

  detects_f : DetectsAt 10 f (q.hom x)
```

<details><summary>The comment in Lean</summary>

*What is left in filtration $`10`* is spanned by these two classes (table).

</details>

## `gone-105`

In stem 105 nothing is left in the filtrations 14 to 17.

- Kind: table
- Used in: `twoPrimary_stableStem_102`, `stableStem_102`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 105, filtrations 14 to 17: no line has the target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. (105,14) is hit by a d_2; in (105,15) both classes support a differential; in (105,16) one class is hit and two support; in (105,17) base 1 is hit by a d_2, base 2 by a d_4, and base 0 supports a d_3. No line is undetermined. So the groups are trivial from page 5 on, and page 200 in Lean is right. The range 14 <= s < 18 is the one that the proof uses.

In Lean (`TwoPrimary102.lean`, `Stem102Two.gone_105`, fingerprint `cc67376bb9f1`):

```lean
  gone_105 : ∀ s, 14 ≤ s → s < 18 → Nat.card (StemSpectralSequence.group N.E 200 (105, s)) = 1
```

<details><summary>The comment in Lean</summary>

*In the filtrations $`14` to $`17` nothing is left* (table).

</details>

## `nu-17`

An element of stem 102 of filtration exactly 17 has a product with nu of filtration exactly 18: h_2 times the class is h_0^2 P^2 j h_6, which is not hit. One line of the table that can reach this place is open, C_1 in (106,6) from d_12 on; C_1 is a permanent cycle by an argument of ours (the same as in the theorem for the stem 105).

- Kind: table
- Used in: `twoPrimary_stableStem_102`, `stableStem_102`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Cnu__S0.csv, iC = 2, (102,17), base 0: target base 1, level 9999; S0_AdamsE2_ss.csv, (102,17), base 0, and (105,18), base 1: level 9000; (102,17), base 1, supports a d_3; the open line is (106,6), base 0, level 9988
- Source: this atlas, proofs/stem-bounds.md §6 (C_1 is a permanent cycle)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. True, but that the class of (105,18) is not hit does not follow from the cited rows. The quantifier is right. Base 1 of (102,17) and the sum support a d_3, so an element of filtration exactly 17 is on base 0, and nothing is left above, so there is only one such element. The row gives h_2 times base 0 = base 1 of (105,18), jump 1. But level 9000 of (105,18) means permanent, not "not hit". The table has one open line that reaches this place: C_1 in (106,6), base 0, level 9988, open from d_12, and d_12 lands in (105,18). If d_12(C_1) were base 1, the product would have filtration at least 19 and the Lean field would be false. The atlas says in proofs/stem-bounds.md section 6 that C_1 is a permanent cycle; I read this argument but did not check it. There is a second reason, less complete: C_1 has weight 56, and the only class of (105,18) of weight at least 56 that is not killed by tau has a nonzero product with h_1, while base 1 is a multiple of h_0; so a d_12 in this weight could only involve the other class, g^2 Mg. The card should name the open line and the source that closes it. *Since then:* The card now names the open line C_1 and the argument that closes it.

In Lean (`TwoPrimary102.lean`, `Stem102Two.nu_17`, fingerprint `030fecc10c07`):

```lean
  nu_17 : ∀ y ∈ (filtration finite_S).stage 17, y ∉ (filtration finite_S).stage 18 →
    ν.hom y ∉ (filtration finite_N).stage 19
```

<details><summary>The comment in Lean</summary>

*An element on the class in filtration $`17` has a product with $`\nu` in filtration $`18`* (table).

</details>

## `rows-96`

The Adams spectral sequence of the sphere at 2 has in stem 96 these 44 classes on its page 2, with these ranks of differentials. Nothing is said about d_r on (96,5) for r >= 11 and on (96,8) for r >= 3: these are the two open lines of the stem. No line of stem 97 is open.

- Kind: table
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 95, 96 and 97; the open lines are (96,5), base 0, level 9989, and (96,8), base 0, level 9997
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The 44 lines of the stem 96 and the 44 rows in Lean are the same multiset. The lines "hit by d_r" match the lines "supports d_r" of the next stem, for 95/96, 96/97 and 97/98. The only lines of 96 with [NULL] and a level other than 9000 are (96,5) base 0, level 9989 (open from d_11), and (96,8) base 0, level 9997 (open from d_3). Lean leaves out exactly s = 5, r >= 11 and s = 8, r >= 3. In stem 97 every [NULL] line has level 9000, so nothing open enters the stem. Every hit line in 96 names its source, so the pages of card_in are exact.

In Lean (`TwoPrimary96.lean`, `rows96`, fingerprint `fdb58d425f1c`):

```lean
def rows96 : List Row :=
  [(5, .permanent), (6, .permanent), (8, .permanent), (8, .permanent), (9, .hit 2),
    (9, .supports 4), (10, .hit 2), (12, .permanent), (12, .supports 2), (13, .hit 3),
    (13, .permanent), (13, .supports 2), (14, .hit 2), (14, .hit 3), (15, .hit 2),
    (15, .permanent), (16, .permanent), (17, .hit 3), (17, .permanent), (18, .hit 3),
    (18, .supports 4), (20, .supports 2), (21, .hit 2), (21, .supports 2), (22, .supports 3),
    (22, .supports 3), (23, .hit 3), (24, .hit 2), (24, .supports 2), (25, .supports 2),
    (27, .hit 4), (30, .supports 2), (30, .supports 4), (31, .hit 2), (32, .hit 2), (33, .hit 2),
    (33, .supports 4), (36, .hit 4), (38, .hit 3), (39, .supports 2), (40, .supports 2),
    (41, .supports 4), (46, .hit 2), (47, .permanent)]

  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (96, s)) =
    2 ^ rows96.countP (·.1 = s)

  card_out : ∀ r (hr : 2 ≤ r) s, ¬ (s = 5 ∧ 11 ≤ r ∨ s = 8 ∧ 3 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (96, s) (95, s + r)).range =
      2 ^ rows96.count (s, .supports r)

  card_in : ∀ r (hr : 2 ≤ r) s, Nat.card (StemSpectralSequence.diff S.E r (97, s - r)
    (96, s)).range = 2 ^ rows96.count (s, .hit r)
```

<details><summary>The comment in Lean</summary>

The lines of the stem $`96`.

</details>

## `ph6-96`

p h_6 in (96,5) is a permanent cycle.

- Kind: ours, from tables
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: this atlas, proofs/stem-bounds.md §6
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (96,5): one class, level 9989
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. An unrefereed argument; I found no fault. The steps hold on the tables. Ext(C2) in stem 63 has only i(h_6) in filtration at most 2. Ext(C2) in stem 97 begins in filtration 6, so nothing hits i(p h_6), which is base 1 of (96,5) and has level 9000. In stem 95 nothing survives in 8 and 10; (95,9) is excluded by sigma, since h_1 h_3 x_{94,8} in (102,10) is permanent and not hit. The classes in 11 (two), 16 (two) and 19 (one) and the top class (95,48) all have level 0 in iC=2, so they are images from C2. The rest has order at most 2 in the image of J. So the correction y has filtration at least 11, and p h_6 is permanent. The inputs from print are that p detects nu theta_4 and that h_0^2 g_3 detects theta_4 theta_5; the weakest is the second one, with the rows of C2. If the card failed, p h_6 would support d_11 or d_14, the order would be 2^9 and the field five would be false; the theorem would then say nothing.

In Lean (`TwoPrimary96.lean`, `Stem96Two.five`, fingerprint `750617367ced`):

```lean
  five : permanentCycles S.E (96, 5) = ⊤
```

<details><summary>The comment in Lean</summary>

*$`ph_6` is a permanent cycle.*

</details>

## `delta1-g2-96`

Both classes of (96,8) are permanent cycles. For Delta_1 g_2 (base 0) this is an argument of ours that leaves no value for d_3, d_8 and d_11; for the other class (base 1) it is in the table.

- Kind: ours, from tables over C and one machine row; table
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: this atlas, proofs/stems-push.md §13
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (96,8): base 0 of level 9997, base 1 of level 9000
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. An unrefereed argument that rests on one machine row; not proved by hand here. Base 1 of (96,8) has level 9000. For base 0 I checked these steps. A and B are the two free classes of weight 51 in (95,11); h_2 kills B and not A. In the machine table eta is nonzero on both 3090 and 3092, with the same value in (96,13). eta^2 x-hat has no value in the table (3294 has an empty h1target), and eta G is 3409 in (98,12). The image of h_2 x_{95,10} in C-eta has jump 0 and level 9000. The lines (99,7) bases 2 and 3 of C-eta are open only from d_7, so the d_4 is excluded by the row 2528046, which is a naturality row. The possible summand tau times 98.10.1 in step 5 does no harm, because it is eta times an element on h_6 e_0^2 and can be subtracted before one maps to C-eta. Not checked: the diagrams behind the machine rows, the permanence of 97.9.1 over C beyond its survival in the cofibre of tau, and the claims of step 1 on the filtrations 16 to 19. The weakest input is the machine row. If the card failed, the order would be 2^9, no delta would exist, and the theorem would say nothing.

In Lean (`TwoPrimary96.lean`, `Stem96Two.eight`, fingerprint `d3fa3d446fff`):

```lean
  eight : permanentCycles S.E (96, 8) = ⊤
```

<details><summary>The comment in Lean</summary>

*$`\Delta_1g_2` is a permanent cycle*, and so is the other class of filtration $`8`.

</details>

## `moore-exact-96`

An element of stem 96 that comes from the top cell of S/2 is killed by 2; 2 raises the filtration; 2 eta = 0.

- Kind: standard
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: this atlas, the long exact sequence of a cofibre sequence; 2 has filtration 1; the stem 1 is Z/2
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The map from S/2 in stem 97 to the sphere in stem 96 is the map to the top cell; it does not lower the filtration, and its composite with 2 is zero. 2 has filtration 1. 2 eta = 0. The indices are right.

In Lean (`TwoPrimary96.lean`, `Stem96Two.two_q`, fingerprint `e0f37f85d3ad`):

```lean
  two_q : ∀ x, 2 • q.hom x = 0

  raises : ∀ s, ∀ x ∈ (filtration finite_S).stage s, 2 • x ∈ (filtration finite_S).stage (s + 1)

  two_eta : ∀ x, 2 • η.hom x = 0
```

<details><summary>The comment in Lean</summary>

Exactness (standard).

</details>

## `lines-96`

In stem 96 in the filtrations 6, 13, 17 and 47 every permanent cycle is, up to classes that are hit, the image of a permanent cycle of S/2 in stem 97 in the same filtration.

- Kind: table
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, stem 97: (6,0), (13,0), (17,0), (47,0) go to the bases 0, 2, 0, 0 with level 10000; C2_AdamsE2_ss.csv: all four are of level 9000; S0_AdamsE2_ss.csv: one class is left in each of the four filtrations
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The four rows go to the bases 0, 2, 0, 0 with level 10000, and the four sources have level 9000. In (96,13) the permanent cycles are spanned by base 2 and the hit class 1+2; in (96,17) base 1 is hit. So one class is left in each filtration, and the Lean statement modulo boundaries is what the table says. No open differential enters the stem 96, so the targets stay nonzero.

In Lean (`TwoPrimary96.lean`, `Stem96Two.lines`, fingerprint `4f1ac11a35c6`):

```lean
  lines : ∀ s ∈ [(6 : ℤ), 13, 17, 47], ∀ b ∈ permanentCycles S.E (96, s + 0),
    ∃ a ∈ permanentCycles M.E (97, s), b - q.page s a ∈ boundaries S.E (96, s + 0)
```

<details><summary>The comment in Lean</summary>

*In four filtrations what is left comes from $`S/2`* (table: rows with jump $`0`).

</details>

## `sixteen-96`

The class that is left in (96,16) detects the image of an element of S/2. The table does not name the source: the class of (96,16) is reached by a jump of length at most 2, and the classes of S/2 that are still open are those of (97,14), from jump 2 on, and of (97,15), base 0, from jump 1 on.

- Kind: table
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, (97,14), base 0: level 9998, target [NULL], and (97,15), base 0: level 9999, target [NULL]; iC = 2, (96,16), base 0: level 2, [NULL]; C2_AdamsE2_ss.csv, (97,14) and (97,15), base 0: level 9000; S0_AdamsE2_ss.csv, (96,16): level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The Lean statement holds; one sentence of the card says more than the table. The line (97,14), level 9998, target [NULL] means "open from jump 2 on", not "has a jump of length 2". The row 2023482 behind it says only that jump 1 is zero. The line (97,15), base 0, level 9999, target [NULL] is open from jump 1 on and can hit (96,16) too. For (96,16) the level 2 is a bound: jumps of 3 and more are excluded (row 2586072). So the table does not say which of (97,14) and (97,15) is the source. The Lean statement does not need it. The class (96,16) is recorded as hit by the map to the top cell, so some element of S/2 goes to filtration exactly 16. Exactness gives the same: with delta as in four-delta-96, 4 delta lies on (96,16), and 8 delta = 0 because the classes in 17 and 47 are not divisible by 2. So w exists. The card should name both possible sources and call the jumps "at most 2". *Since then:* The card now says what the lines leave open, with both possible sources.

In Lean (`TwoPrimary96.lean`, `Stem96Two.w_mem`, fingerprint `635af9f27968`):

```lean
  w_mem : q.hom w ∈ (filtration finite_S).stage 16

  w_not_mem : q.hom w ∉ (filtration finite_S).stage 17
```

<details><summary>The comment in Lean</summary>

*Its image lies on the class in filtration $`16`* (table: a row with jump $`2`).

</details>

## `four-delta-96`

There is an element delta on Delta_1 g_2, and four times any element of the form delta + y, with y of filtration at least 9, is not zero and has filtration at most 16. In the cofibre of tau, stem 96 and weight 50, every element over the image of delta has a fourfold that is detected in filtration at most 16; in this weight the sphere has no class killed by a power of tau in the filtrations 9 to 16, so the statement goes over to the classical sphere.

- Kind: ours, from computed tables over C
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: this atlas, proofs/stems-push.md §17, step 1
- Source: Isaksen, Wang, Xu, Zenodo 6987227, algNovikov-machine.csv and algNovikov-Einfty.csv, stem 96, weight 50
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Line 3194 (96,8) has h0target v2^10 v3[4-2] + a term in filtration 40; line 3222 (96,15) has h0target line 3225 (96,16). The table of the last page has the same: "x96,8" with a hidden 2-extension to D^2 M h2 in 15, then D^2 M h0 h2 in 16. The other classes of weight 50 (lines 3191, 3193, 3225, 3231) have no 2-extension, so every element over the image has a fourfold in filtration exactly 16. Transfer, for every y in F^9: in weight at most 49 the cofibre of tau has in stem 96 only P^11 c0, of weight 49. So delta + y minus an element j of the image of J, with 2j = 0, lifts to D of weight 50. On E_2 weight 50 has no class killed by a power of tau in the filtrations 9 to 16. The classes that are hit there have sources of weight at least 50 ((97,7), (97,8), (97,10), (97,11), (97,12), (97,13)), so they die in weight 50 already, and no tau-torsion arises later. D is therefore detected in (96,8) and maps to an element over x96,8. 4D has filtration at most 16, is not killed by a power of tau, and its class stays nonzero classically. As 4j = 0, four times (delta + y) is not in F^17. Elements y on 17 have weight 50 and are covered; the image of J is covered by j. The Lean statement is exactly this. The lift does not need the permanence of Delta_1 g_2 over C separately; the classical delta is enough. The value of 2 on the cofibre of tau is machine data; I did not compute it again.

In Lean (`TwoPrimary96.lean`, `Stem96Two.four_delta`, fingerprint `f689a61dca87`):

```lean
  four_delta : ∀ y ∈ (filtration finite_S).stage 9,
    2 • 2 • (δ + y) ∉ (filtration finite_S).stage 17

  detects_d : DetectsAt 8 d δ
```

<details><summary>The comment in Lean</summary>

*No element on $`\Delta_1g_2` is killed by $`4`*, and four times the element has filtration at most $`16` (from the cofibre of $`\tau`).

</details>

## `h1Dh1h3h6-96`

The other class of (96,8), h_1 Delta h_1 h_3 h_6, is not hit, detects the image of an element of S/2, and spans with Delta_1 g_2 all that there is in (96,8).

- Kind: table
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (96,8): two classes, base 1 of level 9000; cofseq_S0__C2__S0.csv, iC = 1, (97,8), base 0: target base 1, level 10000; C2_AdamsE2_ss.csv, (97,8), base 0: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Base 1 is the monomial h_1 times generator 28 times h_6, that is h_1 Delta h_1 h_3 h_6, of level 9000. The row (97,8), base 0, goes to base 1 with level 10000, and its source has level 9000. No class of (96,8) is hit. (96,8) has dimension 2, so d and f span it, also if d is Delta_1 g_2 plus f.

In Lean (`TwoPrimary96.lean`, `Stem96Two.detects_f`, fingerprint `e357b530e51a`):

```lean
  detects_f : DetectsAt 8 f (q.hom v)

  f_not_mem : f ∉ boundaries S.E (96, 8)

  span : ∀ b ∈ permanentCycles S.E (96, 8), ∃ k l : ℕ, b - (k • d + l • f) ∈ boundaries S.E (96, 8)
```

<details><summary>The comment in Lean</summary>

It detects the image of `v` (table: a row with jump $`0`).

</details>

## `two-twelve-96`

Twice an element of stem 96 of filtration exactly 12 has filtration exactly 13: h_0 times the class is the class of (96,13), which is not hit.

- Kind: table
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2, (96,12), base 0,1: target base 2, level 9999; S0_AdamsE2_ss.csv, (96,13), base 2: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The permanent class of (96,12) is base 0+1; base 1 alone supports a d_2, and nothing there is hit. The row has target base 2 and level 9999, a jump of 1. The hit part of (96,13) is the class 1+2, so base 2 is not hit. The statement holds for every z of filtration exactly 12.

In Lean (`TwoPrimary96.lean`, `Stem96Two.two_twelve`, fingerprint `08e2d77cd32e`):

```lean
  two_twelve : ∀ z ∈ (filtration finite_S).stage 12, z ∉ (filtration finite_S).stage 13 →
    2 • z ∉ (filtration finite_S).stage 14
```

<details><summary>The comment in Lean</summary>

*The double of an element of filtration $`12` has filtration $`13`* (table: a row with jump $`1`).

</details>

## `eta-twelve-96`

An element of stem 96 of filtration exactly 12 has a product with eta of filtration exactly 13: h_1 times the class is a class of (97,13) that is not hit.

- Kind: table
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Ceta__S0.csv, iC = 2, (96,12), base 0,1: target base 0, level 9999; S0_AdamsE2_ss.csv, (97,13), base 0: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The target is base 0 of (97,13), h_1 times generator 212, of level 9000. Only base 2 is hit there, and no line of stem 98 up to filtration 17 is open, so the target is not hit later. The jump is 1, as in Lean.

In Lean (`TwoPrimary96.lean`, `Stem96Two.eta_twelve`, fingerprint `ff37ff7f942a`):

```lean
  eta_twelve : ∀ z ∈ (filtration finite_S).stage 12, z ∉ (filtration finite_S).stage 13 →
    η.hom z ∉ (filtration finite_T).stage 14
```

<details><summary>The comment in Lean</summary>

*The product of an element of filtration $`12` with $`\eta` has filtration $`13`* (table: a row with jump $`1`).

</details>

## `two-x-96`

There is an element x on p h_6, which is not hit, and its double is detected by h_0 p h_6 in (96,6), which is not hit either.

- Kind: table
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_basis.csv: the monomial of (96,6) is h_0 times that of (96,5); S0_AdamsE2_ss.csv, (96,6), base 0: level 9000; no differential reaches (96,5)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The monomials are 26,1,69,1 (p h_6) and 0,1,26,1,69,1 (h_0 p h_6). (96,6) has level 9000. Stem 97 begins in filtration 7, so nothing hits either class. With ph6-96 an x exists, and 2x is not in F^7 for every such x.

In Lean (`TwoPrimary96.lean`, `Stem96Two.two_x`, fingerprint `05de4071a2cb`):

```lean
  two_x : 2 • x ∉ (filtration finite_S).stage 7

  x_mem : x ∈ (filtration finite_S).stage 5

  x_not_mem : x ∉ (filtration finite_S).stage 6
```

<details><summary>The comment in Lean</summary>

*Its double lies on $`h_0ph_6`* (table: a product in Ext that is not hit).

</details>

## `two-x-eta-96`

The element x can be chosen so that 2x = eta alpha + (terms of filtration at least 12), where alpha in stem 95 lies in the bracket of kappa_1, 2 and theta_5 and is detected by h_6 d_1. Over C in weight 50 one chooses x with 2x = 0 in the cofibre of tau; then 2x is tau times an element of weight 51, where nothing is left in filtration 8.

- Kind: ours, from tables over C and print
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: this atlas, proofs/stems-push.md §17, step 4
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 5, the entry h_6 d_1
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Lift x, up to the image of J, to X of weight 50. Line 3191 (p h_6) has no 2-extension. If i(X) contains the image of delta or the class in 15, subtract delta or 2 delta; this does not change the class of x. So 2i(X) = 0 and 2X = tau X' with X' of weight 51. In weight 51 the first class is h_1 h_6 d_1 in (96,6), and h_0 p h_6 is tau times it, so X' is on it. Then X' - eta alpha lies in filtration at least 7. In weight 51 Ext is zero in (96,7) and (96,8), since both classes of (96,8) have weight 50. So 2x - eta alpha is in F^9, which is F^12 classically. In weight 51 the class of (96,10) survives and is killed by tau; the card does not say so, but it does no harm. a = eta alpha has 2a = 0. The same x has filtration exactly 5 and 2x not in F^7, so all the fields for x hold for one x.

In Lean (`TwoPrimary96.lean`, `Stem96Two.two_x_sub`, fingerprint `4c29ae0550e0`):

```lean
  two_x_sub : 2 • x - a ∈ (filtration finite_S).stage 12

  two_a : 2 • a = 0
```

<details><summary>The comment in Lean</summary>

*The double of `x` is `a`, up to filtration $`12`.*

</details>

## `eta-eta-alpha-96`

For this alpha, eta squared times alpha has filtration at least 14: eta alpha is the bracket of eta, kappa_1 and 2 times theta_5, so it lies in the stem 34 times theta_5, and eta times these products has filtration at least 14: the generators of the stem 34 on the classes of filtration 3, 4 and 6 can be chosen with eta-multiple 0. The bracket is defined only classically, because eta kappa_1 is not 0 over C.

- Kind: ours, from table and print
- Used in: `twoPrimary_stableStem_96`, `stableStem_96`
- Source: this atlas, proofs/stems-push.md §17, step 4
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Ctheta5__S0.csv, iC = 2, stems 34 and 35; cofseq_S0__Ceta__S0.csv, iC = 2, stem 34, filtrations 3, 4 and 6: level 0
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. It holds in a stronger form. The bracket of eta, kappa_1, 2 needs eta kappa_1 = 0. Over C eta kappa_1 is not zero, but tau eta kappa_1 is (used in the proof of Lemma 7.36), so it is defined classically. Then eta alpha = beta theta_5 with beta in stem 34, of filtration at least 3. The table of C-eta gives elements on (34,3), (34,4) and (34,6) that eta kills. So eta beta lies in F^9 of stem 35, that is on (35,9) and the image of J. The rows (35,9), (35,17), (35,18), (35,19) of the cofibre of theta_5 have level 0, so theta_5 kills all of it. So eta a = 0 for the theta_5 of the table, and for another theta_5 of order 2 the change lies in F^14. The rows (34,6) and (34,8) alone, open from jump 7 and 5, would give only F^13 before the product with eta, and (35,5), open from jump 7, only F^12. So the argument needs the rows of C-eta as well; the card should cite them. *Since then:* The rows of the cofibre of eta are now cited.

In Lean (`TwoPrimary96.lean`, `Stem96Two.eta_a`, fingerprint `01b7f8dee46a`):

```lean
  eta_a : η.hom a ∈ (filtration finite_T).stage 14
```

<details><summary>The comment in Lean</summary>

*The product of `a` with $`\eta` has filtration $`14`.*

</details>

## `rows-86`

The Adams spectral sequence of the sphere at 2 has in stem 86 these 45 classes on its page 2, with these ranks of differentials. The table leaves three lines of stem 87 open, and nothing is said here about their differentials: d_r from (87,5) for r >= 11, from (87,7) for r >= 7 and from (87,10) for r >= 4. The source leaves the target of base 0 in (86,22) open, with level 9996; it supports a d_4, because both classes of (85,26) are hit by a d_4 and only the two classes left in (86,22) can do this. The class of (86,16) that the table calls permanent is written as hit by a d_6: this is the card d6-Dh1H1.

- Kind: table
- Used in: `twoPrimary_stableStem_86`, `stableStem_86`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 85, 86 and 87; the open lines are (87,5), (87,7) and (87,10), base 0 each, levels 9989, 9993 and 9996; for the d_4: (86,22), base 0 and 2, level 9996, and (85,26), base 0 and 1, level 4
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The list agrees with the table as a multiset with one difference, which the card states: (86,16) base 0 has level 9000 in the table and is written as hit by a d_6. The three open lines of stem 87 with a level above page 2 are the only ones, with levels 9989, 9993 and 9996, and the condition in card_in cuts out exactly these: r >= 11, 7, 4. For smaller r the field says that these three classes have no differential, and the levels say the same. The d_4 from (86,22) follows: both classes of (85,26) are hit by a d_4, one class of (86,22) is hit by a d_2, so the other two must have independent d_4. The list is a mix of table and print, because of the line (16, hit 6); the card says so.

In Lean (`TwoPrimary86.lean`, `rows86`, fingerprint `3ad95cd27424`):

```lean
def rows86 : List Row :=
  [(4, .supports 4), (5, .permanent), (6, .permanent), (6, .permanent), (7, .permanent),
    (7, .permanent), (8, .supports 2), (9, .supports 2), (10, .permanent), (10, .supports 5),
    (11, .permanent), (11, .supports 5), (12, .permanent), (12, .supports 3), (13, .permanent),
    (14, .permanent), (14, .supports 2), (15, .supports 2), (16, .hit 3), (16, .hit 6),
    (16, .supports 2), (17, .hit 2), (17, .supports 3), (19, .hit 2), (22, .hit 2),
    (22, .supports 4), (22, .supports 4), (23, .hit 2), (24, .hit 2), (25, .supports 2),
    (25, .supports 4), (26, .supports 2), (27, .hit 4), (27, .supports 2), (28, .hit 4),
    (28, .supports 2), (29, .supports 2), (30, .supports 2), (31, .hit 4), (31, .supports 2),
    (32, .supports 2), (33, .supports 4), (40, .hit 4), (41, .hit 2), (42, .hit 2)]

  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (86, s)) =
    2 ^ rows86.countP (·.1 = s)

  card_out : ∀ r (hr : 2 ≤ r) s,
    Nat.card (StemSpectralSequence.diff S.E r (86, s) (85, s + r)).range =
      2 ^ rows86.count (s, .supports r)

  card_in : ∀ r (hr : 2 ≤ r) s,
    ¬ (s - r = 5 ∧ 11 ≤ r ∨ s - r = 7 ∧ 7 ≤ r ∨ s - r = 10 ∧ 4 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (87, s - r) (86, s)).range =
      2 ^ rows86.count (s, .hit r)
```

<details><summary>The comment in Lean</summary>

The lines of the stem $`86`.

</details>

## `h1h1c3`

h_1^2 c_3 in (87,5) is a permanent cycle.

- Kind: print
- Used in: `twoPrimary_stableStem_86`, `stableStem_86`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 5 (permanent cycles), line (87,5,46), with the bracket of Lemma 6.31
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (87,5): one class, level 9989
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. But a better place in print exists than the ones the card names. Table 5 is the list of permanent cycles, and it lists h_1^2 c_3 outright, because it detects the Toda bracket <tau{h_0Q_3+h_0n_1}, nu_4, eta>. This is stronger than "no line in the tables of the differentials" and does not use Lemma 5.78. The card should cite Table 5. After tau is set to 1 the class is permanent for the classical sphere, and (87,5) has only this class, so the Lean statement (all of (87,5) is permanent) follows. The only differential from (87,5) with r >= 11 that has a target left is d_11 into (86,16). The table of Lin, Wang and Xu leaves it open. *Since then:* The card now cites Table 5.

In Lean (`TwoPrimary86.lean`, `Stem86Two.five`, fingerprint `e1febd484a9d`):

```lean
  five : permanentCycles S.E (87, 5) = ⊤
```

<details><summary>The comment in Lean</summary>

*$`h_1^2c_3` is a permanent cycle* (print).

</details>

## `x87-7`

x_{87,7} is a permanent cycle: its d_4 and its d_7 are zero, and no other differential is left. A d_9 onto (86,16) has no target, because the d_6 of the card d6-Dh1H1 has already hit it.

- Kind: print
- Used in: `twoPrimary_stableStem_86`, `stableStem_86`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.52 (d_4) and Lemma 5.77 (d_7)
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (87,7): one class, level 9993
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The words "no other differential is left" use Lemma 5.78 or Theorem 5.68. In print are d_3 = 0, d_4 = 0 and d_7 = 0 in weight 45, and by inverting tau they hold classically. For r >= 7 the table leaves two targets: d_7 into (86,14) and d_9 into (86,16). The other classes of stem 86 are gone before. The card does not mention the d_9. It is zero because the class in (86,16) is already hit by the d_6 of Lemma 5.78, or because Theorem 5.68 says that the differentials that are not listed are zero. So the field `seven` is not independent of the field `ten`. Table 15 has a hidden 2 extension on x_{87,7}, so the authors do treat it as a class that survives. Lin, Wang and Xu leave everything from d_7 on open. *Since then:* The d_9 is now named in the claim.

In Lean (`TwoPrimary86.lean`, `Stem86Two.seven`, fingerprint `f6a5bfbf2ddf`):

```lean
  seven : permanentCycles S.E (87, 7) = ⊤
```

<details><summary>The comment in Lean</summary>

*$`x_{87,7}` is a permanent cycle* (print).

</details>

## `d6-Dh1H1`

Delta h_1 H_1 in (87,10) has d_4 = 0, no d_5, and a d_6 that is not zero and hits the one class of (86,16) that is left.

- Kind: print
- Used in: `twoPrimary_stableStem_86`, `stableStem_86`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.53 (d_4) and Lemma 5.78 (d_6)
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (87,10): one class, level 9996; (86,16), base 0: level 9000, so the table does not know this differential
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. As a report of the print; the proof of Lemma 5.78 leaves a condition undiscussed. The paper says d_4(tau Delta h_1H_1) = 0 and d_6(tau Delta h_1H_1) = tau M Delta h_0^2e_0, in weight 45. There is no lemma on d_5, but its target (86,15) has one class, and it supports a d_2, so d_5 = 0. For r >= 7 the class is gone. So all r >= 4 are covered, and the Lean field says the right thing for each of them (rank 1 for r = 6, rank 0 otherwise). The target is the class of base 0 in (86,16), because the two others are gone after d_2 and d_3. The proof assumes that the class survives, forms a Toda bracket and uses Moss's theorem to put it in filtration at least 12, where nothing fits. Theorem 2.16 asks that there are no crossing differentials, and the proof does not say a word on this. It does treat the case that the double of the element is not zero. Lin, Wang and Xu have level 9996 for the source and 9000 for the target, so they neither confirm nor contradict it.

In Lean (`TwoPrimary86.lean`, `Stem86Two.ten`, fingerprint `ddccd6bdc342`):

```lean
  ten : ∀ r (hr : 2 ≤ r) s, s - r = 10 → 4 ≤ r →
    Nat.card (StemSpectralSequence.diff S.E r (87, s - r) (86, s)).range =
      2 ^ rows86.count (s, .hit r)
```

<details><summary>The comment in Lean</summary>

*$`\Delta h_1H_1` supports a $`d_6`, onto the one class of $`(86, 16)` that is left, and no other differential* (print).

</details>

## `moore-exact-86`

An element of stem 86 that comes from the top cell of S/2 is killed by 2.

- Kind: standard
- Used in: `twoPrimary_stableStem_86`, `stableStem_86`
- Source: this atlas, the long exact sequence of a cofibre sequence
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The map from S/2 to the top cell followed by 2 is zero, so 2 kills every element that comes from the top cell. The stem 87 of S/2 goes to the stem 86 of S and the filtration does not go down, so the shift 0 is right. The rule `detects` is the usual naturality, and the class 0 is allowed as a detecting class, so there is no hidden condition.

In Lean (`TwoPrimary86.lean`, `Stem86Two.two_q`, fingerprint `de6365f5bb29`):

```lean
  two_q : ∀ x, 2 • q.hom x = 0
```

<details><summary>The comment in Lean</summary>

Exactness (standard).

</details>

## `lines-86`

In stem 86 in each of the filtrations 5, 6, 10, 13 and 14 there is a class that is not hit and that is the image of a permanent cycle of S/2 in stem 87 in the same filtration. For the filtration 14 the table is not enough: that its class is not hit from (87,7) or (87,10) are the Lemmas 5.77 and 5.53 of the source of these two cards.

- Kind: table
- Used in: `twoPrimary_stableStem_86`, `stableStem_86`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, stem 87: (5,0), (6,0), (10,0), (13,0), (14,0) go to the bases 0, 1, 0, 0, 1 with level 10000; C2_AdamsE2_ss.csv: all five are of level 9000; S0_AdamsE2_ss.csv: the five targets are of level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Filtration 14 also needs the print on x_{87,7} and Delta h_1H_1. All five lines have level 10000 and the targets that the card names; all five sources and targets have level 9000. An open line of stem 87 can only reach filtration 16 (from (87,5)), 14 and 16 (from (87,7)) and 14 and 16 (from (87,10)). So the targets in 5, 6, 10 and 13 are safe. The target h_1 Delta^2x in (86,14) could be hit by d_7(x_{87,7}) or d_4(Delta h_1H_1) as far as the table knows. That it is not hit is Lemmas 5.53 and 5.77 of the paper, that is a part of the fields `seven` and `ten`. So the source of this one line is not the table alone, and the card should say it. Three of the five have a second reason: h_4h_6c_0 by Lemma 7.47, and Ph_1h_6d_0 and h_1 Delta^2x because they are h_1 times permanent classes, and 2 eta = 0. *Since then:* The claim now names the two lemmas.

In Lean (`TwoPrimary86.lean`, `Stem86Two.lines`, fingerprint `5f70601757fa`):

```lean
  lines : ∀ s ∈ [(5 : ℤ), 6, 10, 13, 14], ∃ a ∈ permanentCycles M.E (87, s),
    q.page s a ∉ boundaries S.E (86, s + 0)
```

<details><summary>The comment in Lean</summary>

*In five filtrations there is a class that comes from $`S/2` and is not hit* (table: rows with jump $`0`).

</details>

## `alpha-86`

There is an element of order 2 in stem 86 of filtration exactly 7, detected by h_1 x_{85,6} or by h_1 x_{85,6} + h_0 h_2 h_6 g. This is the extension that Isaksen, Wang and Xu leave open.

- Kind: ours, from print and tables over C
- Used in: `twoPrimary_stableStem_86`, `stableStem_86`
- Source: this atlas, proofs/stems-push.md §10
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 17, the line (86,7,45), and Theorem 7.14
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. No error found, but it is an unrefereed argument that rests on Lemma 5.78 and on inputs I checked only in part. The paper leaves this extension open, with two possible targets: h_1 Delta^2x (filtration 14) and Ph_1h_6d_0 (filtration 10). I went through the five steps and found no error. Step 1: in the machine table the classes of stem 86, weight 45, in the cofibre of tau that are left from filtration 7 on are h_1 times classes of stem 85, so the computed input holds for leading terms. The juggling is right up to sign. Step 2: my list of classes in stem 84 in the filtrations 11 to 17 is the same as in the text; for 18 and more I only saw that the classical classes die, and did not check the tau-torsion classes. The table of the cofibre of eta has a permanent class over the class of rho, which supports eta rho = 0. I did not check the products with nu that exclude two targets. Step 3: the two low classes survive in the cofibre of eta by the table; the filtration at least 9 needs a relation between products that I found plausible but did not compute. Step 4 needs that nothing is left in stem 86 from filtration 15 on, and exactly there Lemma 5.78 is used. Step 5 is right if h_1^2f_2 in weight 46 is either a product with eta or does not survive; this follows from the two cases of Theorem 5.68(1). The correction k delta has k even, so it lies in filtration 7 and changes the class only by h_0h_2h_6g. So the element has filtration exactly 7 and the Lean fields follow. A remark: in the table of S/2 the class over h_0h_2h_6g in (87,7) has a d_3 that is not zero, and the class over h_1x_{85,6} lives to page 9. If that table is right, an element of order 2 can lie only on h_1x_{85,6} itself and not on the sum. The same table gives a d_9 on the class over h_1x_{85,6} with value (h_1x_{84,15})[1] + jB_4, where jB_4 is the target of Lemma 5.78. The card needs this value to be zero on page 9. Lemma 5.78 kills one part; the other part must be hit too, and the candidate is the class (gx_{66,7})[1] in (87,11), whose differentials are open from page 4 on. So the tables fit the claim but do not prove it. The weakest input is Lemma 5.78.

In Lean (`TwoPrimary86.lean`, `Stem86Two.two_alpha`, fingerprint `2d83544b7704`):

```lean
  two_alpha : 2 • α = 0

  alpha_mem : α ∈ (filtration finite_S).stage 7

  alpha_not_mem : α ∉ (filtration finite_S).stage 8
```

<details><summary>The comment in Lean</summary>

*It has order $`2`.* This decides between the two groups.

</details>

## `delta-86`

There is an element delta on h_2 h_6 g with 2 delta detected by h_0 h_2 h_6 g in filtration 7 and 4 delta detected by P h_1 h_6 d_0 in filtration 10. The table has this in two rows, for two elements; one element does both, because nothing is left in the filtrations 8 and 9.

- Kind: table
- Used in: `twoPrimary_stableStem_86`, `stableStem_86`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (86,6), base 0: target base 1, level 9999; (86,7), base 1: target base 0, level 9997; S0_AdamsE2_ss.csv, (86,7), base 1, and (86,10), base 0: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The step from two rows to one element is short but must be made. The rows are as the card says, with jump 1 and jump 3. The first is only the product with h_0; the second is also a hidden extension in Table 15 of the paper. The rows speak of two elements: delta on h_2h_6g with 2 delta on h_0h_2h_6g, and y on h_0h_2h_6g with 2y on Ph_1h_6d_0. The elements 2 delta and y are on the same class, so they differ by an element of filtration at least 8. Nothing is left in 8 and 9, so this element has filtration at least 10, and its double has filtration at least 11. So 4 delta and 2y agree modulo filtration 11, and one delta does both. The targets in the filtrations 7 and 10 cannot be hit by the open lines of stem 87. *Since then:* The step from two rows to one element is now in the claim.

In Lean (`TwoPrimary86.lean`, `Stem86Two.two_delta_not_mem`, fingerprint `ecaa6a545fb0`):

```lean
  two_delta_not_mem : 2 • δ ∉ (filtration finite_S).stage 8

  two_delta : 2 • δ ∈ (filtration finite_S).stage 7

  four_delta : 2 • 2 • δ ∈ (filtration finite_S).stage 10

  four_delta_not_mem : 2 • 2 • δ ∉ (filtration finite_S).stage 11
```

<details><summary>The comment in Lean</summary>

*The double lies on $`h_0h_2h_6g`* (table: a row with jump $`1`).

</details>

## `eps-86`

There is an element epsilon on h_0^3 h_6 i in filtration 11 with 2 epsilon detected in filtration 12 and 4 epsilon in filtration 13.

- Kind: table
- Used in: `twoPrimary_stableStem_86`, `stableStem_86`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (86,11), base 1: target base 1, level 9999; (86,12), base 1: target base 0, level 9999; S0_AdamsE2_ss.csv, (86,12), base 1, and (86,13), base 0: level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Both rows have jump 1 and are products with h_0: h_0^3h_6i, h_0^4h_6i and h_0^5h_6i in the filtrations 11, 12 and 13. Here every element on the first class works, because h_0^2 times this class detects 4 epsilon and is not hit. So the question of one element for two rows does not come up. The open lines of stem 87 reach only the filtrations 14 and 16, so 12 and 13 are safe.

In Lean (`TwoPrimary86.lean`, `Stem86Two.two_eps_not_mem`, fingerprint `013930c14a98`):

```lean
  two_eps_not_mem : 2 • ε ∉ (filtration finite_S).stage 13

  two_eps : 2 • ε ∈ (filtration finite_S).stage 12

  four_eps : 2 • 2 • ε ∈ (filtration finite_S).stage 13

  four_eps_not_mem : 2 • 2 • ε ∉ (filtration finite_S).stage 14
```

<details><summary>The comment in Lean</summary>

*The double lies on $`h_0^4h_6i`* (table: a row with jump $`1`).

</details>

## `exponent-86`

Every element of the 2-primary stem 86 is killed by 8: both groups that Isaksen, Wang and Xu leave possible have exponent 8.

- Kind: print
- Used in: `twoPrimary_stableStem_86`, `stableStem_86`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 1, stem 86; Corollary 1.3
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Rests on Lemma 5.78 and is not independent of the order. The row for 86 says 2^4.8^2 or 2^2.4.8^2 for the v_1-torsion at 2, 3.5 for the odd primes, and nothing for the v_1-periodic part. So the 2-primary stem is one of these two groups, nothing is missing from the row, and both groups have exponent 8 and order 2^10. The order 2^10 needs that the class in (86,16) is hit, so the row rests on Lemma 5.78. It rests on Lemmas 5.53 and 5.77 too, because without them the class in filtration 14 could be hit. The Lean field speaks of all elements of the 2-primary group, as the row does. The paper does not state "8 kills the stem" as a separate result.

In Lean (`TwoPrimary86.lean`, `Stem86Two.eight`, fingerprint `79fb58729889`):

```lean
  eight : ∀ x : S.Group, 2 • 2 • 2 • x = 0
```

<details><summary>The comment in Lean</summary>

*$`8\pi = 0`* (print: both groups that are possible have this property).

</details>

## `odd-parts`

The odd parts of five stable stems: Z/3 + Z/5 in the stem 86, Z/9 + Z/5 + Z/7 in the stem 93, (Z/3)^2 in the stem 94, nothing in the stem 96, (Z/3)^2 in the stem 102. Nothing at other odd primes. The image of J has odd torsion only in the stems 4k - 1, so in none of these five.

- Kind: print
- Used in: `stableStem_86`, `stableStem_93`, `stableStem_94`, `stableStem_96`, `stableStem_102`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 1.1.13 (image of J) and Theorem 1.1.14 (cokernel, in dimensions up to 3pq - 6), p. 5
- Source: Ravenel, Complex cobordism, 2nd ed., Table A3.4 (p. 369), stems 86, 93, 94, 96 and 102; Table A3.5 (p. 370)
- Source: Isaksen, Wang, Xu, Stable homotopy groups of spheres (PNAS 2020), arXiv v1, Theorem 2.1 and Table 1, row 86 (p. 5)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. All five odd parts agree with what the Lean theorems assume. At 3, Table A3.4 says all elements have order 3 unless otherwise indicated, and it excludes im J. Stem 86 has only beta_{6/2}, so Z/3. Stem 93 has only x93 = <alpha1, alpha1, beta_{6/2}> with 3 x93 = alpha1 beta6, so the group of order 9 is cyclic, Z/9. Stem 94 has alpha1 beta1 gamma2 and beta1^2 beta5, both of order 3, so (Z/3)^2. Stem 96 has no row. Stem 102 has beta1^2 beta_{6/3} and beta1 x92, so (Z/3)^2. At 5, Table A3.5 has beta2 in stem 86 and alpha1 beta2 in stem 93, and nothing in stems 94, 96 or 102. Theorem 1.1.14 gives both order 5, and its range 3pq-6 = 114 covers all five stems. At 7 (q = 12, range up to 246) the classes are in stems 82, 93 (alpha1 beta1), 164 and higher, so only stem 93 gets Z/7. For p from 11 on, the first class of coker J is beta1 in stem pq-2, which is at least 218, and the range 3pq-6 covers 102. By Theorem 1.1.13, im J has odd torsion only in stems 4k-1, and none of 86, 93, 94, 96, 102 has this form. So the totals are Z/3 x Z/5, Z/9 x Z/5 x Z/7, Z/3 x Z/3, nothing, and Z/3 x Z/3. Row 86 of Isaksen-Wang-Xu independently prints 3.5 at odd primes and 0 in the v1-periodic column. Their table stops at stem 90, so for stems 93 to 102 the 3-part rests on Ravenel's table alone. Theorem 1.1.14 at p = 3 only reaches stem 30, so it does not help there. I did not check the proofs or computations behind the tables. *Since then:* On 2026-12-28 the field that the stem is finite was removed from the structure; what is needed of it is a theorem now. The rest of the statement is unchanged.

In Lean (`WholeStems.lean`, `HasOddPart.odd`, fingerprint `c2001dfdd52c`):

```lean
  odd : Nonempty (oddPart G ≃+ O)
```

<details><summary>The comment in Lean</summary>

The odd part is $`O`.

</details>

## `rows-101`

The Adams spectral sequence of the sphere at 2 has in stem 101 these 61 classes on its page 2, with these ranks of differentials. The table leaves one line of the stem open, (101,7), base 0, from d_9 on, and nothing is said here about its differentials; it is written as permanent, which is the card x101-7. The table has two classes in (101,34) that are hit by a d_4 and names the source of one; two classes of (102,30) support a d_4, and the target of one is not named. Both are written as d_4.

- Kind: table
- Used in: `twoPrimary_stableStem_101`, `twoPrimary_stableStem_101_whole`, `stableStem_101`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 100, 101 and 102; the open line is (101,7), base 0, level 9991; for the d_4: (101,34), bases 0 and 1, level 4, and (102,30), bases 0 and 2, level 9996
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. One line is not the table's: (101,7), base 0, as the card says. The table and the list both have 61 lines, and the number of classes agrees with the basis file in every filtration. They differ in one line only: (101,7), base 0, is level 9991 in the table and permanent in the list. All sources and targets between the stems 102 and 101 and between 101 and 100 match in length, except this open d_9. The two d_4 onto (101,34) are right. (102,30) has three classes; the sum of the bases 1 and 2 is hit by a d_2, so two are left on page 4. Base 2 goes to base 1 of (101,34). For base 0 the table refutes the values 0 and base 1 (rows 153439 and 153440), so its value is base 0 or the sum of both, and this is why the target is [NULL]. In both cases the rank of the d_4 is 2. No other line of stem 102 is open.

In Lean (`TwoPrimary101.lean`, `rows101`, fingerprint `3e997ed904d9`):

```lean
def rows101 : List Row :=
  [(5, .supports 3), (7, .permanent), (7, .supports 2), (7, .permanent), (8, .supports 2),
    (8, .supports 2), (9, .permanent), (9, .permanent), (9, .supports 2), (9, .supports 3),
    (10, .hit 2), (10, .supports 4), (11, .hit 2), (11, .permanent), (11, .supports 2),
    (12, .hit 2), (13, .hit 2), (14, .permanent), (15, .permanent), (16, .supports 2),
    (17, .hit 2), (17, .hit 3), (18, .hit 2), (18, .supports 2), (19, .hit 3), (19, .hit 3),
    (19, .supports 4), (20, .hit 3), (21, .hit 2), (21, .supports 2), (22, .hit 2), (22, .hit 2),
    (22, .hit 3), (23, .hit 2), (24, .hit 2), (24, .hit 3), (24, .supports 2), (25, .hit 2),
    (25, .hit 2), (25, .supports 2), (26, .hit 2), (26, .supports 2), (27, .supports 4),
    (28, .hit 3), (29, .supports 3), (31, .supports 4), (34, .hit 4), (34, .hit 4),
    (35, .hit 2), (36, .hit 2), (37, .hit 2), (37, .hit 4), (38, .hit 2), (39, .hit 2),
    (40, .hit 2), (40, .supports 4), (41, .hit 2), (42, .hit 2), (43, .supports 2),
    (44, .supports 2), (45, .hit 4)]

  card_two : ∀ s, Nat.card (StemSpectralSequence.group S.E 2 (101, s)) =
    2 ^ rows101.countP (·.1 = s)

  card_out : ∀ r (hr : 2 ≤ r) s, ¬ (s = 7 ∧ 9 ≤ r) →
    Nat.card (StemSpectralSequence.diff S.E r (101, s) (100, s + r)).range =
      2 ^ rows101.count (s, .supports r)

  card_in : ∀ r (hr : 2 ≤ r) s, Nat.card (StemSpectralSequence.diff S.E r (102, s - r)
    (101, s)).range = 2 ^ rows101.count (s, .hit r)
```

<details><summary>The comment in Lean</summary>

The lines of the stem $`101`.

</details>

## `x101-7`

x_{101,7} in (101,7) is a permanent cycle: no d_r with r >= 9 leaves (101,7).

- Kind: ours, from tables
- Used in: `twoPrimary_stableStem_101`, `twoPrimary_stableStem_101_whole`, `stableStem_101`
- Source: this atlas, proofs/stems-push.md §14
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (101,7): bases 0, 1, 2 with levels 9991, 9998, 9000; the table leaves a d_9 open
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. As our own argument; not proved in print, and it needs one input from tables of the cofibre of tau. The levels 9991, 9998 and 9000 are right, and the open targets are g Delta^2 d_1 in (100,16) and g^5 in (100,20). I could not break the argument. The table itself has D_11[0] in (109,5) of the cofibre of sigma at level 9000, so step 2 is a printed result of the table and not only ours; rows 2655791 to 2655798 give the d_11 and the d_15. Step 3 is right, because D_11 is the only class of the sphere in stem 109 of filtration at most 5. Step 4 is right too. The classes h_1xh_6, h_1^2x_{99,7}, g_2Q_2, g^2A and h_2x_{98,14} are images with jump 0 from the top cell of the cofibre of sigma. The class h_0x_{101,8} has a sigma extension with jump 1 to h_0h_3x_{101,8}, and this class is not hit if d_5(D_11) contains h_1 Delta h_6 g. The weakest input is this d_5: the sphere table leaves it open (level 9995), and it comes from the cofibre of tau, where the table of Isaksen-Wang-Xu has d_5 of DD11 onto D h_1h_6g. I did not check our own second table.

In Lean (`TwoPrimary101.lean`, `Stem101Two.seven`, fingerprint `de69973f6e4a`):

```lean
  seven : ∀ r (hr : 2 ≤ r), 9 ≤ r →
    Nat.card (StemSpectralSequence.diff S.E r (101, 7) (100, 7 + r)).range = 1
```

<details><summary>The comment in Lean</summary>

*$`x_{101,7}` is a permanent cycle*: no $`d_r` with $`r \geq 9` leaves $`(101, 7)`.

</details>

## `moore-exact-101`

The map from the sphere to S/2 kills the elements that are divisible by 2.

- Kind: standard
- Used in: `twoPrimary_stableStem_101`, `twoPrimary_stableStem_101_whole`, `stableStem_101`
- Source: this atlas, the long exact sequence of a cofibre sequence
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The composite S -> S -> S/2, the first map being 2, is zero. So the image of 2x in S/2 is zero.

In Lean (`TwoPrimary101.lean`, `Stem101Two.i_two`, fingerprint `23a14df66779`):

```lean
  i_two : ∀ x, i (2 • x) = 0
```

<details><summary>The comment in Lean</summary>

Exactness (standard).

</details>

## `images-101`

An element of stem 101 of filtration exactly 9, 11 or 14 has a nonzero image in S/2.

- Kind: table
- Used in: `twoPrimary_stableStem_101`, `twoPrimary_stableStem_101_whole`, `stableStem_101`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 0, stem 101: (9,1) to base 3, (11,1) to base 3 and (14,0) to base 1, all of level 10000; (9,2) to base 0 of (101,10), level 9999, that is a jump of 1; C2_AdamsE2_ss.csv, stem 101: these four targets are of level 9000; S0_AdamsE2_ss.csv, stem 101: these are all classes of level 9000 in the filtrations 9, 11 and 14, and there is none in 10, 12 and 13
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The rows and levels are as in the card. Filtration 9 has two classes, h_1^2x_{99,7} (base 1) and h_0x_{101,8} (base 2), so there are three kinds of elements. If the class is base 1 or the sum, the image is detected by base 3 of (101,9) in S/2, because base 2 goes to 0 on page 2. If the class is base 2, two such elements differ by one of filtration at least 11, so the image of each of them is detected by base 0 of (101,10). In the filtrations 11 and 14 there is one class each, with jump 0. None of the four targets is hit. In stem 102 of S/2 only (102,7), base 0, from d_8 on, (102,8), base 0, from d_7 on, and (102,30) are open, and their targets have filtration at least 15. So the statement holds for every element of exact filtration 9, 11 or 14. The weakest row is the jump of 1 for h_0x_{101,8} (row 2673111, reason SynCs, a machine step without a printed proof text).

In Lean (`TwoPrimary101.lean`, `Stem101Two.i_ne_zero`, fingerprint `dcfa74d5fd39`):

```lean
  i_ne_zero : ∀ s ∈ [(9 : ℤ), 11, 14], ∀ y ∈ (filtration finite_S).stage s,
    y ∉ (filtration finite_S).stage (s + 1) → i y ≠ 0
```

<details><summary>The comment in Lean</summary>

*An element of filtration exactly $`9`, $`11` or $`14` has a nonzero image in $`S/2`* (table: rows with jump $`0` and $`1`).

</details>

## `mod-two-101`

The map from the sphere to S/2 is a map of spectral sequences and kills the doubles. It does not send h_2 x_{98,14}, the only class in (101,15), to zero on page 2. This is about page 2 only; that the image is not hit later is not claimed here.

- Kind: table; standard
- Used in: `twoPrimary_stableStem_101_whole`, `stableStem_101`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 0, stem 101, (15,0); S0_AdamsE2_basis.csv and C2_AdamsE2_basis.csv, (101,15)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Each side has one class, and it goes to the class on the bottom cell. The line of the cofibre sequence is a statement about the last page; the claim about page 2 rests on the basis files.

In Lean (`TwoPrimary101Whole.lean`, `Stem101TwoWhole.φ_injective`, fingerprint `fc4b8f46114b`):

```lean
  φ_injective : Function.Injective (onPageTwo φ 15)

  φ_two : ∀ x, onGroups φ (2 • x) = 0
```

<details><summary>The comment in Lean</summary>

The class $`h_2x_{98,14}` does not go to zero (table).

</details>

## `open-in-mod-two-101`

In the Adams spectral sequence of S/2 no d_r with r other than 7 and 8 arrives at (101,15). The two open lines of the table that could are (102,8), base 0, from d_7 on and (102,7), base 0, from d_8 on. Every other class in the filtrations up to 13 of stem 102 is permanent, is hit, or supports a differential that goes elsewhere.

- Kind: table
- Used in: `twoPrimary_stableStem_101_whole`, `stableStem_101`
- Source: Lin, Wang, Xu, Zenodo 14875701, C2_AdamsE2_ss.csv, stem 102, all lines of filtration at most 13; (101,15)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. (102,12) and all filtrations up to 4 are empty, and only the two lines named are open. This rests on the table alone; the proofs of its lines were not followed.

In Lean (`TwoPrimary101Whole.lean`, `ToW.diff_P`, fingerprint `d9304329081d`):

```lean
  diff_P : ∀ r (hr : 2 ≤ r), r ≠ 7 → r ≠ 8 → P.diff r ((101, 15) - (-1, r)) (101, 15) = 0
```

<details><summary>The comment in Lean</summary>

The differentials of $`S/2` into $`(101, 15)` are zero, but for the $`d_7` and the $`d_8`, which are open (table).

</details>

## `complex-101`

W is the complex with cells in the dimensions 0, 1, 3, 7 and 15, attached by 2, eta, nu and sigma (CW_2_eta_nu_sigma in the table), and S/2 maps to it. The one class of S/2 in (101,15) goes to base 1 of (101,15) in W, which is not zero on page 2.

- Kind: table
- Used in: `twoPrimary_stableStem_101_whole`, `stableStem_101`
- Source: Lin, Wang, Xu, Zenodo 14875701, map_C2_to_CW_2_eta.csv, map_CW_2_eta_to_CW_2_eta_nu.csv, map_CW_2_eta_nu_to_CW_2_eta_nu_sigma.csv, and the files _basis and _relations of the four complexes
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Computed with a program of the reader. The image is a basis element, so it is not zero. By Remark 2.6 the name of a complex stands for every homotopy type of that description; Lean needs only one.

In Lean (`TwoPrimary101Whole.lean`, `ToW.q_injective`, fingerprint `427c4d54cc8c`):

```lean
  q_injective : Function.Injective (mapAt q 2 (101, 15))
```

<details><summary>The comment in Lean</summary>

No class at $`(101, 15)` goes to zero in $`W` (computed from the maps).

</details>

## `rows-w-101`

In W no d_2, d_4, d_5 or d_6 arrives at (101,15). The possible sources (102,13), (102,11), (102,10) and (102,9) have only classes that are hit before, are permanent, or support a shorter differential.

- Kind: table
- Used in: `twoPrimary_stableStem_101_whole`, `stableStem_101`
- Source: Lin, Wang, Xu, Zenodo 14875701, CW_2_eta_nu_sigma_AdamsE2_ss.csv, stem 102, filtrations 9, 10, 11 and 13
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The weakest line is (102,11), base 2, as a source of a d_4. The reader computed that it is h_4 D_2 times the permanent (29,4), base 0, and d_2 to d_4 vanish on all of (73,7) in the sphere.

In Lean (`TwoPrimary101Whole.lean`, `ToW.diff_W`, fingerprint `827c7279bb12`):

```lean
  diff_W : ∀ r (hr : 2 ≤ r), r ≤ 6 → r ≠ 3 → W.diff r ((101, 15) - (-1, r)) (101, 15) = 0
```

<details><summary>The comment in Lean</summary>

No $`d_2`, $`d_4`, $`d_5` or $`d_6` arrives at $`(101, 15)` in $`W` (table).

</details>

## `d3-w-101`

In W the d_3 from (102,12) to (101,15) is zero. The table leaves it open, on base 0 of (102,12), the class h_6 v with v base 0 of (39,11).

- Kind: ours
- Used in: `twoPrimary_stableStem_101_whole`, `stableStem_101`
- Source: Lin, Wang, Xu, Zenodo 14875701, CW_2_eta_nu_sigma_AdamsE2_ss.csv, (102,12), base 0, level 9997, target [NULL]; base 1, level 2; (39,11) to (39,13)
- Source: this atlas, proofs/stems-push.md §23, step 4
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Confirmed as an argument of ours; no table confirms the d_3. Computed again: (102,12), base 0, is h_6 v, h_0 v = 0, (39,12) to (39,14) are empty, and h_0^2 h_5^2 v = 0. That the boundary of h_6 is 2 theta_5 modulo tau has no citation there; it needs only d_2(h_6) = h_0 h_5^2 and that theta_5 exists. The text should say that v is taken modulo a power of tau.

In Lean (`TwoPrimary101Whole.lean`, `ToW.diff_W_three`, fingerprint `53de960475ee`):

```lean
  diff_W_three : W.diff 3 (102, 12) (101, 15) = 0
```

<details><summary>The comment in Lean</summary>

Nor does a $`d_3`, which is open in the table (ours).

</details>

## `d7-w-101`

In W the d_7 from (102,8) to (101,15) is zero, as all classes of (102,8) are permanent or hit. Base 0, h_3 x_{95,7}, is the product of f_1 in the stem 40 with the class of (62,4) of W, both permanent cycles. A second argument, of ours, is in synthetic spectra, from sigma nu = 0.

- Kind: table
- Used in: `twoPrimary_stableStem_101_whole`, `stableStem_101`
- Source: Lin, Wang, Xu, Zenodo 14875701, CW_2_eta_nu_sigma_AdamsE2_ss.csv, (102,8), bases 0 and 2, level 9000, base 1, level 2, and (62,4), base 0, level 9000; CW_2_eta_nu_sigma_AdamsE2_relations.csv, the relation 37,1,29;3,1,191,1,0 in (102,8); S0_AdamsE2_ss.csv, (40,4), base 0
- Source: this atlas, proofs/stems-push.md §23, step 3, for the second argument
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Confirmed in two ways. The reader found the short one: h_3 x_{95,7} is f_1 times the class of (62,4), and both are permanent. That one is permanent rests on proof rows that exclude a d_4 and a d_7 by products with h_3 and d_0; the reader computed those products again. The synthetic argument was read line by line, without a gap found. Row 706695 gives only a degree reason, which cannot be the whole reason, as (101,15) has two classes that are not hit. *Since then:* The claim and the sources now give the product; before, the card had only our own argument and the bare row. The product was computed a second time.

In Lean (`TwoPrimary101Whole.lean`, `ToW.diff_W_seven`, fingerprint `729695197f9d`):

```lean
  diff_W_seven : W.diff 7 (102, 8) (101, 15) = 0
```

<details><summary>The comment in Lean</summary>

*Nor does a $`d_7`* (table), the main step: $`h_3x_{95,7}` is there the product of $`f_1` with a permanent cycle in $`(62, 4)`.

</details>

## `source-d8-101`

In (102,7) of S/2 there are two classes. Base 1 is a permanent cycle, and base 0 goes in W to base 3 of (102,7), which is hit by the d_2 on (103,5), base 0.

- Kind: table
- Used in: `twoPrimary_stableStem_101_whole`, `stableStem_101`
- Source: Lin, Wang, Xu, Zenodo 14875701, C2_AdamsE2_ss.csv, (102,7); CW_2_eta_nu_sigma_AdamsE2_ss.csv, (102,7), base 3, level 2, and (103,5), base 0, level 9998; the three map files as in the card complex-101
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The Lean statement follows. Base 1 goes to zero in W. The d_2 is in the table by naturality from a smaller complex (row 39252) and was not computed again.

In Lean (`TwoPrimary101Whole.lean`, `ToW.seven`, fingerprint `3f96534af442`):

```lean
  seven : ∀ a : (P.page 2 le_rfl).X (102, 7), ∃ p ∈ permanentCycles P (102, 7),
    mapAt q 2 (102, 7) le_rfl (a - p) ∈ (W.diff 2 (103, 5) (102, 7) le_rfl).range
```

<details><summary>The comment in Lean</summary>

At $`(102, 7)` in $`S/2` each class is, up to a permanent cycle, one whose image is hit by a $`d_2` in $`W` (two tables, and the maps).

</details>

## `odd-part-101`

The odd part of the stable stem 101 is (Z/3)^2, with nothing at 5 and at the larger primes. The image of J is zero in this stem.

- Kind: print
- Used in: `stableStem_101`
- Source: Nakamura, Some differentials in the mod 3 Adams spectral sequence (1975), Table B, p. 18, stem 101
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 1.1.13 and Theorem 1.1.14, p. 5; Table A3.5; Table A3.4 with Theorem 7.5.3, which leaves one of two elements out
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Stem 101 has Z/3 + Z/3 in both tables. The element that Theorem 7.5.3 leaves out is beta_1^2 gamma_2; its list has alpha_1 beta_1^2 gamma_2 in the stem 104, so this looks like an oversight. The group is not Z/9, as both generators are multiples of beta_1, of order 3. The finiteness (Serre) has no source on the card. *Since then:* On 2026-12-28 the field that the stem is finite was removed from the structure; what is needed of it is a theorem now. The rest of the statement is unchanged.

In Lean (`WholeStems.lean`, `HasOddPart.odd`, fingerprint `c2001dfdd52c`):

```lean
  odd : Nonempty (oddPart G ≃+ O)
```

<details><summary>The comment in Lean</summary>

The odd part is $`O`.

</details>

## `table-70`

The lines of the stem 70. The class in (70,4) that the table leaves open supports a d_5; this is from print. The table has the class of (70,10) as hit by a d_5 already. Two classes of (70,14) support a d_4, and the table does not name the target of one of them.

- Kind: table and print
- Used in: `twoPrimary_stableStem_70`, `stableStem_70`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 70: (70,4), base 0,1, level 9995, target [NULL]; (70,14), bases 1 and 2, level 9996; (69,18), bases 0 and 1, level 4
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.61
- Source: Burklund, Isaksen, Xu, arXiv 2408.00987v1, §1.2 and Table 1 (the group of the stem 70; Lemma 5.61 holds, a value in Table 8 of the paper before does not)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The 34 Lean lines agree with the literal table, with no difference. The table leaves two targets open in the stem, (70,4) base 0,1 level 9995 and (70,14) base 1 level 9996; nothing is open from the stem 71. Lemma 5.61 is about p_1 + h_0^2 h_3 h_6, which is the class 0,1 in (70,4); the other class there (base 1) supports a d_3, so the class is unique on the page 5. The target lies in (69,9), where the table has two classes, both permanent and not hit, so a nonzero d_5 fits. The value is corrected in Burklund-Isaksen-Xu, section 1.2 (it is h_2^2 C' + h_3(Delta e_1 + C_0), not h_2^2 C' alone as in Table 8 of Isaksen-Wang-Xu); they say that Lemma 5.61 itself is correct. Lean needs only the length. Both classes 1 and 2 of (70,14) do support a d_4: (69,18) has two classes, both of level 4, and all classes of the stem 70 in the filtrations 15 and 16 are hit, so only (70,14) can be the source. The class in (70,10) is hit by d_5 from (71,5), and Burklund-Isaksen-Xu say the same (d_5(h_1 p_1)). Suggestion: add Burklund-Isaksen-Xu to the sources of this card. *Since then:* The source is added.

In Lean (`TopCellStems.lean`, `table70`, fingerprint `4bc4ae9d35d4`):

```lean
def table70 : TopCellTable where
  stem := 70
  rows := [(2, .supports 3), (3, .supports 3), (4, .supports 3), (4, .supports 5), (5, .permanent),
    (5, .permanent), (6, .permanent), (7, .permanent), (7, .permanent), (8, .hit 2),
    (9, .permanent), (10, .hit 5), (12, .permanent), (14, .permanent), (14, .supports 4),
    (14, .supports 4), (15, .hit 2), (16, .hit 2), (17, .supports 2), (17, .supports 4),
    (18, .supports 2), (19, .hit 4), (19, .supports 2), (20, .hit 4), (20, .supports 2),
    (21, .supports 2), (22, .supports 2), (23, .hit 4), (23, .supports 2), (24, .supports 2),
    (25, .supports 4), (32, .hit 4), (33, .hit 2), (34, .hit 2)]
  lifts := [5, 7, 9, 12, 14]
  doubles := [(6, 1)]
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`70`. The line (4, supports 5) is from print, all others are lines of the table.

</details>

## `table-82`

The lines of the stem 82. The table leaves open whether the class in (82,14) is hit by a d_9 from (83,5); that this d_9 is zero is from print.

- Kind: table and print
- Used in: `twoPrimary_stableStem_82`, `stableStem_82`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 82 and 83: (83,5), base 0,1, level 9991, target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Burklund, Isaksen, Xu, Classical stable homotopy groups of spheres via F_2-synthetic methods, arXiv v1, Theorem 2.17 (p. 14) and Table 1 (p. 2)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The 32 Lean lines agree with the literal table. The only open line that matters is (83,5) base 0,1 level 9991. By the basis table this is g h_6 + h_2 e_2, exactly the element of Theorem 2.17. The theorem shows that it is a permanent cycle, so not only the d_9 into (82,14) is zero but also every longer differential, for example into (82,42). The other class of (83,5) supports a d_2. Every other line in the stem has a named partner in the stem 81 or 83. The count agrees with the group (Z/2)^6 + Z/8 of Theorem 1.1 of the same paper.

In Lean (`TopCellStems.lean`, `table82`, fingerprint `f67ba388dd69`):

```lean
def table82 : TopCellTable where
  stem := 82
  rows := [(4, .permanent), (6, .permanent), (6, .supports 3), (7, .hit 2), (7, .supports 3),
    (8, .permanent), (8, .permanent), (9, .supports 2), (10, .permanent), (11, .permanent),
    (12, .permanent), (12, .supports 3), (14, .permanent), (14, .supports 4), (16, .supports 2),
    (17, .hit 2), (17, .supports 2), (17, .supports 4), (18, .hit 2), (18, .supports 2),
    (19, .hit 3), (20, .hit 3), (23, .hit 4), (26, .supports 4), (29, .supports 2), (32, .hit 4),
    (33, .hit 2), (34, .hit 2), (35, .supports 2), (36, .supports 2), (37, .supports 2),
    (42, .permanent)]
  lifts := [4, 6, 8, 12, 14, 42]
  doubles := [(10, 1), (11, 1)]
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`82`. All are lines of the table, but that the class in the filtration $`14` is not hit is from print.

</details>

## `table-90`

The lines of the stem 90; the table leaves none open, in the stem or into it.

- Kind: table
- Used in: `twoPrimary_stableStem_90`, `stableStem_90`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 90 and 91
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The 35 Lean lines agree with the literal table. No line of the stems 90 and 91 of the sphere is open, and the differentials from 91 to 90 and from 90 to 89 match line by line in filtration and length. A small point: the card has the kind "table and print", but its rows and its sources are only the table. The print statement for this stem belongs to top-cell-lifts. *Since then:* The kind is now table.

In Lean (`TopCellStems.lean`, `table90`, fingerprint `91da15b4d086`):

```lean
def table90 : TopCellTable where
  stem := 90
  rows := [(10, .hit 2), (11, .hit 2), (12, .permanent), (13, .hit 2), (14, .hit 2),
    (14, .permanent), (15, .hit 2), (15, .hit 9), (15, .permanent), (16, .hit 2), (16, .permanent),
    (17, .hit 2), (17, .supports 2), (18, .hit 2), (18, .permanent), (18, .supports 4),
    (19, .hit 2), (20, .supports 2), (21, .hit 3), (21, .supports 2), (21, .supports 4),
    (22, .hit 2), (22, .supports 2), (23, .hit 4), (24, .hit 3), (27, .hit 4), (30, .supports 4),
    (33, .supports 2), (36, .hit 4), (37, .hit 2), (38, .hit 2), (39, .supports 2),
    (40, .supports 2), (41, .supports 2), (46, .permanent)]
  lifts := [12, 16, 18, 46]
  doubles := [(14, 1), (15, 1)]
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`90`. All are lines of the table. That the class in the filtration $`12` comes from the top cell is from print.

</details>

## `table-91`

The lines of the stem 91. The class in (91,9) that the table calls permanent is hit by the d_5 from (92,4), the only differential that the table leaves open; this is from print.

- Kind: table and print
- Used in: `twoPrimary_stableStem_91`, `stableStem_91`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 91 and 92: (91,9), base 0, level 9000; (92,4), level 9995, target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.65: d_5(g_3) = h_6 d_0^2
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. One line differs from the literal table, as the card says: (91,9) base 0 is permanent in the table (level 9000) and is "hit 5" in Lean. All 34 other lines agree. The only open line in the stem 92 is (92,4), level 9995. It is g_3 and the only class there. Lemma 5.65 gives d_5(g_3) = h_6 d_0^2; by the basis table (91,9) base 0 is d_0^2 h_6. The other class of (91,9) supports a d_2, so the target is unique. Length and place fit.

In Lean (`TopCellStems.lean`, `table91`, fingerprint `78ccf6bb09b0`):

```lean
def table91 : TopCellTable where
  stem := 91
  rows := [(6, .supports 9), (8, .supports 2), (9, .hit 5), (9, .supports 2), (10, .hit 2),
    (11, .hit 2), (11, .supports 2), (12, .permanent), (12, .supports 2), (13, .permanent),
    (13, .supports 2), (14, .supports 2), (15, .supports 2), (16, .supports 2), (17, .hit 3),
    (17, .hit 8), (17, .supports 2), (18, .supports 3), (19, .supports 4), (20, .hit 2),
    (20, .supports 2), (21, .supports 3), (23, .supports 4), (26, .hit 2), (26, .hit 4),
    (27, .hit 2), (28, .hit 2), (29, .hit 4), (32, .supports 4), (35, .supports 2),
    (36, .supports 2), (37, .hit 3), (45, .permanent), (46, .permanent), (47, .permanent)]
  lifts := [12, 13, 47]
  doubles := [(45, 1), (46, 1)]
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`91`. The line (9, hit 5) is from print, all others are lines of the table.

</details>

## `table-92`

The lines of the stem 92. The class g_3 in (92,4) supports a d_5; this is from print. The table leaves nothing open from the stem 93.

- Kind: table and print
- Used in: `twoPrimary_stableStem_92`, `stableStem_92`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 92 and 93: (92,4), level 9995, target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.65: d_5(g_3) = h_6 d_0^2
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The 44 Lean lines agree with the literal table. The only open target in the stem is that of g_3 in (92,4), level 9995, and Lemma 5.65 settles it with the length 5. Nothing is open from the stem 93, and the differentials from 93 to 92 match line by line. The rows of this stem and of the stem 91 use the same d_5, on the two sides, without conflict.

In Lean (`TopCellStems.lean`, `table92`, fingerprint `f5602ce11f74`):

```lean
def table92 : TopCellTable where
  stem := 92
  rows := [(4, .supports 5), (5, .permanent), (6, .permanent), (7, .hit 4), (7, .permanent),
    (8, .hit 4), (8, .supports 2), (9, .hit 4), (9, .supports 2), (9, .supports 8), (10, .hit 3),
    (10, .permanent), (11, .hit 3), (11, .hit 5), (12, .hit 2), (12, .permanent), (13, .hit 5),
    (14, .hit 2), (14, .hit 5), (14, .supports 3), (16, .hit 6), (18, .supports 2), (19, .hit 2),
    (19, .hit 6), (22, .hit 2), (22, .supports 4), (23, .hit 2), (24, .supports 2), (25, .hit 3),
    (25, .supports 2), (25, .supports 4), (26, .hit 2), (26, .supports 2), (27, .hit 2),
    (27, .hit 4), (28, .hit 2), (28, .hit 3), (29, .hit 2), (30, .hit 2), (31, .hit 4),
    (34, .supports 3), (40, .hit 4), (41, .hit 2), (42, .hit 2)]
  lifts := [6, 7, 10, 12]
  doubles := [(5, 1)]
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`92`. The line (4, supports 5) is from print, all others are lines of the table.

</details>

## `table-97`

The lines of the stem 97; the table leaves none open, in the stem or into it.

- Kind: table
- Used in: `twoPrimary_stableStem_97`, `stableStem_97`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 97 and 98
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The 45 Lean lines agree with the literal table. No line of the stems 97 and 98 is open. The differentials from 98 to 97 and from 97 to 96 match line by line. This stem depends on the machine table alone; I found no second source for it in what I read.

In Lean (`TopCellStems.lean`, `table97`, fingerprint `8159edfc8085`):

```lean
def table97 : TopCellTable where
  stem := 97
  rows := [(7, .permanent), (7, .supports 2), (8, .supports 2), (9, .permanent), (9, .permanent),
    (10, .hit 2), (10, .supports 3), (11, .hit 2), (11, .supports 3), (12, .hit 3),
    (12, .permanent), (12, .supports 2), (13, .hit 3), (13, .permanent), (13, .supports 2),
    (14, .hit 2), (14, .supports 3), (15, .hit 2), (15, .supports 3), (16, .hit 2), (17, .hit 6),
    (19, .supports 2), (20, .hit 2), (20, .supports 3), (22, .supports 2), (23, .hit 2),
    (23, .supports 4), (26, .hit 2), (26, .hit 4), (27, .hit 2), (28, .hit 2), (29, .hit 4),
    (29, .supports 2), (30, .supports 2), (31, .supports 2), (32, .supports 4), (35, .supports 3),
    (38, .hit 4), (39, .hit 2), (44, .supports 2), (45, .hit 2), (46, .hit 2), (47, .hit 2),
    (48, .permanent), (49, .permanent)]
  lifts := [7, 9, 12, 13, 48, 49]
  doubles := []
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`97`. All are lines of the table.

</details>

## `top-cell-exact`

An element that comes from the top cell of S/2 is killed by 2.

- Kind: standard
- Used in: `twoPrimary_stableStem_68`, `stableStem_68`, `twoPrimary_stableStem_85`, `stableStem_85`, `twoPrimary_stableStem_74`, `twoPrimary_stableStem_78`, `twoPrimary_stableStem_81`, `twoPrimary_stableStem_71`, `stableStem_71`, `twoPrimary_stableStem_79`, `stableStem_79`, `twoPrimary_stableStem_69`, `stableStem_69`, `twoPrimary_stableStem_73`, `stableStem_73`, `twoPrimary_stableStem_77`, `stableStem_77`, `twoPrimary_stableStem_80`, `stableStem_80`, `twoPrimary_stableStem_47`, `stableStem_47`, `twoPrimary_stableStem_51`, `stableStem_51`, `twoPrimary_stableStem_63`, `stableStem_63`, `twoPrimary_stableStem_67`, `stableStem_67`, `twoPrimary_stableStem_83`, `stableStem_83`, `twoPrimary_stableStem_87`, `stableStem_87`, `twoPrimary_stableStem_95`, `twoPrimary_stableStem_95_or`, `twoPrimary_stableStem_98`, `twoPrimary_stableStem_70`, `stableStem_70`, `twoPrimary_stableStem_82`, `stableStem_82`, `twoPrimary_stableStem_90`, `stableStem_90`, `twoPrimary_stableStem_91`, `stableStem_91`, `twoPrimary_stableStem_92`, `stableStem_92`, `twoPrimary_stableStem_97`, `stableStem_97`
- Source: this atlas, the long exact sequence of a cofibre sequence
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. This is the long exact sequence of S -> S -> S/2 -> S^1. The composite of the map to the top cell with multiplication by 2 is zero. It is true for every stem.

In Lean (`TopCell.lean`, `Lifts.two_q`, fingerprint `7101852538da`):

```lean
  two_q : ∀ x, 2 • q x = 0
```

<details><summary>The comment in Lean</summary>

Exactness (standard).

</details>

## `top-cell-lifts`

In the listed filtrations every element of the stem comes from the top cell of S/2, up to elements of higher filtration: stem 70: 5, 7, 9, 12, 14; stem 82: 4, 6, 8, 12, 14, 42; stem 90: 12, 16, 18, 46; stem 91: 12, 13, 47; stem 92: 6, 7, 10, 12; stem 97: 7, 9, 12, 13, 48, 49. In the table a class with a level below 5000 is reached from S/2, by a jump of at most that level; for (91,12) the source is not named. For the class M^2 in (90,12) the table leaves it open, and it is from print that no element of order more than 2 is needed there: M^2 detects theta_{4.5}^2, and 2 theta_{4.5}^2 = 0.

- Kind: table, and print for one class
- Used in: `twoPrimary_stableStem_70`, `stableStem_70`, `twoPrimary_stableStem_82`, `stableStem_82`, `twoPrimary_stableStem_90`, `stableStem_90`, `twoPrimary_stableStem_91`, `stableStem_91`, `twoPrimary_stableStem_92`, `stableStem_92`, `twoPrimary_stableStem_97`, `stableStem_97`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2, the six stems and their listed filtrations: levels 0 to 3, but for (91,12), which has level 8 with target [NULL], and (90,12), which has level 9998 with target [NULL]; S0_AdamsE2_ss.csv: all these classes are of level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 7.51 with its proof, and Lemma 7.144 (M^2 detects theta_{4.5}^2)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The statement holds, but the card describes the table wrongly for the class in (91,12). The card says that the levels are 0 to 3 and that only (90,12) has a target [NULL]. This is false: (91,12) has level 8 with [NULL]. The table says there that the class is reached from S/2 by a jump of at most 8, but it does not know the source. The field still holds for (91,12), for two reasons. First, level 8 with [NULL] means "in the image up to jump 8", and the class (92,9) base 1 of S/2 has an open top-cell line (level 9997, [NULL]), which would fit with a jump of 3. The open class (92,4) of S/2 is not needed as a source; it is the image of g_3, which supports a d_5. Second, by my own argument: after the d_5 only the filtrations 13, 45, 46, 47 are left above 12; the classes in 13 and 45 map to nonzero classes of S/2, so they are not leading terms of a double; so the double of an element of (91,12) lies in filtration 46 or more, where everything is twice an element of filtration 45, and the element can be corrected to one that is killed by 2. For (90,12) the card is right, and print is really needed. The class (91,11) base 1 of S/2 is open (level 9997), and a d_3 on it into (90,14) would mean that 2 M^2 is the class in (90,14). The words "no hidden 2 extension" alone would be weaker than the field, because of the condition on the filtration in the definition. The proof of Lemma 7.51 gives exactly the field: M^2 detects theta_{4.5}^2, and twice this square is zero by graded commutativity in the odd stem 45; (90,12) has only one class, so by exactness theta_{4.5}^2 comes from the top cell. All other listed classes have a named source of level 9000 in S/2. The lines of iC = 2 have the same number of classes in each filtration as the permanent lines of the sphere, and in (70,5), (70,7), (82,8) and (97,9) both basis classes, so every linear combination, are reached. The open differentials of S/2 do not hurt: (72,3) could only reach (71,9) or higher, where the listed classes come with jump 0, so a source that is hit would make the target in the sphere hit too; (83,5) base 1 is not used as a source; (94,5) reaches only (93,11) or higher and (94,26) only (93,30) or higher, but the sources used in the stem 93 have filtration at most 10; (99,7) and (99,8) reach (98,16) and (98,11) or higher, and the only source with a positive jump there is (98,8). The meaning of the column iC = 2 is not spelled out in Notation 3.6, which explains only iC = 1; the reading of the card follows from (3.3)-(3.4) and is right on the known stems 3, 7, 14 and 45. *Since then:* The card now names (91,12) and Lemma 7.144.

In Lean (`TopCell.lean`, `Lifts.lifts`, fingerprint `47cf73e43078`):

```lean
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*In the listed filtrations every element comes from the top cell*, up to elements of higher filtration (table).

</details>

## `top-cell-tower`

The multiplications by 2: stem 70: 6 to 7; stem 82: 10 to 11 to 12; stem 90: 14 to 15 to 16; stem 91: 45 to 46 to 47; stem 92: 5 to 6. Each raises the filtration by exactly 1, and where one row ends and the next begins they speak of the same class.

- Kind: table
- Used in: `twoPrimary_stableStem_70`, `stableStem_70`, `twoPrimary_stableStem_82`, `stableStem_82`, `twoPrimary_stableStem_90`, `stableStem_90`, `twoPrimary_stableStem_91`, `stableStem_91`, `twoPrimary_stableStem_92`, `stableStem_92`, `twoPrimary_stableStem_97`, `stableStem_97`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (70,6), (82,10), (82,11), (90,14), (90,15), (91,45), (91,46), (92,5), all of level 9999 with a named target; S0_AdamsE2_ss.csv: the targets are of level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. All eight lines have level 9999, so jump 1, with a named target, and each target is a class of level 9000, so it is not zero in the limit. The targets are (70,7) base 1, (82,11) base 0, (82,12) base 1, (90,15) base 1, (90,16) base 0, (91,46), (91,47), (92,6). For the field next: the target in (82,11), (90,15) and (91,46) is the base of the following line, and it is the only permanent class in its filtration. Twice an element of higher filtration lies higher again, so the choice of the element does not matter, and next holds. (70,7) base 1 is also in the list of lifts; that fits, since a double may be killed by 2.

In Lean (`TopCell.lean`, `Hypotheses.tower`, fingerprint `5d3077343122`):

```lean
  tower : (filtration finite_S).Tower T.doubles
```

<details><summary>The comment in Lean</summary>

*The multiplications by $`2`* (table).

</details>

## `odd-parts-b`

The odd parts of six stable stems: nothing in the stem 70, Z/3 + Z/7 in the stem 82, Z/3 in the stem 90, (Z/3)^3 + Z/47 in the stem 91 (one Z/3 and the Z/47 are in the image of J), (Z/3)^2 in the stem 92, nothing in the stem 97.

- Kind: print
- Used in: `stableStem_70`, `stableStem_82`, `stableStem_90`, `stableStem_91`, `stableStem_92`, `stableStem_97`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 1.1.13 (image of J) and Theorem 1.1.14 (cokernel, in dimensions up to 3pq - 6), p. 5
- Source: Ravenel, Complex cobordism, 2nd ed., Table A3.4 (p. 369) and Table A3.5 (p. 370), the stems 70, 82, 90, 91, 92 and 97
- Source: Isaksen, Wang, Xu, Stable homotopy groups of spheres (PNAS 2020), arXiv v1, Theorem 2.1 and Table 1, rows 70, 82 and 90 (pp. 4-5)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. At 3, Table A3.4 has nothing in 70 and 97, beta_{6/3} in 82, beta_6 in 90, beta_1 gamma_2 and beta_1 x_81 in 91, beta_1 beta_{6/3} and x_92 in 92, all of order 3. At 5, Table A3.5 has nothing in the six stems (the nearest are 76, 83, 86, 93). At 7, beta_1 is in 82 and alpha_1 beta_1 in 93, by Theorem 1.1.14. For p at least 11 the first class of the cokernel is in the stem pq - 2, at least 218. The image of J has an odd part only in stems 4k - 1, so among the six only in 91: k = 23, and p - 1 divides 46 only for 3 and 47, with one factor each. So 91 has (Z/3)^3 + Z/47, and no other odd prime occurs. The rows 70, 82 and 90 of the PNAS table say 0, 3·7 and 3. A remark on the range: for p = 3 the bound 3pq - 6 of Theorem 1.1.14 is only 30, so at 3 the card rests on Table A3.4 alone; at 5 the bound is 114. *Since then:* On 2026-12-28 the field that the stem is finite was removed from the structure; what is needed of it is a theorem now. The rest of the statement is unchanged.

In Lean (`WholeStems.lean`, `HasOddPart.odd`, fingerprint `c2001dfdd52c`):

```lean
  odd : Nonempty (oddPart G ≃+ O)
```

<details><summary>The comment in Lean</summary>

The odd part is $`O`.

</details>

## `tables-98`

The Adams spectral sequence of the sphere at 2 has in stem 98 these 39 classes on its page 2, with these fates. The table leaves one differential open, on M_1 h_2 in (99,7), base 0, from d_7 on, and seven classes that are permanent and not hit as far as it knows. The two lists differ from the table in one line each: in the first a class of (98,14) is hit by a d_7, in the second the class of (98,15) by a d_8. Which of the two is right is not part of this card.

- Kind: table
- Used in: `twoPrimary_stableStem_98`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 97, 98 and 99; the open line is (99,7), base 0, level 9993, target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Both lists; each differs from the table in the lines that its case needs. The table and both lists have 39 lines. The first list differs in one line: a class of (98,14) of level 9000 is "hit 7". The second differs in one line: (98,15), base 0, level 9000, is "hit 8". The table has seven classes of level 9000, in the filtrations 6, 8, 11, 14, 14, 15 and 50. Each list keeps six of them: 6, 8, 11, 14, 15, 50 in the first and 6, 8, 11, 14, 14, 50 in the second. (99,7), base 0, is the only open line of the stems 97 to 99, so nothing else can change. The lines for (99,7) in stem 99 are not part of the lists. One point of wording: `doubles := []` does not say that there are no multiplications by 2. `Lifts` does not use this field, and the class of filtration 8 may still have a double. A comment in the Lean file would avoid the misreading.

In Lean (`TwoPrimary98.lean`, `table98Seven`, fingerprint `313494d1b6e7`):

```lean
def table98Seven : TopCellTable where
  stem := 98
  rows := [(6, .permanent), (8, .permanent), (8, .supports 2), (9, .supports 2), (9, .supports 3),
    (10, .hit 3), (10, .supports 3), (11, .permanent), (11, .supports 6), (12, .hit 3),
    (12, .supports 2), (13, .supports 2), (14, .hit 7), (14, .permanent), (14, .supports 2),
    (15, .permanent), (18, .supports 2), (19, .hit 7), (21, .supports 2), (22, .hit 2),
    (22, .supports 4), (24, .supports 2), (25, .hit 2), (25, .supports 2), (25, .supports 4),
    (26, .hit 2), (26, .supports 2), (27, .hit 3), (28, .hit 3), (31, .hit 4), (34, .supports 4),
    (37, .supports 2), (40, .hit 4), (41, .hit 2), (42, .hit 2), (43, .supports 2),
    (44, .supports 2), (45, .supports 2), (50, .permanent)]
  lifts := [6, 11, 14, 15, 50]
  doubles := []

def table98Eight : TopCellTable where
  stem := 98
  rows := [(6, .permanent), (8, .permanent), (8, .supports 2), (9, .supports 2), (9, .supports 3),
    (10, .hit 3), (10, .supports 3), (11, .permanent), (11, .supports 6), (12, .hit 3),
    (12, .supports 2), (13, .supports 2), (14, .permanent), (14, .permanent), (14, .supports 2),
    (15, .hit 8), (18, .supports 2), (19, .hit 7), (21, .supports 2), (22, .hit 2),
    (22, .supports 4), (24, .supports 2), (25, .hit 2), (25, .supports 2), (25, .supports 4),
    (26, .hit 2), (26, .supports 2), (27, .hit 3), (28, .hit 3), (31, .hit 4), (34, .supports 4),
    (37, .supports 2), (40, .hit 4), (41, .hit 2), (42, .hit 2), (43, .supports 2),
    (44, .supports 2), (45, .supports 2), (50, .permanent)]
  lifts := [6, 11, 14, 50]
  doubles := []
```

<details><summary>The comment in Lean</summary>

*The first case*, $`d_7(M_1h_2) = e_0gA`. The line (14, hit 7) says this; all others are lines of the table. That `doubles` is empty says nothing: `Lifts` does not use this list.

</details>

## `M1h2`

M_1 h_2 in (99,7) hits e_0 g A in (98,14) by a d_7, or h_0^3 h_3 x_{91,11} = M^2 c_0 in (98,15) by a d_8. The table for S/2 excludes the d_7 onto x_{98,14} and onto x_{98,14} + e_0 g A, but not the one onto e_0 g A: its image in S/2 is hit by a d_3 already.

- Kind: ours, from print and tables over C
- Used in: `twoPrimary_stableStem_98`
- Source: this atlas, proofs/stems-push.md §11, steps 1 to 5; its step 6, which excludes the d_7, does not hold
- Source: Lin, Wang, Xu, Zenodo 14875701, Table of Proofs, row 2052743 (d_7 in S/2, the class of base 1 in (98,14))
- Source: Lin, Wang, Xu, Zenodo 14875701, C2_AdamsE2_basis.csv, (98,14): base 1 is over x_{98,14}, base 2 over e_0 g A; C2_AdamsE2_ss.csv, (98,14): base 1 level 9000, base 2 level 3
- Source: Andrews, Miller, arXiv 1710.08018v1, Theorem 8.1 (p. 15)
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemmas 5.31 and 7.144
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. As our own argument; that a differential exists at all rests on steps 1 to 5 of section 11, whose machine tables I did not check. By filtration the open targets are the three nonzero classes of (98,14) for d_7, the class of (98,15) for d_8 and the class of (98,50) for d_43. The d_7 onto x_{98,14} and the one onto x_{98,14} + e_0gA are both excluded by row 2052743, because e_0gA goes to a class of S/2 that a d_3 has hit, so both have the same image on page 7. There is a second proof in the sphere: h_2M_1h_2 = h_1x_{101,7} in (102,8), base 1, is permanent (level 9000), but h_2 times either target is h_2x_{98,14}, which is not zero on page 7, since h_2e_0gA = 0. The class of (98,50) is on the edge of the table, in the place of P^12h_1^2, the class of eta mu_97; that element is seen by KO and is not zero, so nothing hits it. "No differential at all" is not excluded by the table. It is excluded only by section 11, steps 1 to 5: one of e_0gA and M^2c_0 must be hit, and M_1h_2 is the only open source. If those steps failed, the order would be 2^7 and both cases of the theorem would be false. Both classes cannot be hit, as there is one source. At the time of my reading section 11 still had the d_8 in its claim and the wrong step 6; the card says the right thing, the note does not.

In Lean (`TwoPrimary98.lean`, `Stem98Two`, fingerprint `36ebc9758812`):

```lean
def Stem98Two (G : Type) [AddCommGroup G] : Prop :=
  Nonempty (table98Seven.Lifts G) ∨ Nonempty (table98Eight.Lifts G)
```

<details><summary>The comment in Lean</summary>

*The hypotheses for the stem $`98` at $`2`*: the lists of one of the two cases are right.

</details>

## `lifts-98`

In stem 98 every element of filtration 6, 11, 14 or 50 comes from the top cell of S/2, up to elements of higher filtration. If M_1 h_2 hits the class of (98,14), so that the class M^2 c_0 of (98,15) is left, the same holds in filtration 15: M^2 detects theta_{4.5}^2, so M^2 c_0 detects epsilon theta_{4.5}^2, and 2 epsilon = 0.

- Kind: table, and print for one class
- Used in: `twoPrimary_stableStem_98`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, stem 99: (6,0), (11,0), (14,0), (50,0) go to the base 0 with level 10000; iC = 2, (98,14), base 1: level 7, target [NULL]; S0_AdamsE2_ss.csv, the classes of level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 7.144
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. In both cases, in all listed filtrations. Filtrations 6, 11 and 50 have one class each, with a row of jump 0 from S/2, in both cases. Filtration 14, first case: e_0gA is hit, so only x_{98,14} is left modulo boundaries, and (99,14), base 0, goes to it with jump 0. An element on x_{98,14} + e_0gA differs from the lift by filtration 15, as the field allows. Filtration 14, second case: the classes x_{98,14}, e_0gA and their sum are left. The first has the row of jump 0, the second the row of level 7, and sums of lifts are lifts. There is a second proof without the row of level 7: here filtration 15 and filtration 50 are the same step, so 2y lies in filtration 50 for y in filtration 14; the element there has a nonzero image in S/2, so 2y = 0 and y comes from the top cell. Filtration 15, first case: M^2c_0 = h_0^3h_3x_{91,11} by the relations, it is not hit in this case, and it detects epsilon theta_{4.5}^2. As 2 epsilon = 0, this element comes from the top cell. The table says the same without the print: iC = 1, (99,15), base 0, goes to (98,15), base 0, with level 10000; the card could cite this row. In the second case filtration 15 is rightly not in the list. Filtration 8 is rightly not in either list, because the table leaves the double of h_2x_{95,7} open. The other fields are standard: convergence, finiteness, 2 raises the filtration, exactness. The field `rows` is the card tables-98 with the card M1h2.

In Lean (`TopCell.lean`, `Lifts.lifts`, fingerprint `47cf73e43078`):

```lean
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*In the listed filtrations every element comes from the top cell*, up to elements of higher filtration (table).

</details>

## `j-table-47`

The lines of the stem 47; the table leaves none open, in the stem or into it.

- Kind: table
- Used in: `twoPrimary_stableStem_47`, `stableStem_47`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 47 and 48
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The 23 rows agree with the file as multisets; nothing is open in 47 or 48. Ten classes are left, order 2^10 = 2^3*4*32, as printed.

In Lean (`JStems.lean`, `jTable47`, fingerprint `c53d49f1b018`):

```lean
def jTable47 : JTable where
  stem := 47
  rows := [(5, .permanent), (6, .hit 2), (7, .hit 2), (8, .permanent), (8, .permanent),
    (10, .permanent), (13, .permanent), (13, .supports 2), (14, .supports 2), (15, .supports 2),
    (16, .supports 2), (16, .supports 4), (17, .hit 2), (17, .supports 2), (18, .hit 2),
    (18, .supports 3), (19, .supports 3), (20, .permanent), (21, .hit 4), (21, .permanent),
    (22, .permanent), (23, .permanent), (24, .permanent)]
  lifts := [5, 8, 13, 24]
  doubles := [(10, 3)]
  start := 20
  length := 5
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`47`. All lines are lines of the table.

</details>

## `j-table-51`

The lines of the stem 51; the table leaves none open, in the stem or into it.

- Kind: table
- Used in: `twoPrimary_stableStem_51`, `stableStem_51`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 51 and 52
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The 12 rows agree with the file; nothing is open in 51 or 52. Seven classes are left, order 2^7 = 2*8*8, as printed.

In Lean (`JStems.lean`, `jTable51`, fingerprint `de35c319add4`):

```lean
def jTable51 : JTable where
  stem := 51
  rows := [(5, .permanent), (6, .permanent), (7, .hit 2), (8, .permanent), (9, .permanent),
    (12, .supports 4), (15, .supports 2), (16, .supports 2), (17, .hit 3), (25, .permanent),
    (26, .permanent), (27, .permanent)]
  lifts := [8, 9, 27]
  doubles := [(5, 1), (6, 3)]
  start := 25
  length := 3
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`51`. All lines are lines of the table.

</details>

## `j-table-63`

The lines of the stem 63; the table leaves none open, in the stem or into it.

- Kind: table
- Used in: `twoPrimary_stableStem_63`, `stableStem_63`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 63 and 64
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The rows agree with the file; nothing is open in 63 or 64. Eleven classes are left, order 2^11 = 2^2*4*128, as printed.

In Lean (`JStems.lean`, `jTable63`, fingerprint `0253e40acc27`):

```lean
def jTable63 : JTable where
  stem := 63
  rows := [(1, .supports 2), (2, .supports 2), (3, .permanent), (3, .supports 2), (4, .supports 2),
    (5, .supports 2), (6, .permanent), (6, .supports 2), (7, .permanent), (7, .supports 2),
    (7, .supports 4), (8, .hit 2), (8, .supports 3), (9, .hit 2), (9, .permanent),
    (9, .supports 3), (10, .supports 2), (10, .supports 3), (11, .supports 3), (11, .supports 4),
    (11, .supports 5), (12, .supports 3), (13, .supports 3), (14, .supports 3), (15, .supports 3),
    (15, .supports 4), (16, .hit 2), (16, .supports 3), (17, .supports 3), (18, .hit 4),
    (18, .supports 3), (19, .supports 4), (20, .supports 4), (21, .hit 4), (21, .supports 4),
    (22, .supports 4), (23, .supports 5), (24, .supports 3), (24, .supports 5), (25, .hit 2),
    (25, .supports 5), (26, .hit 2), (26, .permanent), (27, .permanent), (28, .permanent),
    (29, .hit 4), (29, .permanent), (30, .permanent), (31, .permanent), (32, .permanent)]
  lifts := [3, 7, 9, 32]
  doubles := [(6, 3)]
  start := 26
  length := 7
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`63`. All lines are lines of the table.

</details>

## `j-table-67`

The lines of the stem 67. The class in (67,5) that the table leaves open from d_7 on is a permanent cycle; this is from print. Nothing is open in the stem 68.

- Kind: table and print
- Used in: `twoPrimary_stableStem_67`, `stableStem_67`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 67 and 68: (67,5), base 0,1, level 9993, target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.69 (1) with its proof: tau Q_3 + tau n_1 is a permanent cycle
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The rows agree but for the one open line (67,5), base 0,1 = n_1 + Q_3, level 9993. By the file d_7 into (66,12), d_10 into (66,15) and d_29 into (66,34) are still possible; the title of Lemma 5.69 (1) and Table 9 speak of d_6 only, but the proof says that d_6 is the only case left and ends with "is a permanent cycle", so all pages are covered.

In Lean (`JStems.lean`, `jTable67`, fingerprint `79fdf9195be2`):

```lean
def jTable67 : JTable where
  stem := 67
  rows := [(5, .permanent), (5, .supports 2), (6, .permanent), (6, .permanent), (7, .hit 3),
    (8, .permanent), (9, .hit 4), (9, .supports 3), (10, .hit 2), (11, .hit 2), (11, .permanent),
    (12, .hit 2), (14, .hit 3), (14, .hit 7), (15, .hit 2), (16, .hit 2), (17, .hit 5),
    (20, .supports 4), (23, .supports 2), (24, .supports 2), (25, .hit 3), (33, .permanent),
    (34, .permanent), (35, .permanent)]
  lifts := [6, 8, 11, 35]
  doubles := [(5, 1)]
  start := 33
  length := 3
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`67`. That a class in the filtration $`5` is permanent is from print; all other lines are lines of the table.

</details>

## `j-table-83`

The lines of the stem 83. The class h_6 g + h_2 e_2 in (83,5), which the table leaves open from d_9 on, is a permanent cycle; this is from print. Nothing is open in the stem 84.

- Kind: table and print
- Used in: `twoPrimary_stableStem_83`, `stableStem_83`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 83 and 84: (83,5), base 0,1, level 9991, target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Burklund, Isaksen, Xu, Classical stable homotopy groups of spheres via F_2-synthetic methods, arXiv v1, Theorem 2.17 (p. 14) and Table 1 (p. 2)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The rows agree but for the one open line (83,5), base 0,1 = g h_6 + h_2 e_2, level 9991 (possible targets (82,14) and (82,42)). Theorem 2.17 gives a homotopy class detected by it, so every page is covered. I did not check the synthetic argument behind Theorem 2.17.

In Lean (`JStems.lean`, `jTable83`, fingerprint `d45c0f271833`):

```lean
def jTable83 : JTable where
  stem := 83
  rows := [(5, .permanent), (5, .supports 2), (6, .permanent), (7, .hit 3), (7, .permanent),
    (10, .permanent), (11, .permanent), (13, .permanent), (15, .supports 2), (16, .supports 2),
    (16, .supports 3), (17, .hit 2), (17, .supports 3), (18, .hit 2), (19, .hit 2),
    (19, .supports 4), (20, .hit 2), (22, .hit 3), (22, .hit 4), (23, .hit 2), (24, .hit 2),
    (25, .hit 4), (28, .supports 4), (31, .supports 2), (32, .supports 2), (33, .hit 3),
    (41, .permanent), (42, .permanent), (43, .permanent)]
  lifts := [7, 10, 11, 13, 43]
  doubles := [(5, 1), (6, 1)]
  start := 41
  length := 3
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`83`. That the class in the filtration $`5` is permanent is from print; all other lines are lines of the table.

</details>

## `j-table-87`

The lines of the stem 87. The table leaves three open: h_1^2 c_3 in (87,5) from d_11 on, x_{87,7} in (87,7) from d_7 on, and Delta h_1 H_1 in (87,10) from d_4 on. The first two are permanent cycles and the third has d_4 = 0 and supports a d_6 onto (86,16); this is from print. A d_9 of x_{87,7} or a d_11 of h_1^2 c_3 could only reach the same class of (86,16), which is gone by then. Nothing is open in the stem 88.

- Kind: table and print
- Used in: `twoPrimary_stableStem_87`, `stableStem_87`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 87 and 88: (87,5) level 9989, (87,7) level 9993, (87,10) level 9996, all with target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.77: d_7(x_{87,7}) = 0; Lemma 5.53: d_4(tau Delta h_1 H_1) = 0; Lemma 5.78: d_6(tau Delta h_1 H_1) = tau M Delta h_0^2 e_0; Table 5 for h_1^2 c_3 (used in the proof of Lemma 5.69); Table 1, row 87
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The rows are right; the claim in words and the sources need a correction for (87,10). Level 9996 of Delta h_1 H_1 means open from d_4 on, not from d_6 on: the file leaves d_4 into (86,14) (h_1 Delta^2 x) possible. This is settled by Lemma 5.53 / Table 7, d_4(tau Delta h_1 H_1) = 0, which the card does not cite; d_5 has no target ((86,15) supports a d_2); d_6 is Lemma 5.78. For x_{87,7} the file leaves d_7 into (86,14) and d_9 into (86,16): Lemma 5.77 excludes d_7, and the only class in (86,16) is the one hit by the d_6 of Delta h_1 H_1, so d_9 is 0; the card should say this. For h_1^2 c_3 only d_11 into (86,16) is possible; the class is in Table 5 as a permanent cycle (bracket of Lemma 6.31), and the target is gone anyway. *Since then:* The page d_4, Lemma 5.53 and the remark on d_9 and d_11 are added.

In Lean (`JStems.lean`, `jTable87`, fingerprint `8d19844a479c`):

```lean
def jTable87 : JTable where
  stem := 87
  rows := [(5, .permanent), (6, .permanent), (7, .permanent), (9, .permanent), (10, .supports 6),
    (11, .hit 2), (12, .permanent), (13, .permanent), (13, .supports 3), (15, .permanent),
    (15, .supports 2), (17, .supports 2), (18, .hit 2), (18, .hit 6), (19, .hit 2),
    (20, .supports 2), (21, .hit 3), (21, .hit 3), (21, .supports 2), (22, .hit 2),
    (22, .supports 2), (23, .hit 2), (23, .supports 4), (24, .supports 4), (27, .supports 4),
    (28, .hit 2), (30, .hit 4), (33, .hit 4), (36, .supports 4), (37, .hit 2), (38, .hit 2),
    (39, .supports 2), (40, .supports 2), (41, .hit 4), (41, .permanent), (42, .permanent),
    (43, .permanent), (44, .permanent)]
  lifts := [5, 6, 9, 12, 13, 15, 44]
  doubles := [(7, 2)]
  start := 41
  length := 4
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`87`. The lines (5, permanent), (7, permanent) and (10, supports 6) are from print, and so is the double of the class in the filtration $`7`; all other lines are lines of the table.

</details>

## `j-table-95`

The lines of the stem 95. The table leaves open whether h_2 g_3 in (95,5) (from d_11 on) and h_1 x_{94,8} in (95,9) (from d_7 on) are permanent, and whether p h_6 in (96,5) and Delta_1 g_2 in (96,8) hit something here. All four are permanent cycles; this is our conclusion. So sixteen classes are left.

- Kind: ours, from print and tables over C
- Used in: `twoPrimary_stableStem_95`, `twoPrimary_stableStem_95_or`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 95 and 96: (95,5), base 1, level 9989; (95,9), level 9993; (96,5), level 9989; (96,8), level 9997, all with target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: this atlas, proofs/stem-bounds.md §6 (h_2 g_3, h_1 x_{94,8}, p h_6) and proofs/stems-push.md §13 (Delta_1 g_2)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The table lines are right; the four additions are our own unrefereed arguments. The rows agree but for (95,5) base 1 and (95,9), and the levels are as cited. The notes do claim and argue all four: h_2 g_3 and h_1 x_{94,8} (only target (94,16), by d_11 and d_7; the file shows no other), p h_6 (d_11, d_14), Delta_1 g_2 (d_3, d_8, d_11). I found no gap by reading, but did not recompute the motivic tables; Delta_1 g_2 is the weakest (the notes name a machine row on d_4 of x_{99,7}[0] in C eta that they could not prove). `Splitting` has no field for `doubles`, and the theorem uses only `rows`, `lifts`, `start`, `length`. If a source of the stem 96 did hit something, the order would fall below 2^16.

In Lean (`JStems.lean`, `jTable95`, fingerprint `a37036b0303e`):

```lean
def jTable95 : JTable where
  stem := 95
  rows := [(5, .permanent), (5, .permanent), (6, .permanent), (7, .permanent), (7, .supports 2),
    (8, .supports 2), (8, .supports 2), (9, .permanent), (9, .supports 2), (10, .supports 2),
    (10, .supports 4), (11, .permanent), (11, .permanent), (13, .hit 4), (14, .hit 2),
    (15, .hit 2), (16, .permanent), (16, .permanent), (16, .supports 4), (18, .supports 2),
    (19, .permanent), (19, .supports 2), (21, .supports 2), (21, .supports 2), (22, .hit 2),
    (22, .hit 4), (22, .supports 2), (23, .hit 2), (23, .supports 2), (24, .supports 2),
    (24, .supports 2), (25, .hit 3), (25, .hit 3), (25, .supports 2), (25, .supports 2),
    (26, .hit 2), (26, .supports 2), (26, .supports 2), (27, .hit 2), (27, .supports 2),
    (27, .supports 4), (28, .supports 2), (28, .supports 4), (29, .supports 2), (30, .supports 2),
    (31, .supports 2), (31, .supports 4), (32, .hit 2), (32, .supports 2), (33, .supports 2),
    (34, .hit 4), (34, .supports 2), (35, .supports 2), (36, .supports 3), (37, .hit 4),
    (37, .supports 3), (38, .supports 3), (39, .supports 3), (40, .supports 3), (40, .supports 4),
    (41, .hit 2), (41, .supports 4), (42, .hit 2), (42, .supports 4), (43, .permanent),
    (44, .permanent), (45, .hit 4), (45, .permanent), (46, .permanent), (47, .permanent),
    (48, .permanent)]
  lifts := [11, 16, 19, 48]
  doubles := [(5, 1)]
  start := 43
  length := 6
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`95`. That the open classes in the filtrations $`5` and $`9` are permanent is ours, and so is that nothing else is hit; all other lines are lines of the table. The list `doubles` is that of the model.

</details>

## `j-lifts`

In the listed filtrations every element of the stem comes from the top cell of S/2, up to elements of higher filtration: stem 47: 5, 8, 13, 24; stem 51: 8, 9, 27; stem 63: 3, 7, 9, 32; stem 67: 6, 8, 11, 35; stem 83: 7, 10, 11, 13, 43; stem 87: 5, 6, 9, 12, 13, 15, 44; stem 95: 11, 16, 19, 48. The class h_1^2 c_3 in (87,5) has no such line in the table, since it is open there; the proof in print gives an element on it whose double is zero.

- Kind: table, and print for one class
- Used in: `twoPrimary_stableStem_47`, `stableStem_47`, `twoPrimary_stableStem_51`, `stableStem_51`, `twoPrimary_stableStem_63`, `stableStem_63`, `twoPrimary_stableStem_67`, `stableStem_67`, `twoPrimary_stableStem_83`, `stableStem_83`, `twoPrimary_stableStem_87`, `stableStem_87`, `twoPrimary_stableStem_95`, `twoPrimary_stableStem_95_or`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2, the seven stems and their listed filtrations: levels 0 to 2; no line for (87,5); S0_AdamsE2_ss.csv: all these classes but (87,5) are of level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 6.31 (an element detected by h_1^2 c_3) and Lemma 7.49 with its proof (its double is zero)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. In every listed filtration but (87,5) the lines of level 0 to 2 are as many as the classes left and span them, also in the filtrations with two classes ((47,8), (67,6), (95,11), (95,16)); sums of elements from S/2 come from S/2, so all combinations are covered. For (87,5) Lemma 6.31 gives an element of the bracket detected by h_1^2 c_3, and Lemma 7.49 shows that its double lies in tau alpha <nu_4, eta, 2>, which is zero without indeterminacy; so it has order 2 and comes from S/2. Lemma 6.31 should be cited too. *Since then:* Lemma 6.31 is added.

In Lean (`TopCell.lean`, `Lifts.lifts`, fingerprint `47cf73e43078`):

```lean
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*In the listed filtrations every element comes from the top cell*, up to elements of higher filtration (table).

</details>

## `j-tower`

The multiplications by 2 outside the image of J: stem 47: 10 to 13; stem 51: 5 to 6 to 9; stem 63: 6 to 9; stem 67: 5 to 6; stem 83: 5 to 6 to 7; stem 87: 7 to 9. Each reaches exactly the filtration named, and where one row ends and the next begins they speak of the same class. Two of them, 5 to 6 in the stems 67 and 83, are products with h_0 in Ext on a class that the table leaves open, so the file has no line for them; 7 to 9 in the stem 87 is from print.

- Kind: table and print
- Used in: `twoPrimary_stableStem_47`, `stableStem_47`, `twoPrimary_stableStem_51`, `stableStem_51`, `twoPrimary_stableStem_63`, `stableStem_63`, `twoPrimary_stableStem_67`, `stableStem_67`, `twoPrimary_stableStem_83`, `stableStem_83`, `twoPrimary_stableStem_87`, `stableStem_87`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (47,10) level 9997, (51,5) level 9999, (51,6) level 9997, (63,6) level 9997, (83,6) level 9999; S0_AdamsE2_basis.csv and S0_AdamsE2_relations.csv: h_0 times (67,5) and (83,5)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 15, row (87,7,45), and Remark 7.13; Table 15, row (63,6,33)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. All targets are of level 9000, in the filtration named. h_0(n_1 + Q_3) = h_0 n_1 + h_0 Q_3 is not 0 in (67,6); h_0 h_2 e_2 = 0, so h_0(g h_6 + h_2 e_2) = h_0 g h_6, the only class of (83,6), and the next row goes to h_0^2 g h_6, the class of (83,7) that is left. In 51 (51,6) and (51,9) have one class each, so the rows meet. For 87 the machine table supports the print: in S/2 the only class of (88,7) has a d_2 to h_4^2 Q_2 on the bottom cell, the only class of (87,9). The error in Table 15 that 2408.00987 reports concerns the stem 70, not the rows used here.

In Lean (`JSummand.lean`, `Hypotheses.tower`, fingerprint `5d3077343122`):

```lean
  tower : (filtration finite_S).Tower T.doubles
```

<details><summary>The comment in Lean</summary>

*The multiplications by $`2`* outside the image of $`J` (table).

</details>

## `odd-parts-c`

The odd parts of three stable stems: Z/3 in the stem 51; Z/5 + Z/9 + Z/49 + Z/43 in the stem 83, where the Z/5 is not in the image of J and the rest is; Z/3 + Z/5 + Z/23 in the stem 87, all in the image of J.

- Kind: print
- Used in: `stableStem_51`, `stableStem_83`, `stableStem_87`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 1.1.13 (image of J) and Theorem 1.1.14 (cokernel, in dimensions up to 3pq - 6), p. 5
- Source: Ravenel, Complex cobordism, 2nd ed., Table A3.4 (p. 369) and Table A3.5 (p. 370), the stems 51, 83 and 87
- Source: Isaksen, Wang, Xu, Stable homotopy groups of spheres (PNAS 2020), arXiv v1, Theorem 2.1 and Table 1, rows 51, 83 and 87 (pp. 4-5)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. 51: Z/3; 83: 9*49*43 from im J and Z/5 from alpha_1 beta_1^2; 87: 3*5*23. Tables A3.4 and A3.5 have nothing else in these stems. For p = 7 the first classes outside im J are in 82 and 93, for p >= 11 beyond 87. *Since then:* On 2026-12-28 the field that the stem is finite was removed from the structure; what is needed of it is a theorem now. The rest of the statement is unchanged.

In Lean (`WholeStems.lean`, `HasOddPart.odd`, fingerprint `c2001dfdd52c`):

```lean
  odd : Nonempty (oddPart G ≃+ O)
```

<details><summary>The comment in Lean</summary>

The odd part is $`O`.

</details>

## `table-66`

The lines of the stem 66, all from the table; seven rows for S -> S/2, in the filtrations 4, 8 and 11 with jump 1 and in 6, 10, 15 and 34 with jump 0; and the multiplications by 2 from 10 to 11 to 12. The two classes of (66,11) are one with a row for S -> S/2 and one that is twice an element. The table leaves open whether the class in (67,5) hits something from filtration 12 on; that it is a permanent cycle is from print.

- Kind: table and print
- Used in: `twoPrimary_stableStem_66`, `stableStem_66`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 66 and 67: (67,5), base 0,1, level 9993, target [NULL]; cofseq_S0__C2__S0.csv, stem 66, iC = 0 and 2; C2_AdamsE2_ss.csv, stems 66 and 67
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.69 (1) with its proof
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. All 23 lines and all seven image rows agree by program; the targets are permanent, independent and not hit, no line of S/2 in stem 67 is open, and the four rows of jump 0 are the page-2 images. The doubles are h_0-multiplications: (66,10)[1] = B_5+D_2', (66,11)[1] = h_0 times it, (66,12)[1] = h_0^2 times it, so source and target match; the class with the image row is the other one, [0] = h_0 D_2', to (66,12)[1] of S/2 with jump 1. The open (67,5)[0,1] = Q_3+n_1 is a permanent cycle by Lemma 5.69; the open row S/2 -> top cell from (67,5) has jump at least 6 and touches nothing used. Group (Z/2)^6 + Z/8 as in both tables.

In Lean (`TopCellStemsLow.lean`, `mapTable66`, fingerprint `e43f3cc2377e`):

```lean
def mapTable66 : StemTable where
  stem := 66
  rows := [(2, .supports 2), (3, .supports 2), (4, .permanent), (6, .permanent), (7, .hit 2),
    (7, .supports 2), (8, .permanent), (10, .permanent), (10, .supports 2), (11, .permanent),
    (11, .permanent), (12, .hit 3), (12, .permanent), (15, .permanent), (18, .supports 4),
    (21, .supports 2), (24, .hit 4), (25, .hit 2), (26, .hit 2), (27, .supports 2),
    (28, .supports 2), (29, .supports 2), (34, .permanent)]
  image := [(4, 1), (6, 0), (8, 1), (10, 0), (11, 1), (15, 0), (34, 0)]
  doubles := [(10, 1), (11, 1)]
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`66`, with the rows for $`S \to S/2`. All are lines of the table, but that nothing from the class in $`(67, 5)` hits this stem is from print.

</details>

## `table-72`

The lines of the stem 72 and eight rows for S -> S/2: in the filtrations 4, 5, 6, 8, 13, 15 and 35 with jump 0, in 11 with jump 1. The table also has a multiplication by 2 from (72,11) to (72,12); its target is hit, so the list does not have it. The class in (72,12) that the table calls permanent is hit by the d_5 of h_4 D_2 in (73,7), the only differential that the table leaves open; this is from print. In S/2 the table leaves open whether the class in (73,6), which lies over P h_1 h_6 in (72,6), hits something from filtration 13 on. It does not, since an element on P h_1 h_6 has order 2; this is from print too.

- Kind: table and print
- Used in: `twoPrimary_stableStem_72`, `stableStem_72`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 72 and 73: (72,12) level 9000, (73,7), base 0, level 9995, target [NULL]; cofseq_S0__C2__S0.csv, stem 72, iC = 0; C2_AdamsE2_ss.csv, stem 73: (73,6), base 0, level 9993
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.63: d_5(h_4 D_2) = tau^4 d_1 g^2; Lemma 7.30 with its proof: 2 <mu_9, 2, theta_5> = 0
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The table's own double 11 -> 12 should be mentioned. Lines and rows agree. By the relations d_1 g^2 = h_0^2 d_0 D_2 is the only class of (72,12), and the open (73,7)[0] is h_4 D_2. The table has a double (72,11) -> (72,12); with the d_5 its target is zero, so it says nothing, and the card should say so. The image row 11 -> (72,12)[1] survives the d_5 (argument below). The reduction of the open (73,6) of S/2 to Lemma 7.30 is right: a lift of an element of order 2 on P h_1 h_6 cannot have filtration 4 or 5, since those classes project with jump 0 to (72,4) and (72,5). h_1 x_{71,6} is zero classically: E_2 is zero at (72,7). Group (Z/2)^8 as in both tables. *Since then:* The multiplication in the table is named.

In Lean (`TopCellStemsLow.lean`, `mapTable72`, fingerprint `f45e3f481c25`):

```lean
def mapTable72 : StemTable where
  stem := 72
  rows := [(4, .permanent), (5, .permanent), (6, .permanent), (8, .permanent), (8, .supports 2),
    (9, .supports 4), (10, .supports 2), (11, .permanent), (12, .hit 5), (13, .permanent),
    (15, .permanent), (18, .supports 2), (18, .supports 4), (19, .hit 2), (20, .hit 2),
    (21, .hit 2), (21, .supports 4), (24, .hit 4), (26, .hit 3), (27, .supports 2),
    (28, .supports 2), (29, .supports 4), (34, .hit 2), (35, .permanent)]
  image := [(4, 0), (5, 0), (6, 0), (8, 0), (11, 1), (13, 0), (15, 0), (35, 0)]
  doubles := []
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`72`, with the rows for $`S \to S/2`. The line (12, hit 5) is from print, all others are lines of the table. That the images in the filtrations $`13` and higher are not hit in $`S/2` is from print too.

</details>

## `table-69`

The lines of the stem 69. One of the two classes of (69,9) is hit by the d_5 from (70,4), which the table leaves open; this is from print. A second open line of the stem 70, (70,14), base 1, has an unnamed target: it supports a d_4 onto (69,18), which the list has as hit.

- Kind: table and print
- Used in: `twoPrimary_stableStem_69`, `stableStem_69`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 69 and 70: (69,9), bases 0 and 1, level 9000; (70,4), base 0,1, level 9995; (70,14), base 1, level 9996; (69,18), base 0, level 4, all three with [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.61
- Source: Burklund, Isaksen, Xu, Classical stable homotopy groups of spheres via F_2-synthetic methods, arXiv v1, §1.2: Lemma 5.61 holds, a value in Table 8 of the paper before does not
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Add Burklund-Isaksen-Xu as a source. Lines agree; (70,14)[1] with d_4 and (69,18)[0] at level 4 are the only unmatched pair, so they belong together. The class hit in (69,9) is [0] = h_1 x_{68,8} or [0]+[1], never [1] = h_0 h_2 x_{66,7}: S/2 has d_5 from (70,4)[0] to (69,9)[0], and [1] has a nonzero image in S/2. Burklund-Isaksen-Xu say that the value in Table 8 is wrong but Lemma 5.61 is right; their new d_5(h_1 p_1) changes only the stems 70 and 71. Group (Z/2)^4 as in both tables. *Since then:* The source is added.

In Lean (`TopCellStemsLow.lean`, `table69`, fingerprint `9ba52a750f42`):

```lean
def table69 : TopCellTable where
  stem := 69
  rows := [(3, .permanent), (4, .permanent), (5, .hit 3), (6, .hit 3), (6, .supports 2),
    (7, .hit 3), (8, .supports 2), (8, .supports 3), (9, .hit 5), (9, .permanent),
    (10, .supports 2), (11, .permanent), (11, .supports 4), (13, .supports 3), (15, .supports 4),
    (18, .hit 4), (18, .hit 4), (19, .hit 2), (20, .hit 2), (21, .hit 2), (21, .hit 4),
    (22, .hit 2), (23, .hit 2), (24, .hit 2), (24, .supports 4), (25, .hit 2), (26, .hit 2),
    (27, .supports 2), (28, .supports 2), (29, .hit 4)]
  lifts := [3, 4, 9, 11]
  doubles := []
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`69`. The line (9, hit 5) is from print, all others are lines of the table.

</details>

## `table-73`

The lines of the stem 73. The class h_4 D_2 in (73,7) that the table leaves open supports a d_5; this is from print. Nothing is open in the stem 74.

- Kind: table and print
- Used in: `twoPrimary_stableStem_73`, `stableStem_73`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 73 and 74: (73,7), base 0, level 9995, target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.63: d_5(h_4 D_2) = tau^4 d_1 g^2
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The 22 lines agree, with the open (73,7)[0] = h_4 D_2 as the only one filled from print; it allows r >= 5, and Lemma 5.63 gives d_5. Nothing is open in the stem 74. Group (Z/2)^7 as in both tables ((Z/2)^5 and (Z/2)^2).

In Lean (`TopCellStemsLow.lean`, `table73`, fingerprint `880b680791ea`):

```lean
def table73 : TopCellTable where
  stem := 73
  rows := [(7, .permanent), (7, .permanent), (7, .supports 5), (8, .permanent), (9, .hit 3),
    (14, .permanent), (15, .hit 2), (16, .hit 2), (17, .permanent), (17, .supports 2),
    (18, .supports 2), (19, .supports 2), (20, .supports 4), (23, .supports 3), (26, .hit 4),
    (27, .hit 2), (32, .supports 2), (33, .hit 2), (34, .hit 2), (35, .hit 2), (36, .permanent),
    (37, .permanent)]
  lifts := [7, 8, 14, 17, 36, 37]
  doubles := []
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`73`. The line (7, supports 5) is from print, all others are lines of the table.

</details>

## `table-77`

The lines of the stem 77; the table leaves none open, in the stem or into it.

- Kind: table
- Used in: `twoPrimary_stableStem_77`, `stableStem_77`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 77 and 78
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The 39 lines agree, nothing is open in the stems 77 and 78, and all differentials from the stem 78 match the lines that are hit. Group (Z/2)^5 + Z/4 as in both tables.

In Lean (`TopCellStemsLow.lean`, `table77`, fingerprint `50f1ef053a8e`):

```lean
def table77 : TopCellTable where
  stem := 77
  rows := [(3, .permanent), (4, .hit 2), (5, .permanent), (6, .hit 3), (6, .permanent),
    (7, .hit 3), (7, .permanent), (7, .permanent), (7, .supports 2), (8, .hit 2), (8, .permanent),
    (8, .supports 2), (9, .hit 2), (9, .hit 4), (10, .hit 4), (11, .hit 4), (11, .supports 3),
    (12, .hit 2), (12, .permanent), (13, .hit 2), (13, .supports 2), (14, .hit 2),
    (14, .supports 3), (15, .supports 4), (16, .hit 3), (16, .supports 2), (17, .supports 2),
    (17, .supports 3), (18, .supports 2), (19, .supports 2), (19, .supports 4), (20, .supports 2),
    (21, .hit 3), (22, .hit 4), (25, .hit 4), (28, .supports 4), (31, .supports 2),
    (32, .supports 2), (33, .hit 3)]
  lifts := [3, 5, 7, 8, 12]
  doubles := [(6, 2)]
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`77`. All are lines of the table. That the class in the filtration $`3` comes from the top cell is from print.

</details>

## `table-80`

The lines of the stem 80. The class h_0 e_2 in (80,5) that the table leaves open supports a d_4; this is from print. Nothing is open in the stem 81.

- Kind: table and print
- Used in: `twoPrimary_stableStem_80`, `stableStem_80`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 80 and 81: (80,5), base 1, level 9996, target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.46: d_4(h_0 e_2) = tau h_1^3 x_{76,6}
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The 33 lines agree; (80,5)[1] = h_0 e_2 is the only open one and allows r >= 4, and h_1^3 x_{76,6} is the only class of (79,9). Nothing is open in the stem 81. Group (Z/2)^9 as in both tables ((Z/2)^8 and Z/2).

In Lean (`TopCellStemsLow.lean`, `table80`, fingerprint `da29c07e3d69`):

```lean
def table80 : TopCellTable where
  stem := 80
  rows := [(4, .permanent), (4, .supports 2), (5, .supports 2), (5, .supports 4), (6, .permanent),
    (6, .permanent), (7, .hit 2), (8, .hit 2), (9, .permanent), (9, .permanent), (10, .permanent),
    (12, .permanent), (13, .supports 2), (14, .supports 3), (14, .supports 3), (15, .hit 5),
    (16, .permanent), (16, .supports 2), (17, .supports 2), (19, .hit 4), (22, .supports 2),
    (22, .supports 4), (23, .hit 2), (24, .hit 2), (25, .hit 2), (25, .supports 4), (28, .hit 4),
    (30, .hit 3), (31, .supports 2), (32, .supports 2), (33, .supports 4), (38, .hit 2),
    (39, .permanent)]
  lifts := [4, 6, 9, 10, 12, 16, 39]
  doubles := []
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`80`. The line (5, supports 4) is from print, all others are lines of the table.

</details>

## `low-lifts`

In the listed filtrations every element of the stem comes from the top cell of S/2, up to elements of higher filtration: stem 69: 3, 4, 9, 11; stem 73: 7, 8, 14, 17, 36, 37; stem 77: 3, 5, 7, 8, 12; stem 80: 4, 6, 9, 10, 12, 16, 39. For the class h_3^2 h_6 in (77,3) the table leaves it open; in print, it detects the bracket <sigma^2, 2, theta_5>, and twice this bracket is zero.

- Kind: table, and print for one class
- Used in: `twoPrimary_stableStem_69`, `stableStem_69`, `twoPrimary_stableStem_73`, `stableStem_73`, `twoPrimary_stableStem_77`, `stableStem_77`, `twoPrimary_stableStem_80`, `stableStem_80`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2, the four stems: levels 0 to 2; only (77,3) has level 9995 with target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Proposition 7.16 and Remark 7.17; Table 10, row (77,40)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. By program, the targets of the rows from the top cell, together with the hit classes, span all permanent cycles in each listed filtration except (77,3); so the hypothesis holds for every linear combination. In (69,9) both classes have a row of jump 0, so it does not matter which is hit. For (77,3): h_3^2 h_6 detects <sigma^2, 2, theta_5>, and 2 sigma^2 = 0 and eta sigma^2 = 0, so Proposition 7.16 gives an element of order 2 detected by the only class there; Remark 7.17 names h_3^2 h_6. That eta sigma^2 = 0 is used in the paper's proof of Lemma 7.31.

In Lean (`TopCell.lean`, `Lifts.lifts`, fingerprint `47cf73e43078`):

```lean
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*In the listed filtrations every element comes from the top cell*, up to elements of higher filtration (table).

</details>

## `low-tower`

The only multiplication by 2 in the lists for the stems 69, 73, 77 and 80: in the stem 77 from the filtration 6 to 8. The table says only that the jump is at least 2; that the target is in the filtration 8 is from print.

- Kind: table and print
- Used in: `twoPrimary_stableStem_69`, `stableStem_69`, `twoPrimary_stableStem_73`, `stableStem_73`, `twoPrimary_stableStem_77`, `stableStem_77`, `twoPrimary_stableStem_80`, `stableStem_80`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (77,6), level 9998, target [NULL]; only one class of (77,8) is left
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 15, row (77,6,41): a hidden 2 extension from tau h_1 h_4 D_3 to h_0 x_{77,7}
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The statement is right, the cited rows alone do not give the target. Level 9998 with [NULL] at (77,6) says only that the jump is at least 2; the target is not named and could be zero or higher. Two ways close it: Isaksen-Wang-Xu, Table 15, has the hidden 2 extension from tau h_1 h_4 D_3 (77,6,41) to h_0 x_{77,7}, which is (77,8)[2]; or the line iC 0, (77,8)[2], level 5 (it goes to zero in S/2, so it is a double, of an element in filtration 3 or more) with low-lifts for 3, 5, 7, 8 and 12. The target is not hit: only [1]+[2] is. Add one of these to the sources; the kind is then "table and print". *Since then:* Table 15 is added, and the kind is now table and print.

In Lean (`TopCell.lean`, `Hypotheses.tower`, fingerprint `5d3077343122`):

```lean
  tower : (filtration finite_S).Tower T.doubles
```

<details><summary>The comment in Lean</summary>

*The multiplications by $`2`* (table).

</details>

## `e-invariant`

The e-invariant is a homomorphism of the 2-primary stem to a cyclic group of order 2^5, 2^3, 2^7, 2^3, 2^3, 2^4 and 2^6 in the stems 47, 51, 63, 67, 83, 87 and 95. It is not zero on the element of the highest filtration, 24, 27, 32, 35, 43, 44 and 48; that is the element of order 2 in the image of J. That it is injective on the whole image of J is proved in Lean.

- Kind: standard
- Used in: `twoPrimary_stableStem_47`, `stableStem_47`, `twoPrimary_stableStem_51`, `stableStem_51`, `twoPrimary_stableStem_63`, `stableStem_63`, `twoPrimary_stableStem_67`, `stableStem_67`, `twoPrimary_stableStem_83`, `stableStem_83`, `twoPrimary_stableStem_87`, `stableStem_87`, `twoPrimary_stableStem_95`, `twoPrimary_stableStem_95_or`
- Source: Adams, On the groups J(X), IV, Topology 5 (1966), Theorems 1.5 and 1.6
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 3.4.16 (b) (p. 92): the image of J is the subgroup spanned in E_infinity by the iterates of the periodicity operator, that is by these classes; Lemma 3.4.15 for the stem 63. Adams: the e-invariant maps the image of J onto the cyclic group; Theorem 1.1.13: the image of J has the same order, so the map is injective there
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The source fits; stem 63 is covered through Lemma 3.4.15, and the card should say how Adams and Ravenel combine. The deduction holds. (1) 3.4.16 (b) says which classes of E_infinity im J corresponds to. In 8k+3 these are the Pi_2-iterates of h_2, h_0 h_2, h_0^2 h_2 (Pi_2 raises the stem by 8, the filtration by 4), which gives 25-27, 33-35, 41-43 for k = 6, 8, 10; in 8k-1 they are Pi_n^i h_n h_0^(2^(n-1)-j), 0 < j <= n+1, which gives 20-24 for 47 (n=4, i=1), 41-44 for 87 (n=3, i=5), 43-48 for 95 (n=5, i=1) and 26-32 for 63 (n=6, i=0). (2) So the only class of the highest filtration (24, 27, 32, 35, 43, 44, 48; by the table there is one and nothing above it) detects an element of im J. (3) Adams: e'_R composed with J is onto Z/m(2s); im J has this order, by Theorem 1.5 itself in 51, 67, 83, and by Ravenel 1.1.13 (or 1.5.22) in 47, 63, 87, 95, where Theorem 1.6 alone leaves m(2s) or 2m(2s). So e'_R is injective on im J and not zero on that element. The 2-parts are 2^5, 2^3, 2^7, 2^3, 2^3, 2^4, 2^6, equal to the number of classes. Caution: 3.4.16 (b) as printed lists only odd i and says that the even ones are determined by 3.4.15; the stem 63 has i = 0, and there 3.4.15 gives the top class directly, Pi_4(h_0^15 h_5) = h_0^31 h_6 in filtration 32. The word "odd" looks like a slip (39 = 2^3 - 1 + 2*16 has i = 2 and is not reached by 3.4.15), so cite 3.4.15 as well. 3.4.21 (a) shows only that the top classes are not hit, not that they are permanent; the table gives that. 3.4.16 is stated in the book with references, not with a full proof. *Since then:* Lemma 3.4.15 is added to the sources, and how Adams and Ravenel combine.

In Lean (`JSummand.lean`, `Splitting.e_top`, fingerprint `ee6b59572d97`):

```lean
  e_top : ∀ y ∈ (filtration finite_S).stage (T.start + T.length - 1), e y = 0 → y = 0

  e : S.Group →+ ZMod (2 ^ T.length)
```

<details><summary>The comment in Lean</summary>

*The $`e`-invariant is not zero on the element of the highest filtration* (standard).

</details>

## `j-steps`

The multiplications by 2 in the image of J: in the stems 47, 51, 63, 67, 83, 87 and 95 from each filtration to the next, from 20 to 24, 25 to 27, 26 to 32, 33 to 35, 41 to 43, 41 to 44 and 43 to 48. In each of these filtrations one class is left.

- Kind: table
- Used in: `twoPrimary_stableStem_47`, `stableStem_47`, `twoPrimary_stableStem_51`, `stableStem_51`, `twoPrimary_stableStem_63`, `stableStem_63`, `twoPrimary_stableStem_67`, `stableStem_67`, `twoPrimary_stableStem_83`, `stableStem_83`, `twoPrimary_stableStem_87`, `stableStem_87`, `twoPrimary_stableStem_95`, `twoPrimary_stableStem_95_or`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2, the seven stems: level 9999 from the first to the last but one of these filtrations; S0_AdamsE2_ss.csv: one line of level 9000 in each
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. In each filtration from `start` to `start + length - 1` there is exactly one line of level 9000, and above it the stem has no line at all. Each filtration but the last has exactly one line iC = 2, of level 9999 (jump 1), whose base is the class left there and whose diff is the class left in the next filtration, also where the base index changes (47: 20 to 21 to 22; 63: 26 to 27, 28 to 29 to 30; 87: 41 to 42; 95: 44 to 45 to 46). So each target is the class from which the next step starts, and `next` holds. The numbers of steps are 4, 2, 6, 2, 2, 3, 5. The top class has a line of level 0 (it comes from S/2), which agrees with order 2.

In Lean (`JSummand.lean`, `Splitting.jTower`, fingerprint `294a51c59caa`):

```lean
  jTower : (filtration finite_S).Tower T.steps

def steps : List (ℤ × ℤ) :=
  (List.range (T.length - 1)).map fun k : ℕ ↦ ((T.start : ℤ) + (k : ℤ), 1)
```

<details><summary>The comment in Lean</summary>

*The multiplications by $`2` in the image of $`J`* (table).

</details>

## `j-table-79`

The lines of the stem 79. The class x_1 in (79,5), which the table leaves open from d_3 on, supports a d_3, onto the class h_0^2 t_1 in (78,8), which the table lists as permanent. The class tau h_1^3 x_{76,6} in (79,9), permanent in the table, is hit by the d_4 of h_0 e_2 in (80,5), which the table leaves open. Both are from print. Nothing else is open in the stems 79 and 80.

- Kind: table and print
- Used in: `twoPrimary_stableStem_79`, `stableStem_79`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 79 and 80: (79,5) level 9997 and (80,5), base 1, level 9996, both with target [NULL]; (79,9) level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.16: d_3(x_1) = tau h_1 m_1; Lemma 5.46: d_4(h_0 e_2) = tau h_1^3 x_{76,6}
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. All 42 lines were compared by script: they agree with the levels of the table except (79,9), which is permanent there. (79,5) has level 9997 without a target, so its d_3 is open there and comes from print. (79,5) is x_1, base 1 of (80,5) is h_0 e_2, and (79,9) is h_0^2 h_2 x_{76,6}, which is the class h_1^3 x_{76,6} of the print. Both lemmas say what the card says; the d_4 follows because h_0 h_4 A detects sigma^2 theta_5 up to one term and nu sigma = 0. Burklund, Isaksen, Xu, Remark 3.17, use the same d_3(x_1). These two are the only open lines in the stems 79 and 80. Check by counting: with both differentials the orders are 2^7, 2^13 and 2^9 in the stems 78, 79 and 80, as in Table 1 of Isaksen, Wang, Xu. The target of the d_3 is h_0^2 t_1 in (78,8), which the table lists as permanent; the card could say so. *Since then:* The target of the d_3 is named.

In Lean (`JStems.lean`, `jTable79`, fingerprint `b60f3fec98fd`):

```lean
def jTable79 : JTable where
  stem := 79
  rows := [(3, .permanent), (5, .supports 3), (6, .hit 2), (7, .hit 2), (7, .permanent),
    (8, .permanent), (8, .permanent), (9, .hit 4), (10, .permanent), (11, .permanent),
    (13, .permanent), (14, .permanent), (15, .hit 2), (16, .supports 2), (17, .hit 3),
    (17, .hit 3), (17, .supports 2), (18, .hit 2), (18, .supports 2), (19, .hit 2),
    (19, .supports 4), (20, .supports 4), (23, .supports 4), (24, .hit 2), (26, .hit 4),
    (29, .hit 4), (29, .supports 2), (30, .supports 2), (31, .supports 2), (32, .supports 2),
    (32, .supports 4), (33, .hit 2), (33, .supports 2), (34, .hit 2), (34, .supports 3),
    (35, .supports 3), (36, .permanent), (37, .hit 4), (37, .permanent), (38, .permanent),
    (39, .permanent), (40, .permanent)]
  lifts := [3, 8, 10, 11, 13, 14, 40]
  doubles := [(7, 1)]
  start := 36
  length := 5
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`79`. The lines (5, supports 3) and (9, hit 4) are from print; all other lines are lines of the table.

</details>

## `j-lifts-79`

Stem 79: in the filtrations 3, 8, 10, 11, 13, 14 and 40 every element of the stem comes from the top cell of S/2, up to elements of higher filtration. For h_1 h_4 h_6 in (79,3) and for the class h_0 h_2 x_{76,6} in (79,8) the table does not say this; in print there are elements on them whose double is zero. (In the table twice the second class is the class in (79,9), but that one is hit.)

- Kind: table, and print for two classes
- Used in: `twoPrimary_stableStem_79`, `stableStem_79`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 79, iC = 2: (79,8), base 0, and (79,10), (79,11), (79,13), (79,14), (79,40), levels 0 and 1; (79,3) level 9993 with target [NULL]; (79,8), base 1, level 9999 to (79,9)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemmas 7.38 and 7.39 with their proofs: 2 <eta_4, 2, theta_5> = 0 and 2 nu alpha = 0 for alpha on h_4 A
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The table rows are as cited: level 0 in (79,8) base 0, (79,10), (79,11), (79,13) and (79,40), level 1 in (79,14). The proof of Lemma 7.39 gives an element nu alpha on h_0 h_2 x_{76,6} with 2 nu alpha = 0. The proof of Lemma 7.38 gives an element of <eta_4, 2, theta_5> on h_1 h_4 h_6 whose double is zero. This is enough for every element: the quotient in filtration 3 has order 2, and the one in filtration 8 is spanned by P h_6 c_0 (table) and h_0 h_2 x_{76,6} (print), so a sum of the two lifts covers each class. Cite the proofs, as the card does: the bare words "no hidden 2 extension" (Definition 2.10) are weaker. The proof of 7.38 uses 7.39 in its last step. The table is consistent: (80,3) of S/2 is open from d_7 on and (80,6) of S/2 is open to the top cell from jump 2 on, which fits a hit of (79,8).

In Lean (`TopCell.lean`, `Lifts.lifts`, fingerprint `47cf73e43078`):

```lean
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*In the listed filtrations every element comes from the top cell*, up to elements of higher filtration (table).

</details>

## `e-invariant-79`

Stem 79: the e-invariant is a homomorphism of the 2-primary stem to a cyclic group of order 2^5, and it is not zero on the element of the highest filtration, 40.

- Kind: standard, one step ours
- Used in: `twoPrimary_stableStem_79`, `stableStem_79`
- Source: Adams, On the groups J(X), IV, Topology 5 (1966), Theorem 1.6
- Source: Ravenel, Complex cobordism, 2nd ed., Lemma 3.4.15 and Theorem 3.4.16 (b) (p. 92); Theorem 1.1.13. As printed, 3.4.16 (b) is for odd i, and here i = 2; that it holds here too is ours
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The claim is true and the Lean fields say it. The sources need a repair. Adams, Theorem 1.5 is for r = 3 mod 8; for 79 = 7 mod 8 only Theorem 1.6 applies. Its homomorphism maps the image of J onto Z/m(40), with 2-part 32. Ravenel's Theorem 3.4.16 (b) as printed takes Pi_n^i h_n h_0^(...) with i odd. The stem 79 is 15 + 2*32, so n = 4 and i = 2, which the printed text leaves to Lemma 3.4.15, and that lemma does not give it. This looks like a misprint in the parity or the index. The value at the top also follows without 3.4.16, by my own argument: let rho generate the 2-primary image of J, of order 32 (Theorem 1.1.13), with e(16 rho) not zero (Adams 1.6). By the lines, lifts and doubles of the other cards 4 rho lies in filtration 36, where the group is cyclic of order 32, so 16 rho is its element of order 2, in filtration 40. *Since then:* The places are corrected, and the kind.

In Lean (`JSummand.lean`, `Splitting.e_top`, fingerprint `ee6b59572d97`):

```lean
  e_top : ∀ y ∈ (filtration finite_S).stage (T.start + T.length - 1), e y = 0 → y = 0

  e : S.Group →+ ZMod (2 ^ T.length)
```

<details><summary>The comment in Lean</summary>

*The $`e`-invariant is not zero on the element of the highest filtration* (standard).

</details>

## `j-steps-79`

The multiplications by 2 in the image of J in the stem 79: from each filtration to the next, from 36 to 40. In each of these filtrations one class is left.

- Kind: table
- Used in: `twoPrimary_stableStem_79`, `stableStem_79`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 79, iC = 2: level 9999 from 36 to 39; S0_AdamsE2_ss.csv: one line of level 9000 in each
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The rows from 36, 37, 38 and 39 have level 9999. They are products with h_0: h_0^7 x_{79,29} to h_0^11 x_{79,29}. Each filtration from 36 to 40 has exactly one line of level 9000; the second line in (79,37), h_1 x_{78,36}, is hit by a d_4.

In Lean (`JSummand.lean`, `Splitting.jTower`, fingerprint `294a51c59caa`):

```lean
  jTower : (filtration finite_S).Tower T.steps

def steps : List (ℤ × ℤ) :=
  (List.range (T.length - 1)).map fun k : ℕ ↦ ((T.start : ℤ) + (k : ℤ), 1)
```

<details><summary>The comment in Lean</summary>

*The multiplications by $`2` in the image of $`J`* (table).

</details>

## `j-tower-79`

Stem 79: the multiplication by 2 from the filtration 7 to 8, on the class h_2 x_{76,6}. It is the only one outside the image of J.

- Kind: table
- Used in: `twoPrimary_stableStem_79`, `stableStem_79`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 79, iC = 2: (79,7) level 9999
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 1, row 79: (Z/2)^6 + Z/4
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. (79,7) base 0 has level 9999 with target base 1 in (79,8), the product h_0 h_2 x_{76,6}. Table 1 has 2^6 * 4 and the periodic part 32*3*25*11*41, which agrees with the theorem. Burklund, Isaksen, Xu say it directly: no classical hidden 2 extensions in the 79-stem, and one that is not hidden, to h_0 h_2 x_{76,6}. This is a good further source. The table also has the row (79,8) to (79,9), empty because (79,9) is hit; the card j-lifts-79 says so.

In Lean (`JSummand.lean`, `Hypotheses.tower`, fingerprint `5d3077343122`):

```lean
  tower : (filtration finite_S).Tower T.doubles
```

<details><summary>The comment in Lean</summary>

*The multiplications by $`2`* outside the image of $`J` (table).

</details>

## `table-23`

The lines of the stem 23, all from the table, and three rows for S -> S/2: in the filtrations 4 and 5 with jump 0, and on the class h_0^2 i in (23,9) with jump 1. For the other class of (23,9), P h_1 d_0, the table leaves the row open; an element there is a double, so its image is zero. The list of doubles is used in the model only.

- Kind: table
- Used in: `twoPrimary_stableStem_23`, `stableStem_23`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 23 and 24; cofseq_S0__C2__S0.csv, stem 23, iC = 0: (23,4), (23,5) level 10000, (23,9), base 1, level 9999; C2_AdamsE2_ss.csv, stems 23 and 24
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. All ten lines agree. The three rows go to c_0 h_4 [0] in (23,4), h_2 g [0] in (23,5) and h_0^2 (P d_0)[1] in (23,10). They lie in three filtrations, so they are independent; all are permanent and not hit in S/2. The row of jump 1 starts at base 1, h_0^2 i. Base 0 is h_1 P d_0 = P h_1 d_0, a different class; it is hit by a d_3 in S/2, and its row for S -> S/2 has level 9999 with no target. The card should mention this open row; it does no harm, since the element on it is a double by the card two-y-23. "The class of the image of J" is loose: Isaksen, Wang, Xu detect rho_23 by h_0^2 i + P h_1 d_0, others by h_0^2 i. Better: "on h_0^2 i". The kind says "table and print", but nothing here is from print. *Since then:* The claim and the kind are corrected.

In Lean (`TwoPrimary23.lean`, `table23`, fingerprint `a80e8ab78c2d`):

```lean
def table23 : StemTable where
  stem := 23
  rows := [(4, .permanent), (5, .permanent), (6, .permanent), (7, .supports 2), (8, .supports 2),
    (9, .permanent), (9, .permanent), (10, .permanent), (11, .permanent), (12, .permanent)]
  image := [(4, 0), (5, 0), (9, 1)]
  doubles := [(9, 1), (10, 1), (11, 1), (5, 1), (6, 3)]

  map : CofibreMap 23 table23.image G

  rows : HasRows map.X.E 23 table23.rows
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`23`. All lines are lines of the table; the target of the second double is from print. The rows for $`S \to S/2` are those with a named target.

</details>

## `e-invariant-23`

Stem 23: the e-invariant is a homomorphism of the 2-primary stem to a cyclic group of order 16, and there is an element z of filtration at least 9 with e(8z) not zero, a generator of the image of J.

- Kind: standard
- Used in: `twoPrimary_stableStem_23`, `stableStem_23`
- Source: Adams, On the groups J(X), IV, Topology 5 (1966), Theorem 1.6
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 1.1.13; Lemma 3.4.15 and Theorem 3.4.16 (b) (p. 92)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. 23 = 7 mod 8, so Theorem 1.6 is the right one, and the 2-part of 65520 is 16. Here Theorem 3.4.16 (b) applies as printed, with n = 3 and i = 1: the filtrations are 9 to 12. Bruner and Rognes state it in one line: Z/16 generated by an element of {h_0^2 i} with e equal to a generator. This is the shortest source.

In Lean (`TwoPrimary23.lean`, `Stem23Two.e_top`, fingerprint `245e6deeca8e`):

```lean
  e_top : e (8 • z) ≠ 0

  z_mem : z ∈ (filtration map.finite_X).stage 9
```

<details><summary>The comment in Lean</summary>

*It is not zero on $`8z`* (standard).

</details>

## `two-x-23`

Stem 23: twice an element x on h_2 g in (23,5) is detected by h_0 h_2 g in (23,6): there is an element y on it, or of higher filtration, with 2x - y of filtration at least 7. (The filtrations of x and y are not in the hypothesis and not needed. It says little alone; with the next one it says that 4x has filtration exactly 9.)

- Kind: table
- Used in: `twoPrimary_stableStem_23`, `stableStem_23`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 23, iC = 2: (23,5) level 9999
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The mathematics and the row are right: (23,5) to (23,6), level 9999, a product with h_0. The text is wrong in one place: h_4 c_0 lies in (23,4), not in (23,5). The only class in (23,5) is h_2 g, so x is an element on h_2 g, for example nu kappa-bar. The Lean structure has no field that puts x in filtration 5 or y in filtration 6; only the comments say so. This makes the hypotheses weaker and the theorem no less true: the proof uses only 2x - y and 2y. *Since then:* The class and the remark on the filtrations are corrected.

In Lean (`TwoPrimary23.lean`, `Stem23Two.two_x`, fingerprint `8728b2ffc4bf`):

```lean
  two_x : 2 • x - y ∈ (filtration map.finite_X).stage 7
```

<details><summary>The comment in Lean</summary>

*The first double*, from the filtration $`5` to $`6` (table: a product with $`h_0`).

</details>

## `two-y-23`

Stem 23: twice the element y on h_0 h_2 g in (23,6) is detected by P h_1 d_0 in (23,9), so it is not in filtration 10. This is a hidden extension; the table names no target for it.

- Kind: print
- Used in: `twoPrimary_stableStem_23`, `stableStem_23`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 15, first row: (23,6,13), tau h_0 h_2 g to P h_1 d_0
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 23, iC = 2: (23,6) level 9997, target [NULL]
- Source: Bruner, Rognes, The Adams spectral sequence for topological modular forms, Theorem 11.61 (23) (p. 461) with its proof (p. 468)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The first row of Table 15 is (23,6,13), tau h_0 h_2 g to P h_1 d_0, and classically this is h_0 h_2 g to P h_1 d_0. The table of Lin, Wang, Xu has jump 3 or more without a target, which fits. There is a short classical proof: 4 nu = eta^3 and eta^2 kappa-bar is detected by P d_0 in (22,8), so 4 nu kappa-bar is detected by h_1 P d_0. Bruner and Rognes print exactly this, with 2 nu kappa-bar on h_0 h_2 g. This should be added as a source. The hypothesis holds for every y on the class, since doubles of filtration 7 and more lie in filtration 10. *Since then:* The second source is added.

In Lean (`TwoPrimary23.lean`, `Stem23Two.two_y`, fingerprint `e6951986d68b`):

```lean
  two_y : 2 • y ∉ (filtration map.finite_X).stage 10
```

<details><summary>The comment in Lean</summary>

*The second double*, from the filtration $`6` to exactly $`9` (print).

</details>

## `table-45`

The lines of the stem 45 and four rows for S -> S/2: in the filtration 3, twice in 5 and in 9, all with jump 0.

- Kind: table
- Used in: `twoPrimary_stableStem_45`, `stableStem_45`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 45 and 46; cofseq_S0__C2__S0.csv, stem 45, iC = 0; C2_AdamsE2_ss.csv, stems 45 and 46
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. All eleven lines agree. The four rows go to h_3^2 h_5, d_0 h_5, h_1 g_2 and Delta h_1 g on the bottom cell, all permanent and not hit in S/2; the two in filtration 5 are different basis elements. Nothing is open in the stems 45 and 46 of the sphere. Four rows and the order 2^7 give the bound 2^3 for the doubles.

In Lean (`CompleteStems.lean`, `stem45`, fingerprint `d8f3afcb0907`):

```lean
def stem45 : StemTable where
  stem := 45
  rows := [(3, .permanent), (4, .permanent), (5, .permanent), (5, .permanent), (6, .permanent),
    (7, .permanent), (9, .permanent), (12, .supports 4), (15, .supports 2), (16, .supports 2),
    (17, .hit 3)]
  image := [(3, 0), (5, 0), (5, 0), (9, 0)]
  doubles := [(3, 1), (5, 1), (6, 1)]

  map : CofibreMap 45 stem45.image G

  rows : HasRows map.X.E 45 stem45.rows
```

<details><summary>The comment in Lean</summary>

The rows of the stem $`45`: Adams spectral sequence, $`S \to S/2`, doubles.

</details>

## `theta-45`

Stem 45: there is an element theta_{4.5}, on h_3^2 h_5 in (45,3), such that 4 theta_{4.5} is detected by h_0 h_5 d_0 in (45,6): it differs from an element w on this class by an element of filtration at least 7.

- Kind: print
- Used in: `twoPrimary_stableStem_45`, `stableStem_45`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, §2.1.2, the paragraph on the 45-stem after Definition 2.10 (p. 15); it is stated there without proof
- Source: Bruner, Rognes, The Adams spectral sequence for topological modular forms, pp. 460 and 463: the same extension, with references to Tangora (1970) and to Barratt, Jones and Mahowald, Theorem 3.3
- Source: Kochman, Stable homotopy groups of spheres, LNM 1423, Theorem 6.3.8 (pp. 160-161), with a proof: the group is Z/16 + (Z/2)^3; with the table this gives the extension
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The source says it word for word, without proof: 4 theta_{4.5} is detected by h_0 h_5 d_0, a hidden 4 extension. h_0 h_5 d_0 is the only class in (45,6), and the double to (45,7) starts there. Better sources exist. Bruner and Rognes, p. 460 and p. 463, name the hidden 4-extension from h_4^3 to h_0 h_5 d_0 and credit Tangora, Some extension questions in the Adams spectral sequence (Aarhus 1970), theorem on p. 583, and Barratt, Jones, Mahowald, Thm. 3.3; I did not see these two, they are not in the local files as far as I searched. Xu, Remark 3.3, has 4 alpha = 2 gamma with alpha on h_3^2 h_5 and gamma on h_5 d_0, also without proof. Kochman, Theorem 6.3.8, proves in another way that the stem is Z/16 + (Z/2)^3 with a generator D[45] on h_4^3 and 8 D[45] = nu C[42]; with the table this gives the hypothesis. Isaksen, Stable stems (1407.8418), is not in the local files. *Since then:* The two sources are added.

In Lean (`TwoPrimary45.lean`, `Stem45Two.four_theta`, fingerprint `67e951e2e3fd`):

```lean
  four_theta : 4 • theta - w ∈ (filtration map.finite_X).stage 7

  w_mem : w ∈ (filtration map.finite_X).stage 6
```

<details><summary>The comment in Lean</summary>

*$`4\theta_{4.5}` is detected by $`h_0h_5d_0`* (print).

</details>

## `two-w-45`

Stem 45: twice an element w on h_0 h_5 d_0 in (45,6) is detected by h_0^2 h_5 d_0 in (45,7), a product with h_0; so it is not in filtration 8.

- Kind: table
- Used in: `twoPrimary_stableStem_45`, `stableStem_45`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 45, iC = 2: (45,6) level 9999; S0_AdamsE2_ss.csv, stem 45: (45,7) level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. (45,6) has level 9999 with target h_0^2 h_5 d_0 in (45,7), a product with h_0 in Ext, and (45,7) is permanent and not hit. It holds for every w on the class. Xu, Remark 3.2, says that h_0^2 h_5 d_0 detects rho_15 theta_4, not zero, and credits Tangora; this confirms that the class survives.

In Lean (`TwoPrimary45.lean`, `Stem45Two.two_w`, fingerprint `3da1a8089093`):

```lean
  two_w : 2 • w ∉ (filtration map.finite_X).stage 8
```

<details><summary>The comment in Lean</summary>

*Its double has filtration exactly $`7`* (table: a product with $`h_0`).

</details>

## `odd-parts-d`

The odd parts of three stable stems: Z/3 + Z/9 + Z/5 + Z/7 + Z/13 in the stem 23; Z/9 + Z/5 in the stem 45, none of it in the image of J; Z/3 + Z/25 + Z/11 + Z/41 in the stem 79, all in the image of J.

- Kind: print
- Used in: `stableStem_23`, `stableStem_45`, `stableStem_79`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 1.1.13 (image of J) and Theorem 1.1.14 (cokernel), p. 5; Tables A3.4 (p. 369) and A3.5 (p. 370), the stems 23, 45 and 79
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 1, rows 23, 45 and 79
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Stem 23: the image of J has order 65520 = 16*9*5*7*13, and alpha_1 beta_1^2 gives Z/3. Stem 45: no image of J; x_45 with 3 x_45 = alpha_1 beta_3 gives Z/9, and alpha_1 beta_1 at 5 gives Z/5. Stem 79: the odd primes with p - 1 dividing 40 are 3, 5, 11 and 41, and the orders are 3, 25, 11 and 41; neither table has a line for 79. For the primes from 7 on the first class outside the image of J is beta_1 in the stem 82, so nothing is missing. All agrees with Table 1 of Isaksen, Wang, Xu. For the stem 23 the card could say that Z/3 is outside the image of J and the rest inside. *Since then:* On 2026-12-28 the field that the stem is finite was removed from the structure; what is needed of it is a theorem now. The rest of the statement is unchanged.

In Lean (`WholeStems.lean`, `HasOddPart.odd`, fingerprint `c2001dfdd52c`):

```lean
  odd : Nonempty (oddPart G ≃+ O)
```

<details><summary>The comment in Lean</summary>

The odd part is $`O`.

</details>

## `j-table-71`

The lines of the stem 71; the table leaves none open, in the stem or into it.

- Kind: table
- Used in: `twoPrimary_stableStem_71`, `stableStem_71`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 71 and 72
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Burklund, Isaksen, Xu, Classical stable homotopy groups of spheres via F_2-synthetic methods, arXiv 2408.00987, section 1.2: d_5(h_1 p_1), found by machine; it corrects Lemma 5.71 of Isaksen, Wang, Xu, and with it the order
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. All 33 lines of the Lean list agree with the table, compared by script, with no difference. No line of the stems 71 and 72 is open, so a differential into the stem 71 that the table leaves out, as in the stem 79, is not possible here. The class in (71,5) is h_1 p_1; the table has its d_5, with target in (70,10). This is the d_5(h_1 p_1) of Burklund, Isaksen, Xu, Section 1.2, and it contradicts Lemma 5.71 of Isaksen, Wang, Xu; cite Section 1.2 on this card. The order is 2^14: ten classes outside the image of J and four in it. Section 1.2 gives (Z/2)^5 + Z/4 + Z/8, order 2^10, for the first part, and the periodic part is Z/16. Table 1 of Isaksen, Wang, Xu has 2^6*4*8, one factor too many, and is corrected there. The proof of the d_5 is by machine only. *Since then:* The source of the d_5 is added.

In Lean (`TwoPrimary71.lean`, `jTable71`, fingerprint `fa9c3852ae4c`):

```lean
def jTable71 : JTable where
  stem := 71
  rows := [(3, .permanent), (4, .permanent), (5, .supports 5), (6, .permanent), (6, .supports 2),
    (7, .permanent), (9, .permanent), (10, .hit 2), (11, .permanent), (12, .hit 2),
    (12, .permanent), (13, .hit 4), (13, .permanent), (13, .supports 2), (14, .permanent),
    (14, .supports 2), (15, .permanent), (15, .supports 4), (16, .supports 4), (19, .supports 4),
    (20, .hit 2), (22, .hit 4), (25, .hit 4), (28, .supports 4), (29, .hit 2), (30, .hit 2),
    (31, .supports 2), (32, .supports 2), (33, .hit 4), (33, .permanent), (34, .permanent),
    (35, .permanent), (36, .permanent)]
  lifts := [3, 6, 7, 9, 11, 12, 15, 36]
  doubles := [(13, 1), (14, 1)]
  start := 33
  length := 4
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`71`. All lines are lines of the table. The list `doubles` has the longer tower only; the other double is a field of `Stem71Two`.

</details>

## `j-lifts-71`

Stem 71: in the filtrations 3, 6, 7, 9, 11, 12, 15 and 36 every element of the stem comes from the top cell of S/2, up to elements of higher filtration. For h_1 h_3 h_6 in (71,3) the table does not say this; in print there is an element on it whose double is zero.

- Kind: table, and print for one class
- Used in: `twoPrimary_stableStem_71`, `stableStem_71`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 71, iC = 2: (71,6), base 1, (71,7), (71,9), (71,11), (71,12), (71,15), base 1, and (71,36), levels 0 and 1; (71,3) level 9994 with target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 7.26 with its proof: 2 (sigma alpha + beta) = 0
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The rows are as cited: level 0 in (71,6) base 1, (71,7), (71,12), (71,15) base 1 and (71,36), level 1 in (71,9) and (71,11). Each of the eight filtrations has exactly one class left, so one element killed by 2 on the class is enough for every element. For (71,3) the proof of Lemma 7.26 gives this element: sigma alpha + beta, with double eta^2 sigma theta_5 + eta epsilon theta_5 = nu^3 theta_5 = 0. The element sigma alpha alone need not work. The lemma does not use the wrong d_5 of the stem 70. In S/2 the class (72,3) is open from d_6 on, which fits the open row.

In Lean (`TopCell.lean`, `Lifts.lifts`, fingerprint `47cf73e43078`):

```lean
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*In the listed filtrations every element comes from the top cell*, up to elements of higher filtration (table).

</details>

## `e-invariant-71`

Stem 71: the e-invariant is a homomorphism of the 2-primary stem to a cyclic group of order 16, and it is not zero on the element of the highest filtration, 36.

- Kind: standard, one step ours
- Used in: `twoPrimary_stableStem_71`, `stableStem_71`
- Source: Adams, On the groups J(X), IV, Topology 5 (1966), Theorem 1.6
- Source: Ravenel, Complex cobordism, 2nd ed., Lemma 3.4.15 and Theorem 3.4.16 (b) (p. 92); Theorem 1.1.13. As printed, 3.4.16 (b) is for odd i, and here i = 4; that it holds here too is ours
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The claim is true. 71 = 7 mod 8, so only Theorem 1.6 of Adams applies, not 1.5. The 2-part of the order is that of 8*18 = 144, which is 16. Theorem 3.4.16 (b) of Ravenel as printed takes i odd; the stem 71 is 7 + 4*16, so n = 3 and i = 4, and the text does not literally cover it, as for the stem 79. The filtrations 33 to 36 are those of Pi_3^4 on h_3, ..., h_0^3 h_3. By my own argument the value at the top follows from Adams 1.6, the order 16 and the other cards: 8G is generated by 8z and 8g, with z on Delta^2 h_2 g and g the generator of filtration 33. By the lift in filtration 15, 8z is a double in filtration 33, so 8 rho lies in the cyclic group of order 16 there, has order 2, and is its top element. *Since then:* The places are corrected, and the kind.

In Lean (`JSummand.lean`, `Splitting.e_top`, fingerprint `ee6b59572d97`):

```lean
  e_top : ∀ y ∈ (filtration finite_S).stage (T.start + T.length - 1), e y = 0 → y = 0

  e : S.Group →+ ZMod (2 ^ T.length)
```

<details><summary>The comment in Lean</summary>

*The $`e`-invariant is not zero on the element of the highest filtration* (standard).

</details>

## `j-steps-71`

The multiplications by 2 in the image of J in the stem 71: from each filtration to the next, from 33 to 36. In each of these filtrations one class is left.

- Kind: table
- Used in: `twoPrimary_stableStem_71`, `stableStem_71`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 71, iC = 2: level 9999 from 33 to 35; S0_AdamsE2_ss.csv: one line of level 9000 in each
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The rows from (71,33) base 1, (71,34) and (71,35) have level 9999. They are products with h_0, from h_0^2 x_{71,31} to h_0^5 x_{71,31}. The second line in (71,33), h_1 x_{70,32}, is hit by a d_4.

In Lean (`JSummand.lean`, `Splitting.jTower`, fingerprint `294a51c59caa`):

```lean
  jTower : (filtration finite_S).Tower T.steps

def steps : List (ℤ × ℤ) :=
  (List.range (T.length - 1)).map fun k : ℕ ↦ ((T.start : ℤ) + (k : ℤ), 1)
```

<details><summary>The comment in Lean</summary>

*The multiplications by $`2` in the image of $`J`* (table).

</details>

## `j-tower-71`

Stem 71: the multiplications by 2 from the filtration 13 to 14 to 15, on Delta^2 h_2 g.

- Kind: table
- Used in: `twoPrimary_stableStem_71`, `stableStem_71`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 71, iC = 2: (71,13), base 1, and (71,14), base 1, level 9999
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Both rows have level 9999 and are products with h_0: x_{71,13}, h_0 x_{71,13}, h_0^2 x_{71,13}. Here x_{71,13} is Delta^2 h_2 g in the print. All three classes are permanent and not hit, and the three classes match, as the field `next` asks.

In Lean (`JSummand.lean`, `Hypotheses.tower`, fingerprint `5d3077343122`):

```lean
  tower : (filtration finite_S).Tower T.doubles
```

<details><summary>The comment in Lean</summary>

*The multiplications by $`2`* outside the image of $`J` (table).

</details>

## `two-b-71`

Stem 71: twice an element b on h_6 c_0 in (71,4) is detected by tau h_1^2 p' in (71,6), so it is not in filtration 7. The element is one of the bracket <epsilon, 2, theta_5>, and its double is eta epsilon theta_5.

- Kind: table and print
- Used in: `twoPrimary_stableStem_71`, `stableStem_71`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 7.27 with its proof; Table 10, row (71,37)
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 71, iC = 2: (71,4) level 9998 to (71,6), base 1
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The row is (71,4) level 9998 to base 1 of (71,6), h_1^2 p', the only class left in filtration 6. The table has the relation c_0 h_5^2 = h_1 p', so h_1^2 p' = h_1 c_0 h_5^2 detects eta epsilon theta_5; it is permanent and not hit, so the filtration is exactly 6. Classically tau is 1. The Lean structure has no field that puts b in filtration 4, only a comment; the proof does not need it.

In Lean (`TwoPrimary71.lean`, `Stem71Two.two_b`, fingerprint `5e41d55b53b9`):

```lean
  two_b : 2 • b ∉ (filtration finite_S).stage 7
```

<details><summary>The comment in Lean</summary>

*Its double is not in filtration $`7`* (table and print): it is $`\eta\varepsilon\theta_5`, in filtration $`6`.

</details>

## `four-b-71`

Stem 71: four times the same element b is zero, because 2b = eta epsilon theta_5 and 2 eta = 0. Here theta_5 is chosen with 2 theta_5 = 0. The equation for 2b is in print, for the bracket; the step to 4b is ours.

- Kind: print, one step ours
- Used in: `twoPrimary_stableStem_71`, `stableStem_71`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 7.27, proof: 2 <epsilon, 2, theta_5> = <2, epsilon, 2> theta_5 = tau eta epsilon theta_5
- Source: Isaksen, Wang, Xu, Stable homotopy groups of spheres: from dimension 0 to 90, arXiv 2001.04511v3, Proposition 7.16 and Corollary 6.2: the choice of theta_5, and the bracket <2, epsilon, 2>
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. One element b has both properties, and in fact every element of <epsilon, 2, theta_5> has. For theta_5 with 2 theta_5 = 0 the product <2, epsilon, 2> theta_5 has no indeterminacy, because <2, epsilon, 2> is eta epsilon up to doubles, so 2b = eta epsilon theta_5 exactly. Changes of b inside the bracket are multiples of epsilon or theta_5 and are killed by 2. Then 4b = 2 eta epsilon theta_5 = 0. The card should say that theta_5 is chosen with 2 theta_5 = 0, and cite Proposition 7.16 and Corollary 6.2. The table alone does not give 4b = 0: it only says that some element on h_1^2 p' is killed by 2. *Since then:* The choice of theta_5 and its source are added.

In Lean (`TwoPrimary71.lean`, `Stem71Two.four_b`, fingerprint `b3ec1acc8d11`):

```lean
  four_b : 4 • b = 0
```

<details><summary>The comment in Lean</summary>

*Four times the element is zero* (print), since $`2\eta = 0`.

</details>

## `odd-parts-71`

The odd part of the stem 71: Z/27 + Z/5 + Z/7 + Z/13 + Z/19 + Z/37, all in the image of J.

- Kind: print
- Used in: `stableStem_71`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 1.1.13 (image of J) and Theorem 1.1.14 (cokernel), p. 5; Tables A3.4 (p. 369) and A3.5 (p. 370), the stem 71
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 1, row 71
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The odd primes with p - 1 dividing 36 are 3, 5, 7, 13, 19 and 37; the orders are 27, 5, 7, 13, 19 and 37. Neither table has a line for the stem 71, and for the primes from 7 on the first class outside the image of J is in the stem 82. Table 1 has 16*27*5*7*13*19*37. *Since then:* On 2026-12-28 the field that the stem is finite was removed from the structure; what is needed of it is a theorem now. The rest of the statement is unchanged.

In Lean (`WholeStems.lean`, `HasOddPart.odd`, fingerprint `c2001dfdd52c`):

```lean
  odd : Nonempty (oddPart G ≃+ O)
```

<details><summary>The comment in Lean</summary>

The odd part is $`O`.

</details>

## `table-74`

The lines of the stem 74, and the filtrations 8, 16 and 38, in which every element of the stem comes from the top cell of S/2. The table leaves nothing open in the stems 74 and 75.

- Kind: table
- Used in: `twoPrimary_stableStem_74`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 74 and 75
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (74,8), bases 0 and 1, (74,16) and (74,38), levels 0, 1 and 3
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. 24 of 24 lines agree. Nothing is open in the stems 74 and 75. Seven permanent lines give 2^7, the order of 4^3 and the periodic 2 in Table 1. Print agrees with the d_3 on P h_2 h_6 and with h_0 P h_2 h_6 permanent. The lifts are right: (74,8) base 0 has level 3 and base 1 level 0, (74,16) level 1, (74,38) level 0, so each basis class, hence each class, has an element killed by 2. Print supports filtration 8 independently: x_{74,8} detects theta_4 kappa_2 and 2 theta_4 = 0; h_0^2 P h_2 h_6 = h_1^2 P h_1 h_6 detects eta^2 times an element, and 2 eta = 0.

In Lean (`TwoPrimaryTwoTowers.lean`, `table74`, fingerprint `4832b44895ca`):

```lean
def table74 : TopCellTable where
  stem := 74
  rows := [(6, .permanent), (6, .supports 3), (7, .permanent), (8, .permanent), (8, .permanent),
    (9, .hit 4), (10, .hit 3), (11, .hit 2), (12, .hit 2), (13, .supports 2), (14, .permanent),
    (14, .supports 2), (15, .hit 4), (16, .permanent), (19, .hit 4), (22, .supports 4),
    (25, .supports 2), (28, .hit 4), (29, .hit 2), (30, .hit 2), (31, .supports 2),
    (32, .supports 2), (33, .supports 2), (38, .permanent)]
  lifts := [8, 16, 38]
  doubles := []
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`74`: lines of the table. That `doubles` is empty says nothing; the three doubles are fields of `Stem74Two`.

</details>

## `x-74`

Stem 74: twice an element x on the class that is left in (74,6), in print h_3 (Q_3 + n_1), and not in filtration 7, is in filtration 8 and not in 9, on x_{74,8}.

- Kind: table and print
- Used in: `twoPrimary_stableStem_74`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (74,6), base 1, level 9998 to (74,8), base 0
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 7.35
- Source: Burklund, Isaksen, Xu, Classical stable homotopy groups of spheres via F_2-synthetic methods, arXiv 2408.00987, Proposition 3.11: a shorter proof of the same extension
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Level 9998 is jump 2, from 6 to 8, target base 0. Burklund-Isaksen-Xu prove the same extension with a simpler argument that avoids fourfold brackets; it is worth adding as a source. Isaksen-Wang-Xu give the name x_{74,8} only up to a possible summand h_0^2 P h_2 h_6. This does no harm: base 0 occurs in either case. The Lean fields say what the claim says; the claim should say that x is not in filtration 7, as the field does. *Since then:* The filtration and the second source are added.

In Lean (`TwoPrimaryTwoTowers.lean`, `Stem74Two.two_x`, fingerprint `bdb930ab55e3`):

```lean
  two_x : 2 • x ∈ (filtration finite_S).stage 8

  x : S.Group

  x_not_mem : x ∉ (filtration finite_S).stage 7

  two_x_not_mem : 2 • x ∉ (filtration finite_S).stage 9
```

<details><summary>The comment in Lean</summary>

*The first double* (table), from the filtration $`6` to $`8`: not to $`7`.

</details>

## `y-74`

Stem 74: twice an element y on h_0 P h_2 h_6 in (74,7) is on h_0^2 P h_2 h_6 in (74,8).

- Kind: table
- Used in: `twoPrimary_stableStem_74`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (74,7) level 9999 to (74,8), base 1
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Level 9999 is jump 1, so this is multiplication by h_0 in E_infinity and holds for every y on the class. On the second group: 4y = 0 for some y is not proved in what I read. See the note on z-74.

In Lean (`TwoPrimaryTwoTowers.lean`, `Stem74Two.two_y_not_mem`, fingerprint `a5de115df147`):

```lean
  two_y_not_mem : 2 • y ∉ (filtration finite_S).stage 9

  y : S.Group
```

<details><summary>The comment in Lean</summary>

The second one, from the filtration $`7` to $`8`.

</details>

## `xy-74`

Stem 74: the doubles of x and y are on different classes of (74,8), so their difference is not in filtration 9 either.

- Kind: table
- Used in: `twoPrimary_stableStem_74`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (74,6), base 1, and (74,7): the targets are the bases 0 and 1
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The targets are base 0 and base 1 of (74,8), both permanent and not hit. The difference of the doubles is non-zero also if x_{74,8} is changed by h_0^2 P h_2 h_6. The Lean statement is right.

In Lean (`TwoPrimaryTwoTowers.lean`, `Stem74Two.two_sub_not_mem`, fingerprint `71db20e7bdfd`):

```lean
  two_sub_not_mem : 2 • (x - y) ∉ (filtration finite_S).stage 9
```

<details><summary>The comment in Lean</summary>

They are different.

</details>

## `z-74`

Stem 74: twice an element z on h_2 x_{71,13} in (74,14) is in filtration exactly 16, on d_0 g^3.

- Kind: table
- Used in: `twoPrimary_stableStem_74`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (74,14), base 0, level 9998 to (74,16), base 0
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Level 9998 is jump 2, from 14 to 16; print has the same extension, from Delta^2 h_2^2 g to e_0^2 g^2 = d_0 g^3. I tried to exclude the second group with tmf and it fails: in Figure 5.4 the stem 74 of tmf has only one class, in filtration 22, so tmf does not see d_0 g^3. What can be said: with b in <mu_9, 2, theta_5> (Table 10, on P h_1 h_6), e = eta^2 b is on h_0^2 P h_2 h_6 and 2e = 0. So 4y = 2(2y - e), and the question is only whether 2y - e has a part on the class of z. I found no printed statement on this.

In Lean (`TwoPrimaryTwoTowers.lean`, `Stem74Two.two_z`, fingerprint `d7c3133c5917`):

```lean
  two_z : 2 • z ∉ (filtration finite_S).stage 17

  z : S.Group

  z_mem : z ∈ (filtration finite_S).stage 14
```

<details><summary>The comment in Lean</summary>

*The third double* (table), from the filtration $`14` to exactly $`16`.

</details>

## `table-78`

The lines of the stem 78, and the filtrations 6, 9 and 13, in which every element of the stem comes from the top cell of S/2. The class h_0^2 t_1 in (78,8), permanent in the table, is hit by the d_3 of x_1 in (79,5), which the table leaves open. This is from print.

- Kind: table and print
- Used in: `twoPrimary_stableStem_78`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 78 and 79; (79,5), base 1, level 9997 with target [NULL]
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.16: d_3(x_1)
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (78,6), base 1, (78,9), bases 0 and 1, and (78,13), base 0, level 0
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. 38 lines; the only difference is (8, hit 3) in place of a third permanent line, as the card says. (79,5) is the only open line in the stems 78 and 79. The order is 2^7: seven permanent lines remain, and Table 1 has 2^3 and 4^2. The lifts are right: (78,6), both bases of (78,9), and (78,13) have level 0. Filtration 8 is rightly not in the list. One sentence of the card is wrong: h_0 e_2 in (80,5) is not open into the stem 78; its differential goes to the stem 79. Say that it does not enter here at all, or leave it out. *Since then:* The sentence on (80,5) is gone.

In Lean (`TwoPrimaryTwoTowers.lean`, `table78`, fingerprint `569ac2d8187b`):

```lean
def table78 : TopCellTable where
  stem := 78
  rows := [(2, .supports 2), (3, .supports 3), (4, .supports 3), (5, .supports 4), (6, .permanent),
    (6, .supports 2), (6, .supports 4), (7, .supports 2), (7, .supports 4), (8, .hit 3),
    (8, .permanent), (8, .permanent), (9, .permanent), (9, .permanent), (10, .permanent),
    (10, .supports 2), (11, .supports 2), (12, .supports 2), (13, .permanent), (13, .supports 3),
    (18, .hit 2), (18, .supports 3), (18, .supports 4), (19, .hit 2), (20, .hit 2),
    (21, .supports 4), (23, .hit 4), (24, .hit 4), (27, .hit 4), (30, .supports 3), (31, .hit 2),
    (32, .hit 2), (33, .hit 2), (34, .hit 2), (35, .hit 2), (36, .hit 4), (37, .hit 3),
    (38, .hit 3)]
  lifts := [6, 9, 13]
  doubles := []
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`78`. The line (8, hit 3) is from print; all others are lines of the table. That `doubles` is empty says nothing; the two doubles are fields of `Stem78Two`.

</details>

## `u-78`

Stem 78: there is an element u on h_1^2 x_{76,6} in (78,8), of filtration exactly 8, with 2u = 0.

- Kind: table
- Used in: `twoPrimary_stableStem_78`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (78,8), base 0, level 0
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Base 0 of (78,8) has level 0, so some u on this class comes from the top cell and 2u = 0. The class is permanent. It is not hit, and differs from h_0^2 t_1, base 1, which is hit by d_3(x_1). So u is not in filtration 9. The Lean proof uses only that one non-zero class of filtration 8 has an element killed by 2, which is what the source gives. Print has no hidden 2 extension on h_1^2 x_{76,6}.

In Lean (`TwoPrimaryTwoTowers.lean`, `Stem78Two.two_u`, fingerprint `13ec3a6125f9`):

```lean
  two_u : 2 • u = 0

  u : S.Group

  u_mem : u ∈ (filtration finite_S).stage 8

  u_not_mem : u ∉ (filtration finite_S).stage 9
```

<details><summary>The comment in Lean</summary>

*It is killed by $`2`* (table).

</details>

## `x-78`

Stem 78: twice an element x on h_0^6 h_4 h_6 in (78,8) is on h_0^7 h_4 h_6 in (78,9), so it is not in filtration 10.

- Kind: table
- Used in: `twoPrimary_stableStem_78`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (78,8), base 2, level 9999 to (78,9), base 1
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Jump 1: multiplication by h_0, true for every x. Not hidden by the card, but worth a word: in iC = 0 the line of (78,8) base 2 is itself open (level 9999, target [NULL]); this does not touch the double. No printed argument for 4x = 0 found. The bracket <2, theta_5, 8 rho_15> does not give x: it contains 0, and the Moss theorem does not apply because of the d_4 from (78,6) and (78,7). My own reduction, not in print and not checked by anyone: there is e in <16 rho_15, 2, theta_5> on h_0^7 h_4 h_6 with 2e = 0; eta e = mu_17 theta_5; since eta y is non-zero (Lemma 7.83), 4x = 0 holds exactly if mu_17 theta_5 = 0. I found no statement on mu_17 theta_5.

In Lean (`TwoPrimaryTwoTowers.lean`, `Stem78Two.two_x`, fingerprint `f90d0ce53937`):

```lean
  two_x : 2 • x ∉ (filtration finite_S).stage 10

  x : S.Group
```

<details><summary>The comment in Lean</summary>

*The first double* (table), from the filtration $`8` to exactly $`9`.

</details>

## `y-78`

Stem 78: twice an element y on e_0 A' in (78,10) is in filtration exactly 13, on h_1 x_{77,12} (in print M Delta h_1^2 h_3).

- Kind: table and print
- Used in: `twoPrimary_stableStem_78`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (78,10), base 1, level 9997 to (78,13), base 0
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 7.37
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Level 9997 is jump 3, from 10 to 13. Lemma 7.37 has the same source and target, with proof. The class (78,13) base 0 is h_1 x_{77,12} in the table, in print M Delta h_1^2 h_3; the card should give both names. *Since then:* Both names of the target are given.

In Lean (`TwoPrimaryTwoTowers.lean`, `Stem78Two.two_y`, fingerprint `c6ee788c13b1`):

```lean
  two_y : 2 • y ∉ (filtration finite_S).stage 14

  y : S.Group

  y_mem : y ∈ (filtration finite_S).stage 10
```

<details><summary>The comment in Lean</summary>

*The second double* (table), from the filtration $`10` to exactly $`13`.

</details>

## `table-81`

The lines of the stem 81, and the filtrations 5, 7, 8, 11, 13, 40 and 41, in which every element of the stem comes from the top cell of S/2. The table leaves nothing open in the stems 81 and 82.

- Kind: table
- Used in: `twoPrimary_stableStem_81`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 81 and 82
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (81,5), base 1, (81,7), (81,8), (81,11), (81,13), (81,40), (81,41), levels 0 and 1
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. 34 of 34 lines agree. There is no open line at all in the stems 81 and 82, so 'that concerns these lines' can go. Ten permanent lines give 2^10, as 2^3, 4, 8 and the periodic 2^2 in Table 1. Print has h_2 h_4 h_6 and Delta^2 p permanent. The lifts are right: levels 0 at 5, 8, 11, 13, 40, 41 and level 1 at 7, one permanent line each. *Since then:* The wording is corrected.

In Lean (`TwoPrimaryTwoTowers.lean`, `table81`, fingerprint `2fc2404384f8`):

```lean
def table81 : TopCellTable where
  stem := 81
  rows := [(3, .permanent), (4, .permanent), (5, .permanent), (5, .supports 2), (6, .supports 2),
    (7, .permanent), (8, .permanent), (9, .hit 3), (10, .hit 3), (10, .supports 5), (11, .hit 2),
    (11, .permanent), (12, .permanent), (13, .permanent), (15, .hit 3), (15, .supports 4),
    (18, .hit 2), (18, .hit 4), (19, .hit 2), (20, .hit 2), (21, .hit 4), (21, .supports 2),
    (22, .supports 2), (23, .supports 2), (24, .supports 4), (27, .supports 3), (30, .hit 4),
    (31, .hit 2), (36, .supports 2), (37, .hit 2), (38, .hit 2), (39, .hit 2), (40, .permanent),
    (41, .permanent)]
  lifts := [5, 7, 8, 11, 13, 40, 41]
  doubles := [(3, 1), (4, 1)]
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`81`: lines of the table. The list `doubles` has the longer tower only; the other double is a field of `Stem81Two`.

</details>

## `tower-81`

Stem 81: the multiplications by 2 from the filtration 3 to 4 to 5, on h_2 h_4 h_6.

- Kind: table
- Used in: `twoPrimary_stableStem_81`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (81,3) and (81,4), level 9999
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Both steps are multiplications by h_0. No printed argument for 8a = 0 found. Remark 7.17 is on h_2^2 h_4 h_6, in the stem 84, not on a. Lemma 6.27 says there are no multiples of 2 in the stem 81, but only in weight 43; a has weight 42. What can be said: with b in <eta_4, 2, theta_5> (Table 10, on h_1 h_4 h_6), eta^2 b is on h_1^3 h_4 h_6 = h_0^2 h_2 h_4 h_6 and is killed by 2. So 8a = 2(4a - eta^2 b), and the question is only whether 4a - eta^2 b, in filtration 6 or higher, has a part on the class of w.

In Lean (`TopCell.lean`, `Hypotheses.tower`, fingerprint `5d3077343122`):

```lean
  tower : (filtration finite_S).Tower T.doubles
```

<details><summary>The comment in Lean</summary>

*The multiplications by $`2`* (table).

</details>

## `w-81`

Stem 81: twice an element w on Delta^2 p in (81,12) is in filtration exactly 13.

- Kind: table
- Used in: `twoPrimary_stableStem_81`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (81,12), level 9999 to (81,13), base 0
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Jump 1: h_0 Delta^2 p is not zero in Ext by the relations, is permanent and not hit. Lemma 7.121 uses the same product, called tau Delta^2 h_1 d_1 there. The double holds for every w on the class.

In Lean (`TwoPrimaryTwoTowers.lean`, `Stem81Two.two_w`, fingerprint `0c1090da0d26`):

```lean
  two_w : 2 • w ∉ (filtration finite_S).stage 14

  w : S.Group

  w_mem : w ∈ (filtration finite_S).stage 12
```

<details><summary>The comment in Lean</summary>

*Its double* (table), in filtration exactly $`13`.

</details>

## `odd-parts-low`

The odd parts of the stems 1 to 62 (without 23, 45, 47 and 51), 64, 65, 75, 76, 84, 88 and 89, each as it stands in the statement of the theorem.

- Kind: print
- Used in: `stableStem_1`, `stableStem_2`, `stableStem_3`, `stableStem_4`, `stableStem_5`, `stableStem_6`, `stableStem_7`, `stableStem_8`, `stableStem_9`, `stableStem_10`, `stableStem_11`, `stableStem_12`, `stableStem_13`, `stableStem_14`, `stableStem_15`, `stableStem_16`, `stableStem_17`, `stableStem_18`, `stableStem_19`, `stableStem_20`, `stableStem_21`, `stableStem_22`, `stableStem_24`, `stableStem_25`, `stableStem_26`, `stableStem_27`, `stableStem_28`, `stableStem_29`, `stableStem_30`, `stableStem_31`, `stableStem_32`, `stableStem_33`, `stableStem_34`, `stableStem_35`, `stableStem_36`, `stableStem_37`, `stableStem_38`, `stableStem_39`, `stableStem_40`, `stableStem_41`, `stableStem_42`, `stableStem_43`, `stableStem_44`, `stableStem_46`, `stableStem_48`, `stableStem_49`, `stableStem_50`, `stableStem_52`, `stableStem_53`, `stableStem_54`, `stableStem_55`, `stableStem_56`, `stableStem_57`, `stableStem_58`, `stableStem_59`, `stableStem_60`, `stableStem_61`, `stableStem_62`, `stableStem_64`, `stableStem_65`, `stableStem_75`, `stableStem_76`, `stableStem_84`, `stableStem_88`, `stableStem_89`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 1.1.13 (image of J) and Theorem 1.1.14 (cokernel), p. 5; Tables A3.4 (p. 369) and A3.5 (p. 370); Theorem 1.1.14 covers the cokernel at 3 up to the stem 30, Table A3.4 the stems after it
- Source: Toda, Composition methods in homotopy groups of spheres, table of the stable stems up to 19
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 1, from the stem 20
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. All 60 odd parts in the statements are right. By script: the image of J from Theorem 1.1.13 for every odd prime, plus Tables A3.4 and A3.5, gives exactly the Lean groups, including the 33 with Unit, and Table 1 of Isaksen-Wang-Xu agrees in every stem. The Z/9 in the stem 75 is the element x_75 with 3 x_75 not zero, not the image of J, which is Z/3 there. The conclusions of all 60 whole-stem theorems agree with the product of the two parts. What is wrong is a citation: Table A3.3 is the table at the prime 2 and says nothing on odd parts; take it out here. Theorem 1.1.14 covers the cokernel at 3 only up to the stem 30, so from 31 on the source at 3 is Table A3.4; for 5 and larger primes it covers all these stems (at 7 the first class is in the stem 82). *Since then:* The places are corrected. On 2026-12-28 the field that the stem is finite was removed from the structure; what is needed of it is a theorem now. The rest of the statement is unchanged.

In Lean (`WholeStems.lean`, `HasOddPart.odd`, fingerprint `c2001dfdd52c`):

```lean
  odd : Nonempty (oddPart G ≃+ O)
```

<details><summary>The comment in Lean</summary>

The odd part is $`O`.

</details>

## `table-68`

The lines of the stem 68. The table gives the length of every differential into and out of it.

- Kind: table
- Used in: `twoPrimary_stableStem_68`, `stableStem_68`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 68 and 69
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The Lean list and the table agree line by line, with multiplicity. Three permanent classes are left, in 6, 7 and 13, so the order is 2^3, as in print. Nothing in stem 68 is open. In stem 69 only (69,18) is written without a known source; it is a class that is hit, not a possible source of a differential into 68.

In Lean (`TopCellStemsLow.lean`, `table68`, fingerprint `b75915ecfa87`):

```lean
def table68 : TopCellTable where
  stem := 68
  rows := [(4, .supports 3), (5, .supports 4), (6, .permanent), (7, .permanent), (7, .supports 7),
    (8, .hit 2), (8, .supports 2), (9, .supports 2), (10, .hit 2), (10, .supports 2), (11, .hit 3),
    (11, .supports 3), (12, .hit 2), (12, .supports 5), (13, .permanent), (13, .supports 2),
    (14, .supports 2), (15, .hit 4), (16, .hit 3), (19, .hit 4), (22, .supports 3), (28, .hit 4),
    (29, .hit 2), (30, .hit 2)]
  lifts := [6, 7, 13]
  doubles := []
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`68`. All lines are lines of the table. That the class in filtration $`7` comes from the top cell is from print.

</details>

## `lifts-68`

Stem 68: in the filtrations 6, 7 and 13 every element of the stem comes from the top cell of S/2, up to elements of higher filtration. For h_3 A' in (68,7) the table leaves this open; in print there is an element on it whose double is zero.

- Kind: table, and print for one class
- Used in: `twoPrimary_stableStem_68`, `stableStem_68`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (68,6), base 0, and (68,13), base 1, level 0; (68,7) level 9994 with target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 7.23 with its proof; Table 10 for the bracket
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Yes, Lemma 7.23 gives more than "no hidden extension". The class h_3 A' detects the bracket <sigma, kappa, tau eta theta_4.5>. An element of the bracket on this class has the double sigma <kappa, tau eta theta_4.5, 2>, and this is zero because the group that holds the second bracket is zero. So there is an element of filtration exactly 7 with double zero. The filtrations 6 and 13 have level 0 in the table. In each of the three filtrations only one class is left, so one such element is enough for the Lean statement. The card should name Table 10 beside the lemma. *Since then:* Table 10 is added to the sources.

In Lean (`TopCell.lean`, `Lifts.lifts`, fingerprint `47cf73e43078`):

```lean
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*In the listed filtrations every element comes from the top cell*, up to elements of higher filtration (table).

</details>

## `odd-parts-68`

The odd parts of the stems 68 and 84: Z/3, and Z/3 + Z/3.

- Kind: print
- Used in: `stableStem_68`, `stableStem_84`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorems 1.1.13 and 1.1.14; Tables A3.4 and A3.5
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 1, rows 68 and 84
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Table A3.4 has x_68 in stem 68, and alpha_1 gamma_2 and beta_1 beta_5 in stem 84, all of order 3. Table A3.5 has nothing at 5 in these stems. The image of J has no odd part there, because the stems are divisible by 4. IWX say 3 and 3^2, and nothing v_1-periodic. Theorem 1.1.14 reaches at the prime 3 only to stem 30, so it does not carry these two stems; at primes from 5 on it does reach them. *Since then:* On 2026-12-28 the field that the stem is finite was removed from the structure; what is needed of it is a theorem now. The rest of the statement is unchanged.

In Lean (`WholeStems.lean`, `HasOddPart.odd`, fingerprint `c2001dfdd52c`):

```lean
  odd : Nonempty (oddPart G ≃+ O)
```

<details><summary>The comment in Lean</summary>

The odd part is $`O`.

</details>

## `table-85`

The lines of the stem 85. The table gives the length of every differential into and out of it; nine classes are left. In (85,6) it has a d_9 whose target it names; print leaves this one open, so the order 2^9 rests on the machine table (print: 2^9 or 2^10).

- Kind: table
- Used in: `twoPrimary_stableStem_85`, `stableStem_85`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 85 and 86
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The Lean list and the table agree line by line, with multiplicity. Nine permanent classes are left, so the order is 2^9. The line (85,26), base 0, is a class that is hit by a source without a name; (86,22) is open only for long differentials; neither changes the count. Print does not settle the d_9: Theorem 5.68 and Table 9 say that it might be non-zero, and Table 1 leaves the orders 2^9 and 2^10. So 2^9 rests on the machine table, and the card should say this. *Since then:* The card says so now.

In Lean (`TwoPrimaryTwoTowers.lean`, `table85`, fingerprint `18220239a7db`):

```lean
def table85 : TopCellTable where
  stem := 85
  rows := [(3, .supports 2), (4, .supports 2), (5, .permanent), (5, .permanent), (5, .supports 2),
    (6, .supports 2), (6, .supports 9), (7, .permanent), (8, .hit 4), (9, .permanent),
    (10, .hit 2), (11, .hit 2), (11, .permanent), (13, .permanent), (14, .permanent),
    (14, .permanent), (15, .hit 3), (15, .hit 5), (16, .hit 2), (16, .hit 5), (16, .supports 2),
    (17, .hit 2), (17, .permanent), (17, .supports 2), (18, .hit 2), (18, .supports 2),
    (19, .supports 4), (20, .hit 3), (21, .supports 3), (23, .supports 4), (26, .hit 4),
    (26, .hit 4), (27, .hit 2), (28, .hit 2), (29, .hit 2), (29, .hit 4), (30, .hit 2),
    (31, .hit 2), (32, .hit 2), (32, .supports 4), (33, .hit 2), (34, .hit 2), (35, .supports 2),
    (36, .supports 2), (37, .hit 4)]
  lifts := [7, 9, 11, 14, 17]
  doubles := []
```

<details><summary>The comment in Lean</summary>

The lists for the stem $`85`: lines of the table. The classes in filtration $`7` and one of the two in $`14` come from the top cell by statements from print. That `doubles` is empty says nothing; the two doubles are fields of `Stem85Two`.

</details>

## `lifts-85`

Stem 85: in the filtrations 7, 9, 11, 14 and 17 every element of the stem comes from the top cell of S/2, up to elements of higher filtration. For h_2 h_4 Q_3 in (85,7) and for the class of (85,14), base 0, the table leaves this open. For (85,14), base 0: twice an element of filtration 14 lies in filtration 17, where one class is left; it goes to gamma g^3 in tmf, whose stem 85 is Z/2, so the double is zero. For (85,7): in print there is an element, and the possible classes of its double are excluded one by one, (85,9) by the table, (85,11) and Mg^2 by print, Delta^2 x and h_0 Delta^2 x by the cofibre of tau, (85,17) by tmf. The first and the last step are ours.

- Kind: table; ours, from print and tables, for two classes
- Used in: `twoPrimary_stableStem_85`, `stableStem_85`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (85,9), (85,11), (85,14), base 1, and (85,17), levels 0, 1 and 10; (85,7) level 9996 and (85,14), base 0, level 9997, with target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 7.45; proof of Lemma 7.90
- Source: Lin, Wang, Xu, Zenodo 14875701, tmf_AdamsE2_ss.csv, stem 85: one line of level 9000, in filtration 17
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The statement is true as far as I can see, but the reasons on the card are too short. That a row is missing in Tables 15 and 17 does not determine a multiplication. Filtration 14: for z there, 2z lies in filtration 17, and the only class left there goes to gamma g^3 in tmf, which is not zero. Stem 85 of tmf at 2 has only this class, so it is Z/2, and so 2z = 0 for EVERY z in filtration 14. Filtration 7: take beta = nu_4 {tau Q_3 + tau n_1}, which lives in weight 45. The table excludes (85,9) as the class of a double. Lemma 7.45 excludes (85,11) and Mg^2. The classes Delta^2 x and h_0 Delta^2 x have weight 44 and are not zero on the last page for the cofibre of tau, so they do not detect a multiple of tau, and beta is one after passing to weight 44. The class in 17 is excluded by tmf. So there is an element on h_2 h_4 Q_3 with double zero. The levels 0, 1 and 10 of the other classes are as the card says. To fix: give the tmf argument for 14, and the cofibre of tau and tmf for 7. *Since then:* The card has these arguments now, and the kind says that two steps are ours.

In Lean (`TopCell.lean`, `Lifts.lifts`, fingerprint `47cf73e43078`):

```lean
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*In the listed filtrations every element comes from the top cell*, up to elements of higher filtration (table).

</details>

## `u-85`

Stem 85: there is an element u in filtration exactly 5 with 2u = 0, on the class of base 0.

- Kind: table
- Used in: `twoPrimary_stableStem_85`, `stableStem_85`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (85,5), base 0, level 0
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The line has level 0, so an element on the class of base 0 (h_2 h_6 c_1) comes from the top cell and is killed by 2. The Lean fields say this. The class is permanent and nothing hits it.

In Lean (`TwoPrimaryTwoTowers.lean`, `Stem85Two.two_u`, fingerprint `5bb3928090d5`):

```lean
  two_u : 2 • u = 0

  u : S.Group

  u_mem : u ∈ (filtration finite_S).stage 5

  u_not_mem : u ∉ (filtration finite_S).stage 6
```

<details><summary>The comment in Lean</summary>

*It is killed by $`2`* (table).

</details>

## `x-85`

Stem 85: twice an element x on h_1 f_2 in (85,5) is on h_2 h_4 Q_3 in (85,7), so it is not in filtration 8. The atlas concludes this by an argument that nobody outside has checked; print and the table leave it open.

- Kind: ours
- Used in: `twoPrimary_stableStem_85`, `stableStem_85`
- Source: this atlas, entry classical_stable_pi_85; proofs/stems-push.md, section 4
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 17, the row (85,5,44): the possible extension
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (85,5), base 1, level 9998 with target [NULL]
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The double is ours: IWX put a question mark at it and the table leaves it open; I did not check that argument anew. The text of the entry has a true gap, because it does not say why 4x = 0. The gap can be closed in two ways, both mine and not refereed, so (Z/2)^6+Z/8 is excluded. FIRST WAY, without the double. Every class left in 85 has weight at least 44, and no class of weight 44 there is tau-torsion, so pi_{85,44} over C is the whole 2-primary stem 85. For the cofibre of tau pi_{85,44} is computed as (Z/2)^4+Z/4, so 4x goes to zero there, so 4x is a multiple of tau. By the lifts 4x is 0 or 2y. But 2y is on h_0 Delta^2 x, up to Mg^2 which is a multiple of tau, and h_0 Delta^2 x is not zero on the last page for the cofibre of tau, so 2y is not a multiple of tau. Hence 4x = 0. SECOND WAY, with the double. Take beta = nu_4 {tau Q_3 + tau n_1}, with eta beta = 0 (proof of Lemma 7.90) and 2 beta = 0 (card lifts-85). Write 2x = beta + a w + b eta z + c y + (filtration 14), with w on (85,9) and z on (84,10), 2w = 0. Multiply by eta; the left side is zero. The class h_1 w on (86,10) is permanent and not hit, so a = 0. The product eta^2 z has filtration at least 13 and weight 47, and no class of this weight lets it be on h_1 Delta^2 x, so its filtration is at least 15. The class h_1 Delta^2 x in (86,14), base 1, is permanent and not hit, so c = 0. So 4x = 0. Weights alone do not close the gap: over C it is not known that h_1 f_2 survives (possible d_10), so x may exist only in weight 44, the weight of Delta^2 x. IWX Table 1 lists only groups without an 8 for this stem, which agrees but is no proof. To fix: add the step 4x = 0 to the entry, and in Lean a hypothesis 4x = 0 (kind: ours) for the single group. *Since then:* The step 4x = 0 is now a theorem in Lean, from the first of the two ways (card ctau-85), and the entry of the atlas has it. A second argument (stems-push.md, section 4) shows that 2x is not 0, but not that it is on h_2 h_4 Q_3; so the claim of this card still rests on the first argument.

In Lean (`TwoPrimaryTwoTowers.lean`, `Stem85Two.two_x`, fingerprint `8d16002b5418`):

```lean
  two_x : 2 • x ∉ (filtration finite_S).stage 8

  x : S.Group
```

<details><summary>The comment in Lean</summary>

*The first double* (ours), from the filtration $`5` to exactly $`7`, on $`h_2h_4Q_3`.

</details>

## `odd-parts-80`

The odd parts of the stems 47: Z/3 + Z/9 + Z/5 + Z/7 + Z/13; 63: Z/3 + Z/5 + Z/17; 67: Z/3; 72: Z/3; and none in the stems 66, 69, 73, 77 and 80.

- Kind: print
- Used in: `stableStem_47`, `stableStem_63`, `stableStem_66`, `stableStem_67`, `stableStem_69`, `stableStem_72`, `stableStem_73`, `stableStem_77`, `stableStem_80`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorems 1.1.13 and 1.1.14; Tables A3.4 and A3.5
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 1, these rows
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The image of J by Theorem 1.1.13: 47 has 9, 5, 7 and 13; 63 has 3, 5 and 17; 67 has 3; the other six stems are not of the form 4k-1 and have no odd part in the image of J. Beside it Table A3.4 has one class of order 3 in 47 and one in 72, and nothing in 63, 66, 67, 69, 73, 77 and 80. Table A3.5 has nothing at 5 in any of the nine stems. IWX Table 1 agrees in all nine rows. In 47 the extra Z/3 splits off from Z/9 because the image of J is a direct summand, as Ravenel says after 1.1.13. The nine Lean hypotheses have these groups, with the trivial group Unit for "none". Theorem 1.1.14 does not reach these stems at 3 (only to 30); at 5 it reaches to 114 and at larger primes further, so there it does carry the claim. *Since then:* On 2026-12-28 the field that the stem is finite was removed from the structure; what is needed of it is a theorem now. The rest of the statement is unchanged.

In Lean (`WholeStems.lean`, `HasOddPart.odd`, fingerprint `c2001dfdd52c`):

```lean
  odd : Nonempty (oddPart G ≃+ O)
```

<details><summary>The comment in Lean</summary>

The odd part is $`O`.

</details>

## `odd-parts-85`

The odd part of the stem 85: Z/3 + Z/3.

- Kind: print
- Used in: `stableStem_85`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorems 1.1.13 and 1.1.14; Tables A3.4 and A3.5
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 1, row 85
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. 85 = 1 mod 4, so im J has no odd torsion. p = 3: Table A3.4 has exactly two elements in stem 85, <a1,a1,b2^3> = b1 mu and a1 b6/3, and its footnote says that all elements have order 3 unless otherwise indicated, so Z/3 + Z/3. p = 5: Table A3.5 has the stems 83 and 86, nothing in 85. p = 7: only b1 (82) and a1 b1 (93) near 85, by Thm 1.1.14 (range 246); p >= 11 starts far above. IWX Table 1 has 3^2 in the column of odd torsion, which by the caption is (Z/3)^2 (a cyclic group would be printed 9, as in stem 75), and no v1-periodic part. Open: the 3-primary table itself was not recomputed, and IWX probably take it from the same source, so these are not two independent witnesses. *Since then:* On 2026-12-28 the field that the stem is finite was removed from the structure; what is needed of it is a theorem now. The rest of the statement is unchanged.

In Lean (`WholeStems.lean`, `HasOddPart.odd`, fingerprint `c2001dfdd52c`):

```lean
  odd : Nonempty (oddPart G ≃+ O)
```

<details><summary>The comment in Lean</summary>

The odd part is $`O`.

</details>

## `ctau-85`

Stem 85: there is a homomorphism f from the 2-primary stem to the group of the cofibre of tau in the stem 85 and the weight 44. That group is killed by 4. For y on Delta^2 x in (85,13), the element f(2y) is not zero. Why f exists: the stem over C in the weight 44 is the whole 2-primary stem, and f is the map to the cofibre of tau. For tau from the weight 44 to 43 has as kernel a quotient of Ext^(0,86) = 0, and its cokernel lies in Ext^(1,86) = Z/2 on alpha_43, which supports a d_3; below the weight 43 these groups are zero. The tables agree: what is left over C in the stem 85 has weight at least 44, and what a power of tau kills is gone in the weight 44. So f is the edge map of the Adams-Novikov spectral sequence to Ext^(3,88).

- Kind: ours, from print and computed tables over C
- Used in: `twoPrimary_stableStem_85`, `stableStem_85`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 5.3.7 (b): d_3 on alpha_43
- Source: Isaksen, Wang, Xu, Zenodo 6987157, Adams-motivic-Einfty.csv, stem 85: weights and tau-torsion
- Source: Isaksen, Wang, Xu, Zenodo 6987227, algNovikov-machine.csv, stem 85, weight 44: a second computation of the group; without the class alpha_1^2 alpha_42, which this file omits, it is (Z/2)^3 + Z/4
- Source: Isaksen, Wang, Xu, Zenodo 6987227, algNovikov-Einfty.csv, stem 85, weight 44: D^2 x and D^2 h0 x, both from the bottom cell (B)
- Source: this atlas, data/ext/mod-tau-2.json, stem 85, weight 44: the classes that are left, with h_0 from filtration 13 to 14 (a test)
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2: (85,13), base 0, level 9999 to (85,14), base 1
- Source: this atlas, computed groups of the cofibre of tau, stem 85, weight 44: exponents 1, 1, 1, 1, 2 (a file of the computation, not in the repository)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. (1) f exists, and the reason on the card is right: the tau-free classes of stem 85 have weights 44 to 48, every tau-torsion class (weight w, killed by tau^k) has w-k >= 44, so none is left in weight 44; hence E_infinity in weight 44 injects into the classical one and hits all of it, and hidden tau-extensions cannot matter. This holds in each case of the unknown d10(h1 f2) and d9(tau x85,6): the possible survivors h1 f2, tau h1 f2, tau x85,6 all have weight >= 44, and the targets are in stem 84. The file leaves out some h1-periodic classes; P^10 h1^5 has weight 45 and is killed by tau. A better argument needs none of these tables: ker(tau: pi_{85,44} -> pi_{85,43}) is a quotient of Ext^{0,86} = 0, its cokernel embeds in Ext^{1,86} = Z/2 on alpha_43, and alpha_43 supports d3 = alpha_1^4 alpha_41 (Ravenel 5.3.7(b), t = 3 mod 4), so it does not lift; below weight 43 all Ext groups involved vanish. So pi_{85,44} is the whole 2-primary stem, i.e. every element has Adams-Novikov filtration >= 3 and f is the edge map to Ext^{3,88}. (2) 4T = 0 holds in two computations: g95-cmot.csv gives (Z/2)^4 + Z/4; the machine file of IWX has in weight 44 five surviving generators, in filtrations 6, 10, 13, 13, 14, where three of them (6, 10, 13) have double v0 v1^2 v2^5 v3^3[3-1] = Delta^2 h0 x and the other two have double 0, giving (Z/2)^3 + Z/4. The missing Z/2 is alpha_1^2 alpha_42 (filtration 42), which the IWX files omit; it is alpha_1-periodic, so it is not a double, as 2 alpha_1 = 0. My script finds the same agreement up to one such Z/2 in 308 of 336 bidegrees up to stem 89; 18 were not built and 10 differ, and I did not explain each of these. (3) f(2y) != 0 for EVERY y detected by Delta^2 x: f(y) is detected by Delta^2 x (cell B) in filtration 13; the ambiguity of y lies in filtration >= 14, so that of 2y lies in >= 15; f(2y) is detected by Delta^2 h0 x in filtration 14, which survives in the algebraic Novikov spectral sequence: the differentials from stem 86, weight 44, near it hit only filtrations 15 (d5 from h0^2 h6 i) and 16 (d2 from Delta^3 h3^2), and the d2 from filtrations 7 to 9 hit 9 to 11. M g^2 has weight 48, so in weight 44 it is tau^4 M g^2 and goes to 0. The same y has 2y of exact filtration 14, because h0 Delta^2 x = Delta^2 h0 x is an ordinary h0-product, and LWX has both classes of (85,14) permanent and not hit. So the fields y_mem, two_y and f_two_y hold for one y at once. Recommended change: give the argument with Ext^0 and alpha_43 as the reason for f, and keep the weights as a check; mention that Delta^2 h0 x is also the double of elements in filtrations 6 and 10 of T (harmless, since only 4T = 0 is used). Open: neither computation of T was rerun, and I do not know whether they are independent of each other's software or method; two_x and the order 2^9 are not part of this card and were not checked beyond the LWX lines. *Since then:* The argument with Ext^(0,86) and Ext^(1,86) and the second computation are from this reading; they are on the card now. When it was read, the structure in Lean had also the field two_y, that 2y is not in filtration 15; it is not needed and was removed. The card showed then the same fields but y_mem, which the note treats.

In Lean (`TwoPrimaryTwoTowers.lean`, `Stem85Two.f_two_y`, fingerprint `356c67fdcca6`):

```lean
  f_two_y : f (2 • y) ≠ 0

  T : Type

  f : S.Group →+ T

  four_T : ∀ t : T, 4 • t = 0

  y : S.Group

  y_mem : y ∈ (filtration finite_S).stage 13
```

<details><summary>The comment in Lean</summary>

*The second double is not zero there* (table): $`2y` is on $`\Delta^2h_0x`, in filtration $`14`, and this class comes from the bottom cell.

</details>

## `d1h6-95`

Stem 95: there is an element a on d_1 h_6 in (95,5) with 2a = 0. Reason: let kappa_1 be an element on d_1 in stem 32 with eta kappa_1 = 0 and 2 kappa_1 = 0, k an extension of it to the 32-fold suspension of S/2, and t in pi_63(S/2) an element over theta_5, on the class i(h_6) from the bottom cell (d_2(h_6) = h_0 h_5^2). Then a = k t. Since 2 on S/2 is i eta p, 2t = i(eta theta_5) and 2a = kappa_1 eta theta_5 = 0. k can be taken in filtration 4, on the class d_1 over the bottom cell, and t has filtration 1, so k t is on the product d_1 h_6 up to filtration 6. The filtration of a is exactly 5: the class is permanent and not hit.

- Kind: ours
- Used in: `twoPrimary_stableStem_95_or`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (95,5), base 0: level 9000, and stem 96 below filtration 5; S0_AdamsE2_ss.csv, stems 32 and 33; C2_AdamsE2_ss.csv, stems 33 and 63
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Ceta__S0.csv, iC = 2, (32,4): target base 0, level 2; C2_AdamsE2_ss.csv, stem 33
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Tables 5 and 10: h_6 d_1 detects the bracket <kappa_1, 2, theta_5>
- Source: this atlas, proofs/stems-push.md §21, the item on 95 (it states that an element on d_1 h_6 has order 2, without the reason)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. kappa_1 exists. The eta row says that an element on d_1 comes from C eta, so eta kills it. Stem 32 at 2 has the classes (32,2), (32,4), (32,6), (32,15), and all four rows for 2 have level 0, so elements of order 2 lie on each and 2 kills the whole stem; the choice with eta kappa_1 = 0 therefore also has 2 kappa_1 = 0. t exists. h_6[0] in (63,1) of S/2 is permanent and goes to (62,2) with a jump of 1, so p t is an element theta_5 on h_5^2. Any t with p t = theta_5 is on h_6[0], because S/2 has nothing else in (63,0) to (63,2). The card's words "the class over h_6" should read "the class i(h_6), from the bottom cell". The filtration step holds, and needs neither Moss nor a check of crossings. By duality k is an element of pi_33(S/2) with p k = kappa_1. It can be taken in filtration 4 on d_1[1]: this class is permanent and maps to d_1 with jump 0, and the correction needed to reach the chosen kappa_1 lies on (32,6) and (32,15), which lift to the permanent classes (33,6) and (33,15) of S/2. A composite of maps of filtration 4 and 1 is detected modulo filtration 6 by the product of their classes in Ext, here the class of k, which restricts to d_1 on the bottom cell, times i(h_6); this is d_1 h_6. The class is not hit (stem 96 starts in filtration 5), so the filtration is exactly 5. 2a = k(2t) = k i eta p t = kappa_1 eta theta_5 = 0, since 2 on S/2 is i eta p. Unmentioned, and worth adding to the card: that k can be taken in filtration 4 (the rows (33,4), (33,6), (33,15) of S/2), the row for eta, and a printed source: Isaksen, Wang, Xu list h_6 d_1 as detecting the bracket <kappa_1, 2, theta_5>, and k t is an element of this bracket. I did not see the order 2 itself in print. The Lean fields say no more than the claim. *Since then:* The claim now says that k has filtration 4, and that i(h_6) comes from the bottom cell; the row for eta and the printed bracket are added as sources, as the reader gave them.

In Lean (`TwoPrimary95.lean`, `Stem95Two.two_a`, fingerprint `131157c777a5`):

```lean
  two_a : 2 • a = 0

  a_mem : a ∈ (filtration finite_S).stage 5

  a_not_mem : a ∉ (filtration finite_S).stage 6
```

<details><summary>The comment in Lean</summary>

*It is killed by $`2`* (ours).

</details>

## `c-doubles-95`

Stem 95: an element c on h_2 g_3 in (95,5), a permanent class (the card j-table-95). 2c is on h_0 h_2 g_3 in (95,6), a product with h_0 that is not hit, so 2c is not in filtration 7. The next double 4c has filtration at least 11: the row of (95,6) for the multiplication by 2 has no target and jump at least 5. If the row is about one element on the class only, two of them differ by an element of filtration at least 7, whose double has filtration at least 11 by the cards d-double-95 and beta-95.

- Kind: table; ours
- Used in: `twoPrimary_stableStem_95_or`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, stem 95, iC = 2: (95,6), base 0, target [NULL], level 9995; S0_AdamsE2_ss.csv, (95,6), base 0: level 9000; S0_AdamsE2_basis.csv, (95,5) and (95,6)
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. 2c is on h_0 h_2 g_3 by the product in Ext, and stem 96 has nothing below filtration 5 that could hit (95,6). The row gives an element e on this class with 2e in filtration at least 11. The step from e to 2c is right: 2c - e is in F^7, which is generated by D, beta and F^11, because (95,8) and (95,10) leave nothing; 2D is in F^11 by the card d-double-95, and 2 beta is in F^10 = F^11. The card says "the rows of (95,7)"; it should name the card d-double-95. It depends on the card j-table-95 (ours): the table leaves h_2 g_3 open from d_11 on. I did not recheck that argument. The Lean fields say no more than the claim. *Since then:* The claim now names the card d-double-95.

In Lean (`TwoPrimary95.lean`, `Stem95Two.four_c_mem`, fingerprint `7f654cbda6f1`):

```lean
  four_c_mem : 2 • 2 • c ∈ (filtration finite_S).stage 11

  c_mem : c ∈ (filtration finite_S).stage 5

  two_c_not_mem : 2 • c ∉ (filtration finite_S).stage 7
```

<details><summary>The comment in Lean</summary>

*The second double* (table) has filtration at least $`11`.

</details>

## `d-double-95`

Stem 95: there is an element D on Delta h_1 h_3 h_6 in (95,7) with 2D = 0. The class is permanent, not hit, and the only one left in this filtration. Reason: let q in stem 32 be on Delta h_1 h_3, and z in the bracket <2, theta_4, theta_4, 2>; then z is a theta_5. Every element of <q, 2, theta_4> in stem 63 is divisible by 2; eta q z lies in <q, 2, theta_4> pi_32, and 2 pi_32 = 0, so eta q z = 0. By Moss, with d_2(h_6) = h_0 h_5^2, the bracket <q, 2, z> has an element D on the class, and 2D lies in q <2, z, 2> = eta q z + 2 q pi_63 = 0.

- Kind: ours, from print and a table
- Used in: `twoPrimary_stableStem_95_or`
- Source: this atlas, proofs/stem-95-two-groups.md §3, steps 1 to 5
- Source: Xu, arXiv 1410.6199v1, Theorem 1.2 (theta_4^2 = 0) and the proof of Lemma 4.4 (generators of the stem 33)
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Table 1; Table 10; Corollary 6.2; Lemma 7.19 (1); Theorem 2.16
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 32, 33, 62 and 63; (95,7), base 1: level 9000, and stem 96; S0_AdamsE2_relations.csv, (32,7) and (63,7): h_0 Delta h_1 h_3 = 0 and h_5 Delta h_1 h_3 = 0; cofseq_S0__C2__S0.csv, (63,6) and (63,9)
- Read again on 2027-01-02 by a fresh agent (claude-opus-5-6): **confirmed**. asked to refute it, with the argument at hand; no wrong step. 2D = 0 holds in the whole 2-primary stem, not only modulo the image of J. Brackets defined, indeterminacies and crossing differentials checked for each use of the theorem of Moss. The machine differentials of the table were not checked themselves, and the orders of stems-push.md §§13 and 21 were taken as given; this card does not use them, the list of two groups does. *Since then:* The reason for eta q z = 0 and the rows of the relations are on the card now, as the reader asked.

In Lean (`TwoPrimary95.lean`, `Stem95Two.two_D`, fingerprint `45f3ec1bdf19`):

```lean
  two_D : 2 • D = 0

  D_mem : D ∈ (filtration finite_S).stage 7

  D_not_mem : D ∉ (filtration finite_S).stage 8
```

<details><summary>The comment in Lean</summary>

*It is killed by $`2`* (ours), because $`\eta q\theta_5 = 0` for $`q` on $`\Delta h_1h_3`.

</details>

## `beta-95`

Stem 95: an element beta on h_1 x_{94,8} in (95,9). The class is permanent by the card h1x94-8 and not hit by the card h1x94-8-95, so the filtration of beta is exactly 9. (The theorem derives from the lines that 2 beta has filtration at least 11, because nothing is left in the filtration 10.)

- Kind: ours
- Used in: `twoPrimary_stableStem_95_or`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, (95,9) and (95,10)
- Source: this atlas, the cards h1x94-8, h1x94-8-95 and j-table-95
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. not hit can be read off the table: of the possible sources, (96,5) is open only from d_11 on and (96,6) is permanent. Both classes of (95,10) support differentials, so F^10 = F^11 and 2 beta is in F^11, as the card says. That the class is permanent (the table leaves a d_7 to (94,16) open) is ours; I read the card but did not redo the weight argument.

In Lean (`TwoPrimary95.lean`, `Stem95Two.β_mem`, fingerprint `c90a64de9b90`):

```lean
  β_mem : β ∈ (filtration finite_S).stage 9

  β_not_mem : β ∉ (filtration finite_S).stage 10
```

<details><summary>The comment in Lean</summary>

Its filtration.

</details>

## `exponent-102`

The 2-primary stem 102 is killed by 4: it is (Z/2)^7 + Z/4 by the conditional theorem twoPrimary_stableStem_102. That theorem does not use the list of the stem 95, but it uses the element beta.

- Kind: ours
- Used in: `twoPrimary_stableStem_95_or`
- Source: this atlas, TwoPrimary102.lean, twoPrimary_stableStem_102; proofs/stems-push.md §16; the atlas entry classical_stable_pi_102
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. no circle. From stem 95 the theorem uses the convergence, the element beta, the class of 2 beta and the product with sigma. It uses neither the order of stem 95, nor c, D or 4c, nor the list. In the library only the collecting file AtlasOfSpheres.lean names TwoPrimary95. The card two-beta-95 uses the table of stem 95 and Delta_1 g_2, not the list. The prose of §16, step 2, uses that twice an element of F^11 is twice an element of the image of J; this comes from the table, not from the list, and the Lean proof does not use it. The Lean field asks only that 4 kills a group T, which is weaker than the claim. The result stays conditional on x_{103,7} and h_3 Delta_1 g_2 being permanent, by arguments of ours that I did not redo.

In Lean (`TwoPrimary95.lean`, `Stem95Two.four_T`, fingerprint `b24f84a4a658`):

```lean
  four_T : ∀ t : T, 4 • t = 0
```

<details><summary>The comment in Lean</summary>

*The 2-primary stem $`102` is killed by $`4`*: `twoPrimary_stableStem_102`.

</details>

## `sigma-two-beta`

The multiplication by sigma from the stem 95 to the stem 102 does not kill 2 beta: 2 beta is on h_0 x_{95,10} in (95,11) by the card two-beta-95, and the product of this class with h_3 is not zero and not hit by the card h0h3x95-10, which rests on the cards x103-7 and h3-delta1-g2. The element beta is that of the card beta-95.

- Kind: ours
- Used in: `twoPrimary_stableStem_95_or`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__Csigma__S0.csv, iC = 2, (95,11), base 1: target base 0, level 9999; S0_AdamsE2_ss.csv, (102,12), base 0: level 9000
- Source: this atlas, the cards two-beta-95 and h0h3x95-10
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. 2 beta is on h_0 x_{95,10} in filtration 11, so sigma(2 beta) is on the class of (102,12), and it is not zero if that class is not hit. The table does not say this: level 9000 only means permanent, and the table leaves open a d_5 from (103,7) and a d_3 from (103,9), which end in exactly this place. Both are excluded only by our cards x103-7 and h3-delta1-g2, which this card reaches through h0h3x95-10; it would be better to name them here. The same beta may be used in both theorems: two elements on the class differ by an element of F^10 = F^11, whose double is in F^12, so every beta has its double on the same class. No circle: the inputs are tables and those cards, not the list for the stem 95. *Since then:* The claim now names the cards x103-7 and h3-delta1-g2.

In Lean (`TwoPrimary95.lean`, `Stem95Two.σ_two_β`, fingerprint `309deb1b3bd6`):

```lean
  σ_two_β : σ (2 • β) ≠ 0
```

<details><summary>The comment in Lean</summary>

*The double of `β` survives the multiplication by $`\sigma`* (ours): the product is on $`h_0h_3x_{95,10}`.

</details>

## `sigma-j-95`

The multiplication by sigma kills the image of J of the stem 95. Its elements are those of filtration at least 43, so the products have filtration at least 44 in the stem 102, and nothing is left there: the lines (102,48), (102,49) and (102,50) are hit by d_4, d_2 and d_2, and there are no others from 44 on.

- Kind: table
- Used in: `twoPrimary_stableStem_95_or`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 102 from the filtration 44 on, and stem 95 from 43 on
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. sigma has filtration 1, so the products are in F^44 of stem 102, where all three classes are hit. The rows for sigma agree: on each of the six classes there is an element that sigma kills. Six classes in F^43 fit Z/64. The Lean field is the claim.

In Lean (`TwoPrimary95.lean`, `Stem95Two.σ_J`, fingerprint `ac759c53eae3`):

```lean
  σ_J : ∀ y ∈ (filtration finite_S).stage 43, σ y = 0
```

<details><summary>The comment in Lean</summary>

*The image of $`J` goes to zero* (table): in the stem $`102` nothing is left in the filtrations from $`44` on.

</details>

## `order-counts`

The Adams spectral sequence of the sphere at 2, stems 91 to 125: for each stem the number N of classes in a basis of the page 2, the number a of lines with a known non-zero differential out of the class (level above 5000 with a target), and the number o of open lines (level above 5000, not 9000, with target [NULL]). The hypothesis: the total rank of all differentials out of the stem is at least a and at most a + o. The lines of level 9000 and the lines that are hit are permanent cycles, so they do not add to this rank; the known differentials are independent, sources and targets, the targets also modulo shorter ones. No argument of ours is used. Convergence to the 2-primary stem is a separate hypothesis of the theorem.

- Kind: table
- Used in: `twoPrimary_stem_order_bounds`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, all lines of the stems 91 to 125
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. A separate program finds the same N, a and o in all 35 stems, and the same 34 ranges. N also agrees with the atlas's own Ext table in all stems 1 to 125. Upper bound: the lines of a bidegree are linearly independent (checked, sums included), and the permanent and hit lines are permanent cycles, so at most a + o dimensions can support differentials; an open line that hits a class called permanent changes nothing here, since it is counted in o of its own stem. Lower bound: independent sources alone, as the card says, are not enough; the targets must be independent too. They are: in each bidegree the known targets of a d_r are independent modulo the lines hit by shorter differentials (checked, stems 1 to 125). Also, the total rank out of stem n+1 is the dimension of all boundaries in stem n, which is at least the number of hit lines there, and that number is never below a of stem n+1. So an earlier differential from an open line cannot lower the rank below a. A list as in HasRows always exists for a page 2 that is finite in the stem: take the ranks of the d_r out and in, and call the rest permanent. The known differentials out of stem n+1 match the hit lines of stem n in number, for each bidegree and length, with three exceptions, stems 69, 85 and 101: there one line is hit by a d_4 with source [NULL], and an open line of level 9996 lies in the right place of the next stem. In 101 this is (101,34) and the open line (102,30). It contradicts nothing; read literally it makes that open line a source, so the range of 101 would be 6 to 7 and that of 102 would be 7 to 9. Notation 3.5 says for [NULL] only that the value of diff is undetermined; it does not say that the differential may be zero. The range a to a + o holds in either reading. Test of the formula: for the stems 1 to 89 for which the stable-stem tables of the atlas give a group, the 2-primary order always lies in the range, and the range is a single number in most stems; 13 stems (51, 60-62, 70, 71, 82-87, 90) have no value there and were not compared. The atlas's sharper ranges for 91 to 124 lie inside the ranges here. The Lean text does not say more than the claim: it only says that some list with these counts exists, and does not tie it to the lines of the table. The conditions on filtration (at least 0) and length (at least 2) are harmless. *Since then:* The claim now says that the targets are independent as well. OrderInputs has the list as a parameter since then, for the second theorem; its statement for this list is the same.

In Lean (`TwoPrimaryOrders.lean`, `orderCounts`, fingerprint `5c303f6d0f6f`):

```lean
def orderCounts : List (ℤ × ℕ × ℕ × ℕ) :=
  [(91, 35, 18, 0), (92, 44, 11, 1), (93, 47, 27, 0), (94, 58, 12, 0), (95, 71, 39, 2),
    (96, 44, 16, 2), (97, 45, 18, 0), (98, 39, 20, 0), (99, 48, 12, 1), (100, 53, 23, 4),
    (101, 61, 21, 1), (102, 59, 32, 1), (103, 46, 17, 2), (104, 51, 20, 1), (105, 49, 24, 0),
    (106, 49, 19, 1), (107, 54, 24, 3), (108, 53, 20, 1), (109, 67, 28, 1), (110, 73, 32, 0),
    (111, 71, 29, 0), (112, 62, 26, 3), (113, 65, 26, 1), (114, 56, 28, 3), (115, 58, 17, 2),
    (116, 68, 27, 0), (117, 80, 32, 2), (118, 80, 38, 4), (119, 75, 29, 4), (120, 73, 32, 3),
    (121, 69, 33, 6), (122, 70, 26, 1), (123, 80, 37, 1), (124, 105, 37, 0), (125, 105, 61, 2)]

def CountedRows (E : StemSpectralSequence) (n : ℤ) (N a o : ℕ) : Prop :=
  ∃ L : List Row, HasRows E n L ∧ (∀ x ∈ L, x.2.Alive 2 ∧ 0 ≤ x.1) ∧ L.length = N ∧
    a ≤ L.countP (·.2.IsSource) ∧ L.countP (·.2.IsSource) ≤ a + o

def OrderInputs (E : StemSpectralSequence) (T : List (ℤ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ c ∈ T, CountedRows E c.1 c.2.1 c.2.2.1 c.2.2.2
```

<details><summary>The comment in Lean</summary>

*The counts* (table): the stem, the number of lines, the number of lines with a known differential out of the class, and the number of open lines.

</details>

## `settled-counts`

The counts of the card order-counts with 16 open lines settled. Seven of them support a differential: (102,30), a d_4, because the table says that (101,34) is hit by a d_4 without naming the source, and no other open line can be it; (92,4), g_3, a d_5 (print); (109,5), D_11, a d_5 (published tables for the cofibre of tau); (99,7), M_1 h_2, a d_7 or a d_8; (108,7), h_0 x_{108,6}, a d_4; (113,10), x_{113,10}, a d_6; (121,16), d_0 x_{107,12}, a d_4 (the last four ours). Nine lines are permanent cycles, all ours: h_2 g_3 (95,5), h_1 x_{94,8} (95,9), p h_6 (96,5), Delta_1 g_2 (96,8), x_{101,7} (101,7), x_{103,7} (103,7), h_3 Delta_1 g_2 (103,9), C_1 (106,6) and h_4 x_{105,15} + h_3^2 x_{106,14} (120,16). The length of a differential does not matter for the counts, only that it is not zero.

- Kind: table; print; ours
- Used in: `twoPrimary_stem_order_bounds_settled`
- Source: Isaksen, Wang, Xu, arXiv 2001.04511v3, Lemma 5.65: d_5(g_3) = h_6 d_0^2
- Source: Isaksen, Wang, Xu, Zenodo 6987227, the tables for the cofibre of tau: D_11 in stem 109
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, the 16 open lines, and (101,34)
- Source: this atlas, proofs/stem-bounds.md §6; proofs/stems-push.md §§11 to 14 and 18; scripts/tables/ext_published_ranges.py, SETTLED, PERMANENT and BY_WEIGHT
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The hypothesis stands as a conditional statement; I could not refute a line. One phrase is stronger than its source: "M_1 h_2, a d_8". Only "a d_7 onto e_0 g A or a d_8" is supported, as the card M1h2 says. The counts do not change. Counts: orderCounts agrees with my count in all 35 stems. All 16 lines are open in the table. The change to settledCounts is exactly +1 source and -1 open line in the stems 92, 99, 102, 108, 109, 113, 121 (seven), and only fewer open lines in 95 (2), 96 (2), 101, 103 (2), 106, 120 (nine). No other stem changes. (102,30): it is the only open line of stem 102. Filtration 30 has three lines: base "1,2" is hit by a d_2, base 2 has the known d_4 onto (101,34) base 1, base 0 is open. The lines in (102,31) and (102,32) are hit by a d_2, so no shorter differential can reach (101,34). Two independent classes are hit there and one has a named source, so the rank of the d_4 is 2. The source is base 0 or base 0 plus base 2; the count is the same. (92,4): the lemma line reads d_5(g_3) = h_6 d_0^2, and (91,9) base 0 is d_0^2 h_6, level 9000. (109,5): the line for DD11 has d_5 = D h1 h6 g in weight 57; its classical target h_1 Delta h_6 g, (108,10) base 0, has level 9000, so it is not hit earlier, and the differential passes to the classical sequence. (108,7): (108,8) of C2 has one class, with a d_5 onto (107,13) in the table; the lemma of §12 reads correctly to me. (113,10): the names fit. In CW_2_A_eta base 3 of (113,10) has a d_6 onto base 3 of (112,16), which is hit at level 6 and not before. The basis file of this complex is empty on the disk. That base 3 is the image of x_{113,10} I infer from the order of the bases (bottom-cell classes come last, as in C2 and Csigma) and from x_{113,10} being an indecomposable generator, so not a multiple of h_1; I did not rebuild the basis. Which class of (112,16) is hit does not matter here. (121,16): base 1 is d_0 x_{107,12}. In C2 its image is base 2, with d_4 onto base 3, the image of x_{120,20}, not hit before; in Csigma base 2 has a d_4 onto base 2. Both tables agree with the note. (120,16): "0,1" is h_4 x_{105,15} + h_3^2 x_{106,14}. The table leaves a d_7 onto h_0 x_{119,22} (119,23) and targets in the filtrations 57 to 60, the image of J. The d_7 is excluded only by the weight argument, which uses an entry of our own table of the cofibre of tau at (119,23) in weight 62 that nobody has published. I did not compute this again. Other permanent lines: the targets that the table leaves are the ones that the notes treat, apart from the high filtrations of the image of J and of the mu family, which the notes mostly pass over in silence. From (103,7) and (103,9) there is also (102,30) base 0, by a d_23 or d_21; it has its own d_4, so it is gone. I saw no gap in the arguments for h_2 g_3, h_1 x_{94,8}, p h_6, x_{101,7}, x_{103,7} and C_1, but I read them and did not compute them again. h_3 Delta_1 g_2 is only as good as Delta_1 g_2. Dependences: the 16 lines are not independent. C_1 uses h_2 g_3 and h_1 x_{94,8}; h_3 Delta_1 g_2 uses Delta_1 g_2; x_{101,7} uses d_5(D_11). Contradictions: none found. The seven targets lie in seven different stems. They have level 9000, except x_{112,16}, which is open, and (101,34), which is recorded as hit. If x_{112,16} is hit it is a cycle, so the 3 open lines kept in stem 112 are one too many; this is only a wider range, not an error. Weakest point: that M_1 h_2 supports any differential at all. The table does not exclude that it is permanent; it rests on steps 1 to 5 of §11, with machine rows and a table modulo tau. Next: the row 2528046 for Delta_1 g_2 (d_4 = 0 in C eta, by naturality from CW_2_A_eta), and the weight 62 entry for (120,16). Not checked: the diagrams behind the machine rows, the tables over C and of the cofibre of tau (apart from the line DD11), the proof of Lemma 5.65, the steps of §11 in detail, the model in Lean. *Since then:* The claim now says a d_7 or a d_8 for M_1 h_2. The counts are the same.

In Lean (`TwoPrimaryOrders.lean`, `settledCounts`, fingerprint `0c54e5ff8679`):

```lean
def settledCounts : List (ℤ × ℕ × ℕ × ℕ) :=
  [(91, 35, 18, 0), (92, 44, 12, 0), (93, 47, 27, 0), (94, 58, 12, 0), (95, 71, 39, 0),
    (96, 44, 16, 0), (97, 45, 18, 0), (98, 39, 20, 0), (99, 48, 13, 0), (100, 53, 23, 4),
    (101, 61, 21, 0), (102, 59, 33, 0), (103, 46, 17, 0), (104, 51, 20, 1), (105, 49, 24, 0),
    (106, 49, 19, 0), (107, 54, 24, 3), (108, 53, 21, 0), (109, 67, 29, 0), (110, 73, 32, 0),
    (111, 71, 29, 0), (112, 62, 26, 3), (113, 65, 27, 0), (114, 56, 28, 3), (115, 58, 17, 2),
    (116, 68, 27, 0), (117, 80, 32, 2), (118, 80, 38, 4), (119, 75, 29, 4), (120, 73, 32, 2),
    (121, 69, 34, 5), (122, 70, 26, 1), (123, 80, 37, 1), (124, 105, 37, 0), (125, 105, 61, 2)]

def CountedRows (E : StemSpectralSequence) (n : ℤ) (N a o : ℕ) : Prop :=
  ∃ L : List Row, HasRows E n L ∧ (∀ x ∈ L, x.2.Alive 2 ∧ 0 ≤ x.1) ∧ L.length = N ∧
    a ≤ L.countP (·.2.IsSource) ∧ L.countP (·.2.IsSource) ≤ a + o

def OrderInputs (E : StemSpectralSequence) (T : List (ℤ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ c ∈ T, CountedRows E c.1 c.2.1 c.2.2.1 c.2.2.2
```

<details><summary>The comment in Lean</summary>

*The counts with $`16` open lines settled*: one by the table itself, two by other published sources, thirteen by arguments of ours.

</details>

## `capped-counts`

The counts of the card settled-counts with a cap: the last number of a stem m is at least the greatest number of the open lines of m that can support a non-zero differential. An open line of filtration s whose first undecided page is r hits a class of filtration at least s + r in the stem m - 1. As targets count the lines of level 9000, the settled permanent cycles and the open lines of the stem m - 1, and different differentials need different targets. Left out as targets: the image of J (arXiv 2105.02601v3, Remarks 1.3 and 1.4), what tmf sees, the target of a settled differential, and the classes that the list NOT_HIT excludes: in 116 the lines (116,20) and (116,21), in 120 the lines (120,21) and (120,24). For the caps of the stems 117 and 121 this is a conclusion about the sources: an open line whose targets are all excluded supports nothing. In 121 the settled differential is the d_4 onto (120,20). (106,54) is the class P^13 h_1^2. The caps: 3 of 4 in stem 100, 2 of 3 in 107, 2 of 3 in 112, 3 of 3 in 114, 2 of 2 in 115, 1 of 2 in 117, 4 of 4 in 118 and in 119, 2 of 2 in 120, 1 of 5 in 121, 1 of 1 in 104, 122 and 123, 2 of 2 in 125.

- Kind: table; print; ours
- Used in: `twoPrimary_stem_order_bounds_capped`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, the open lines of the stems 100 to 125 and the lines of the stem below; map_S0_to_tmf.csv
- Source: Bruner, Rognes, arXiv 2105.02601v3, Remarks 1.3 and 1.4: the filtrations of the image of J
- Source: Behrens, Hill, Hopkins, Mahowald, arXiv 1708.06854v4, Proposition 12.1: the sixth power of kappa-bar is not zero, for (120,24)
- Source: this atlas, proofs/stems-push.md §18, the weights for (116,20), (116,21), (120,21); scripts/tables/ext_published_ranges.py, NOT_HIT and Seen
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Counts: a program of mine finds the last number of cappedCounts in all 35 stems. The other three numbers are those of settledCounts. All 16 settled lines are open in the table. It computes the minimum over T of (open lines that reach only below T are allowed) + (targets in filtration at least T), which is the greatest matching. Upper bound: it holds for the rank, not only for single lines. An open line or a sum of lines has its new boundary in filtration at least s + r; the boundaries that no known differential gives lie in the span of the permanent and open lines modulo the hit ones, and this count bounds their dimension in every range of filtrations. Open lines of the stem below are counted as targets (stems 115, 119, 122). The case to fear is an open line that hits, by a shorter differential, a class that the table records as hit by a longer one; the recorded source is then free and could hit something else, even a target that was excluded only for the open lines. I searched all stems 91 to 125 for a place where this can begin: there is none. Even if there were one, the new target would lie higher than s + r of the open line, so the filtration count would stand. The only hit line without a source is (101,34); its source (102,30) is settled, and no cap uses it. Left-out targets, exactly: stem 100 (reach 9, 13, 18, 18) needs (99,49), (99,50), (99,51), image of J. Stem 107 (reach 12, 12, 15) needs (106,54). This is P^13 h_1^2. It is in Remark 1.3, but the function image_of_j does not list the stems 8k+2; in the script it is seen by tmf (its image is h_1^2 w_1^13, level 9000 in tmf). It is the only place where tmf is needed, and Remark 1.3 alone is enough. Stem 112 (reach 16, 16, 21) needs (111,52) to (111,56), image of J by Remark 1.4 with k = 14. Stem 117 (reach 17, 17) needs both (116,20) and (116,21), NOT_HIT; without one of them the cap is 2. Stem 121 (reach 20, 20, 20, 20, 21) has the targets (120,20) twice, (120,21), (120,24), (120,59). The cap 1 needs all four exclusions: one dimension of (120,20) is used by the settled d_4 of d_0 x_{107,12}; (120,21) by weight; (120,24) is g^6; (120,59) is P^14 c_0, Remark 1.3. Each one that fails raises the cap by 1. What is left is one dimension in (120,20). In the other stems the cap equals the number of open lines, and nothing need be left out. Sources: each exclusion has the source that the card names. g^6: the proposition says that the sixth power of kappa-bar is not zero; the step to "g^6 is not hit" is the one of §18 (above filtration 24 only (120,59) is left) and is right. The weights 60, 60, 62 are in our table. §18 states the exclusion for both open lines of 117 and the second reading for all six of 121, so the use here is covered. For (120,21) the argument also uses an entry of our own table of the cofibre of tau in weight 62 that nobody has published; the entries for 116 are published, according to the second reading. Wording: the script says that NOT_HIT is used only for the count in its own stem, "not to conclude that a source without a target is permanent". This card does draw a conclusion about the sources. It is allowed, because of the search above, but the card should say so. For the same reason the bounds are sharper at the lower end than data/ext/stem-ranges-lwx-2.json: 6 instead of 5 in stem 100, 7 instead of 6 in 107, 5 instead of 4 in 117, 7 instead of 3 in 121. They lie inside those ranges, so this is no contradiction, but it is a new claim of ours. The card could also name P^13 h_1^2, and the source of the d_4 in stem 121. Contradictions: none found with the table or with the cards that mention the open lines of these stems (found by a text search, not by reading all cards). Weakest point: stem 121, and there (120,21). Without it the cap is 2 and the lower end in 121 falls from 7 to 6 and in 120 from 4 to 3. Not checked: the weight rule was read, not computed again (the loss of weight of the lifts, the cofibre of tau, the published entries for 116); seen_by_tmf was not run, only the one class was checked; the proof of Proposition 12.1 and the theorem of Davis and Mahowald behind Remark 1.4 were not read; the d_4 in stem 121 was taken as given; no Lean was run. *Since then:* The claim now says where the excluded targets are used for the sources, and names the settled differential of 121 and the class (106,54). The numbers are the same.

In Lean (`TwoPrimaryOrders.lean`, `cappedCounts`, fingerprint `6ef09b8d5bd8`):

```lean
def cappedCounts : List (ℤ × ℕ × ℕ × ℕ) :=
  [(91, 35, 18, 0), (92, 44, 12, 0), (93, 47, 27, 0), (94, 58, 12, 0), (95, 71, 39, 0),
    (96, 44, 16, 0), (97, 45, 18, 0), (98, 39, 20, 0), (99, 48, 13, 0), (100, 53, 23, 3),
    (101, 61, 21, 0), (102, 59, 33, 0), (103, 46, 17, 0), (104, 51, 20, 1), (105, 49, 24, 0),
    (106, 49, 19, 0), (107, 54, 24, 2), (108, 53, 21, 0), (109, 67, 29, 0), (110, 73, 32, 0),
    (111, 71, 29, 0), (112, 62, 26, 2), (113, 65, 27, 0), (114, 56, 28, 3), (115, 58, 17, 2),
    (116, 68, 27, 0), (117, 80, 32, 1), (118, 80, 38, 4), (119, 75, 29, 4), (120, 73, 32, 2),
    (121, 69, 34, 1), (122, 70, 26, 1), (123, 80, 37, 1), (124, 105, 37, 0), (125, 105, 61, 2)]

def CountedRows (E : StemSpectralSequence) (n : ℤ) (N a o : ℕ) : Prop :=
  ∃ L : List Row, HasRows E n L ∧ (∀ x ∈ L, x.2.Alive 2 ∧ 0 ≤ x.1) ∧ L.length = N ∧
    a ≤ L.countP (·.2.IsSource) ∧ L.countP (·.2.IsSource) ≤ a + o

def OrderInputs (E : StemSpectralSequence) (T : List (ℤ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ c ∈ T, CountedRows E c.1 c.2.1 c.2.2.1 c.2.2.2
```

<details><summary>The comment in Lean</summary>

*The counts with caps*: as `settledCounts`, but the last number is the greatest number of the open lines that can support a differential, by the places where such a differential could end.

</details>

## `tables-104`

The Adams spectral sequence of the sphere at 2 has in stem 104 these 51 classes on its page 2, with these fates. The table leaves one differential open in the stem, on (104,9), base 1, from d_6 on; a target in filtration 15 or more of the stem 103 is only (103,15), beside the image of J in the filtrations 49 to 52, which survives (standard, not a row of the table), so the open class supports a d_6 or is permanent. The two lists are these two cases. No line of the stem 105 is open, so nothing else is hit.

- Kind: table
- Used in: `twoPrimary_stableStem_104`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 103, 104 and 105; the open line is (104,9), base 1, level 9994, target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. Both lists have 51 lines and agree with the table as multisets of (filtration, fate); the only difference is (104,9), base 1 (level 9994, [NULL], open from d_6 on), which is "supports 6" in one list and "permanent" in the other. It is the only open line of the stem. The proof table has d_3 = 0 and d_4 = 0 on it, and an unresolved row for d_6. For the target: in stem 103, filtration 15 or more, only (103,15), base 0, and the four classes in the filtrations 49 to 52 have level 9000; every other line there is hit or supports a shorter d_2 to d_4, so it is gone on page 6. (103,15) is d_6 exactly. The table alone does not exclude a d_40 to d_43 onto 49 to 52; that needs that the image of J in the stem 103 survives (order 16, four classes). The card uses this but does not say it as a separate, standard input. Stem 105 has no open line, and the differentials from 105 to 104 and from 104 to 103 match the hit lines one to one in number, filtration and length, so nothing else in the stem 104 can be hit. The lists rest on the permanence claims (level 9000) of the table, which I did not check. *Since then:* The claim now says that the image of J survives by a standard theorem, not by a row.

In Lean (`TwoPrimary104.lean`, `Stem104Two.cases`, fingerprint `a21c113894fc`):

```lean
  cases : T = table104Six ∨ T = table104Permanent

def table104Six : TopCellTable where
  stem := 104
  rows := [(4, .supports 2), (5, .supports 2), (6, .permanent), (8, .supports 2), (9, .supports 6),
    (9, .supports 2), (10, .permanent), (11, .hit 2), (11, .hit 4), (12, .hit 2), (12, .hit 4),
    (12, .supports 2), (13, .hit 3), (13, .permanent), (14, .hit 3), (16, .permanent),
    (17, .hit 2), (17, .permanent), (18, .hit 2), (18, .hit 3), (18, .supports 2), (19, .hit 3),
    (19, .hit 6), (20, .hit 3), (21, .hit 2), (21, .supports 2), (22, .hit 2), (22, .supports 4),
    (24, .supports 2), (25, .hit 2), (25, .supports 2), (26, .supports 3), (26, .supports 3),
    (27, .hit 3), (28, .hit 2), (28, .supports 2), (29, .supports 2), (31, .hit 4),
    (34, .supports 4), (34, .supports 2), (35, .hit 2), (36, .hit 2), (37, .hit 2),
    (37, .supports 4), (40, .hit 4), (42, .hit 3), (43, .supports 2), (44, .supports 2),
    (45, .supports 4), (50, .hit 2), (51, .permanent)]
  lifts := [6, 13, 16, 17, 51]
  doubles := []

def table104Permanent : TopCellTable where
  stem := 104
  rows := [(4, .supports 2), (5, .supports 2), (6, .permanent), (8, .supports 2), (9, .permanent),
    (9, .supports 2), (10, .permanent), (11, .hit 2), (11, .hit 4), (12, .hit 2), (12, .hit 4),
    (12, .supports 2), (13, .hit 3), (13, .permanent), (14, .hit 3), (16, .permanent),
    (17, .hit 2), (17, .permanent), (18, .hit 2), (18, .hit 3), (18, .supports 2), (19, .hit 3),
    (19, .hit 6), (20, .hit 3), (21, .hit 2), (21, .supports 2), (22, .hit 2), (22, .supports 4),
    (24, .supports 2), (25, .hit 2), (25, .supports 2), (26, .supports 3), (26, .supports 3),
    (27, .hit 3), (28, .hit 2), (28, .supports 2), (29, .supports 2), (31, .hit 4),
    (34, .supports 4), (34, .supports 2), (35, .hit 2), (36, .hit 2), (37, .hit 2),
    (37, .supports 4), (40, .hit 4), (42, .hit 3), (43, .supports 2), (44, .supports 2),
    (45, .supports 4), (50, .hit 2), (51, .permanent)]
  lifts := [6, 13, 16, 17, 51]
  doubles := []
```

<details><summary>The comment in Lean</summary>

*They are those of one of the two cases* (table).

</details>

## `lifts-104`

In stem 104 every element of filtration 6, 13, 16, 17 or 51 comes from the top cell of S/2, up to elements of higher filtration. In each of these filtrations one class is left. Four have a row of the map to the top cell, from (105,6), (105,13), (105,15) with jump 1, and (105,51). For (104,17) the table says that it comes from the top cell with jump at most 10, without a name for the source.

- Kind: table
- Used in: `twoPrimary_stableStem_104`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, stem 105: (6,0), (13,0), (15,1), (51,0); iC = 2, stem 104: (6,0), (13,0), (51,0) level 0, (16,0) level 1, (17,0) level 10, target [NULL]; S0_AdamsE2_ss.csv, the classes of level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **partly**. The field is right, but the card reads level 10 of (104,17) as the jump; it is only an upper bound. The rows for 6, 13, 16 and 51 are as the card says: (105,6), (105,13), (105,51) with jump 0 and (105,15), base 1, with jump 1 onto (104,16). In each of the filtrations 6, 13, 16, 17, 51 exactly one line has level 9000 and the others are hit or support, so one class is left. For (104,17), level 10 with [NULL] does mean that the class is hit, so it comes from the top cell. But it does not mean "with jump 10": the class lies in the image of the extensions of jump at most 10. The proof table has this as the row "d_11: nothing -> 0". In all 11 unnamed rows of iC = 2 up to stem 125 that I listed, the level is a jump of an unresolved possible source in 10 cases, and the largest such jump in 9. Possible sources here are (105,16) with jump 1 (level 9999, [NULL]), (105,9) with jump 8 and (105,7) with jump 10. (105,16) is the likely one: it is the source unless (106,9) hits it by its open d_7. The card should say "with jump at most 10". This does not matter for the field, which asks only for some x with y - q(x) one filtration higher: for y on the class this is the statement of the row, for y above the class take x = 0. A second argument for (104,17): twice such an element lies in filtration 18 or more, where only (104,51) is left, and (104,51) has a non-zero image in S/2 (jump 0), so it is not a double as long as its image is not hit. The field does not depend on (104,9): it speaks only of the five listed filtrations, whose lines are the same in both cases, and 9 is rightly not listed. The Lean field lets M and q be any group and homomorphism with 2q = 0, which is weaker than the topology and does no harm. *Since then:* The claim now says "with jump at most 10".

In Lean (`TopCell.lean`, `Lifts.lifts`, fingerprint `47cf73e43078`):

```lean
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*In the listed filtrations every element comes from the top cell*, up to elements of higher filtration (table).

</details>

## `ten-104`

Stem 104: no element of filtration exactly 10 is divisible by 2. One class is left there, (104,10), base 0. Its row for S -> S/2 has jump 1 and goes to (104,11), base 0, of S/2, which has level 9000 and is not hit: the open differentials out of the stem 105 of S/2 are on (105,7) from d_7 on and on (105,9) from d_5 on, so they end in filtration 14 or more. So the image in S/2 of an element of filtration 10 is not zero.

- Kind: table
- Used in: `twoPrimary_stableStem_104`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 0, (104,10), base 0: target base 0, level 9999; C2_AdamsE2_ss.csv, (104,11), and stem 105: (7,0) level 9993, (9,"0,1") level 9995
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The row (104,10) -> (104,11), base 0, has jump 1 (level 9999; reason in the proof table: SynCs). (104,11), base 0, of S/2 has level 9000. The only open lines of the stem 105 of S/2 are (105,7), base 0, from d_7 on, and (105,9), base "0,1", from d_5 on; both end in filtration 14 or more, and no resolved line hits (104,11), base 0 (the d_2 there hits base 1). So the image is not hit. It holds for every element on the class: two such elements differ by one of filtration 11 or more, where S has nothing left in 11 and 12, so by one of filtration 13 or more, and its image lies in filtration 13 or more. So the image of every such element is not zero in filtration 11, and the element is not a double. The row iC = 2, (104,10), level 9997, [NULL], is another matter: it leaves 2 times the class open from jump 3 on, that is, from filtration 13 on. This is the open extension behind j >= 1.

In Lean (`TwoPrimary104.lean`, `Stem104Two.ten`, fingerprint `88de9add8a84`):

```lean
  ten : ∀ y, 2 • y ∈ (filtration lifts.finite_S).stage 10 →
    2 • y ∈ (filtration lifts.finite_S).stage 11
```

<details><summary>The comment in Lean</summary>

*The class in the filtration $`10` does not detect a double* (table): its image in $`S/2` is not hit.

</details>

## `j-tables-123`

The Adams spectral sequence of the sphere at 2 has in stem 123 these 80 classes on its page 2, with these fates. The table leaves one differential open in the stem, on (123,9), base "0,1", from d_12 on. Its only targets in stem 122 are (122,21) by a d_12, and (122,62), which is eta times mu and not hit (standard, not a row of the table). So the open class supports a d_12 or is permanent, and the two lists are these two cases. No line of the stem 124 is open, so nothing else is hit.

- Kind: table
- Used in: `twoPrimary_stableStem_123`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 122, 123 and 124; the open line is (123,9), base "0,1", level 9988, target [NULL]
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The table has 80 lines in stem 123, and both Lean lists have 80. As multisets they agree with the table except for the open line, which is "supports 12" in one list and "permanent" in the other. (123,9), base "0,1", level 9988, is the only open line of the stem. In stem 122 only (122,21), base 1, and (122,62) are left in filtration 21 or higher, so the possible targets are these two, by a d_12 or a d_53. (122,62) is P^15 h_1^2, that is eta times mu_121; by Adams, Theorem 1.4, mu_122 generates a direct summand Z/2, so the class is not hit. This is print, not the table. Every line of stem 124 that is not permanent has a named target, so no differential from stem 124 is free to hit a class that is left. Every line "hit" in the stems 122 and 123 is matched by a source with the same length one stem higher. *Since then:* The claim now says that (122,62) survives by a standard theorem, not by a row.

In Lean (`TwoPrimary123.lean`, `Stem123Two`, fingerprint `13342c931bdc`):

```lean
def Stem123Two (G : Type) [AddCommGroup G] : Prop :=
  Nonempty (jTable123Twelve.Splitting G) ∨ Nonempty (jTable123Permanent.Splitting G)

def jTable123Twelve : JTable where
  stem := 123
  rows := [(8, .supports 3), (9, .supports 12), (9, .supports 3), (10, .hit 2), (10, .hit 3),
    (10, .supports 2), (11, .hit 2), (11, .hit 5), (11, .supports 7), (11, .supports 3),
    (11, .supports 2), (12, .hit 3), (12, .hit 3), (12, .hit 5), (13, .hit 2), (13, .supports 3),
    (13, .supports 3), (14, .hit 2), (14, .supports 3), (14, .supports 3), (15, .hit 4),
    (15, .hit 5), (15, .supports 3), (16, .hit 2), (16, .hit 2), (16, .hit 3), (17, .hit 2),
    (17, .hit 2), (17, .permanent), (17, .supports 2), (18, .hit 2), (18, .permanent),
    (18, .supports 2), (19, .hit 2), (19, .hit 2), (19, .hit 3), (19, .supports 3),
    (20, .supports 3), (23, .supports 2), (24, .hit 2), (24, .hit 2), (24, .supports 4),
    (26, .supports 2), (26, .supports 2), (27, .hit 2), (27, .hit 2), (27, .supports 4),
    (27, .supports 2), (28, .hit 2), (28, .supports 2), (29, .hit 3), (29, .supports 2),
    (29, .supports 2), (30, .hit 2), (30, .hit 3), (30, .supports 2), (31, .supports 2),
    (32, .supports 2), (32, .supports 2), (33, .hit 2), (33, .hit 4), (33, .supports 2),
    (34, .supports 3), (35, .supports 4), (36, .hit 2), (36, .supports 2), (37, .supports 3),
    (39, .supports 4), (42, .hit 2), (42, .hit 4), (43, .hit 2), (44, .hit 2), (45, .hit 4),
    (48, .supports 4), (51, .supports 2), (52, .supports 2), (53, .hit 3), (61, .permanent),
    (62, .permanent), (63, .permanent)]
  lifts := [17, 18, 63]
  doubles := []
  start := 61
  length := 3

def jTable123Permanent : JTable where
  stem := 123
  rows := [(8, .supports 3), (9, .permanent), (9, .supports 3), (10, .hit 2), (10, .hit 3),
    (10, .supports 2), (11, .hit 2), (11, .hit 5), (11, .supports 7), (11, .supports 3),
    (11, .supports 2), (12, .hit 3), (12, .hit 3), (12, .hit 5), (13, .hit 2), (13, .supports 3),
    (13, .supports 3), (14, .hit 2), (14, .supports 3), (14, .supports 3), (15, .hit 4),
    (15, .hit 5), (15, .supports 3), (16, .hit 2), (16, .hit 2), (16, .hit 3), (17, .hit 2),
    (17, .hit 2), (17, .permanent), (17, .supports 2), (18, .hit 2), (18, .permanent),
    (18, .supports 2), (19, .hit 2), (19, .hit 2), (19, .hit 3), (19, .supports 3),
    (20, .supports 3), (23, .supports 2), (24, .hit 2), (24, .hit 2), (24, .supports 4),
    (26, .supports 2), (26, .supports 2), (27, .hit 2), (27, .hit 2), (27, .supports 4),
    (27, .supports 2), (28, .hit 2), (28, .supports 2), (29, .hit 3), (29, .supports 2),
    (29, .supports 2), (30, .hit 2), (30, .hit 3), (30, .supports 2), (31, .supports 2),
    (32, .supports 2), (32, .supports 2), (33, .hit 2), (33, .hit 4), (33, .supports 2),
    (34, .supports 3), (35, .supports 4), (36, .hit 2), (36, .supports 2), (37, .supports 3),
    (39, .supports 4), (42, .hit 2), (42, .hit 4), (43, .hit 2), (44, .hit 2), (45, .hit 4),
    (48, .supports 4), (51, .supports 2), (52, .supports 2), (53, .hit 3), (61, .permanent),
    (62, .permanent), (63, .permanent)]
  lifts := [17, 18, 63]
  doubles := []
  start := 61
  length := 3
```

<details><summary>The comment in Lean</summary>

*The hypotheses for the stem $`123` at $`2`*: the lists of one of the two cases are right.

</details>

## `lifts-123`

In stem 123 every element of filtration 17, 18 or 63 comes from the top cell of S/2, up to elements of higher filtration. In each of these filtrations one class is left. For 17 and 63 the row has jump 0; for (123,18), base "0,1", the table says that it comes from the top cell with jump at most 11, without a name for the source.

- Kind: table
- Used in: `twoPrimary_stableStem_123`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, stem 124: (17,0) and (63,0) to base 0, level 10000; iC = 2, stem 123: (17,0) and (63,0) level 0, (18,"0,1") level 11, target [NULL]; S0_AdamsE2_ss.csv, the classes of level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The rows are as cited: (124,17) to (123,17) and (124,63) to (123,63) with jump 0, and (123,18), base "0,1", with iC = 2, level 11, target [NULL]. The two proof rows exclude the jumps 13 and 12 for this class, which fits "jump at most 11" as an upper bound. That [NULL] with a low level means this for a cofibre sequence is a reading; Notation 3.6 does not spell it out. The field for 18 follows also without this row: for z in filtration 18, 2z lies in filtration 19 or higher, which is the image of J, Z/8 with generator g. If 2z were an odd multiple of g, then g would be a double, against the splitting of the image of J. So 2z = 2bg, and z - bg has order 2 and the same class, so by exactness it comes from the top cell. This does not use the fate of (123,9), so the field holds in both cases. The rows for 17 and 63 do not use it either. Possible sources for 18 are (124,12), base 1, (124,14), base 2, and (124,16), base 1, whose maps to the top cell are open from the jumps 6, 4 and 2 on, all three just reaching filtration 18; and the classes (124,8), (124,10) and (124,11) with open differentials.

In Lean (`TopCell.lean`, `Lifts.lifts`, fingerprint `47cf73e43078`):

```lean
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*In the listed filtrations every element comes from the top cell*, up to elements of higher filtration (table).

</details>

## `e-123`

In stem 123 = 8*15 + 3 the 2-primary image of J is a cyclic group of order 8, a direct summand, and the e-invariant (with values in Z/8 on the 2-primary part) is not zero on the element of the highest Adams filtration, 63.

- Kind: print
- Used in: `twoPrimary_stableStem_123`
- Source: Adams, On the groups J(X), IV, Theorems 1.5 and 1.6
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 3.4.16
- Source: Bruner, Rognes, arXiv 2105.02601v3, Remarks 1.3 and 1.4: the filtrations 61, 62 and 63
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. 123 = 3 mod 8, so Adams, Theorem 1.5, applies as printed, with s = 31: the image of J is cyclic of order m(62) and a direct summand, split by e'_R. The 2-part is that of 8*31, which is 8 (Ravenel 1.1.13). The classes are P^15 of h_2, h_0 h_2 and h_0^2 h_2, in the filtrations 61, 62 and 63 (Ravenel 3.4.16 (b); Bruner-Rognes, Remark 1.3). They are the only lines of the stem above filtration 53. So the class in 63 detects the element of order 2 in the image of J, and e is not zero there. Theorem 1.6 of Adams and Remark 1.4 of Bruner-Rognes are for the stems 7 mod 8 and are not needed here; Remark 1.3 is the right one.

In Lean (`JSummand.lean`, `Splitting.e_top`, fingerprint `ee6b59572d97`):

```lean
  e_top : ∀ y ∈ (filtration finite_S).stage (T.start + T.length - 1), e y = 0 → y = 0

  e : S.Group →+ ZMod (2 ^ T.length)
```

<details><summary>The comment in Lean</summary>

*The $`e`-invariant is not zero on the element of the highest filtration* (standard).

</details>

## `j-steps-123`

The multiplications by 2 in the image of J of the stem 123: from filtration 61 to 62 and from 62 to 63. They are products with h_0.

- Kind: table
- Used in: `twoPrimary_stableStem_123`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2, stem 123: (61,0) and (62,0) to base 0 with level 9999
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. (61,0) and (62,0) have level 9999 with target base 0 in 62 and 63. The monomials are x, h_0 x and h_0^2 x with the same generator 926, so they are products with h_0. Each of the three filtrations has one line, permanent. The rows for S/2 agree: (123,61) is not zero in S/2, (123,62) and (123,63) go to zero.

In Lean (`JSummand.lean`, `Splitting.jTower`, fingerprint `294a51c59caa`):

```lean
  jTower : (filtration finite_S).Tower T.steps

def steps : List (ℤ × ℤ) :=
  (List.range (T.length - 1)).map fun k : ℕ ↦ ((T.start : ℤ) + (k : ℤ), 1)
```

<details><summary>The comment in Lean</summary>

*The multiplications by $`2` in the image of $`J`* (table).

</details>

## `cases-124`

The table leaves seven classes in stem 124, in the filtrations 10, 13, 14, 15, 16, 19 and 23. Two differentials into the stem are open: on (125,9), base 3, from d_7 on, and on (125,11), base 3, from d_5 on. What is not zero hits one of these classes: (124,16), (124,19) or (124,23), by d_7, d_10 or d_14 from the first and by d_5, d_8 or d_12 from the second, and not the same class twice. These are the 13 cases.

- Kind: table
- Used in: `twoPrimary_stableStem_124`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stem 125: the lines with target [NULL] and level 9993 and 9995; stem 124: the lines of level 9000
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The only open lines of stem 125 are (125,9) base 3, level 9993, and (125,11) base 3, level 9995. From d_7 and d_5 on, the only targets still alive are (124,16) base 4, (124,19) base 0 and (124,23) base 0, with the lengths 7, 10, 14 and 5, 8, 12; so 1+3+3+6 = 13 cases. I tried to exclude cases with S/2: (125,9) base 3 goes to base 4 of S/2, which is open from d_14, and (125,11) base 3 is a multiple of h0^2 and goes to 0. The first two targets are 0 or hit in S/2, so nothing there contradicts d_7, d_10 or d_5, d_8. A d_12 onto (124,23) would need (124,23) base 1 of S/2 to be hit by a differential shorter than 12; the open lines (125,13) "2,5" and (125,14) base 0 of S/2 leave room for this. No case is excluded by what I looked at; the other cofibre sequences were not searched.

In Lean (`TwoPrimary124.lean`, `Stem124Two.mem`, fingerprint `1916d96215fe`):

```lean
  mem : c ∈ hits124

def hits124 : List (List (ℤ × ℤ)) :=
  [[], [(16, 7)], [(19, 10)], [(23, 14)], [(16, 5)], [(19, 8)], [(23, 12)],
    [(16, 7), (19, 8)], [(16, 7), (23, 12)], [(19, 10), (16, 5)], [(19, 10), (23, 12)],
    [(23, 14), (16, 5)], [(23, 14), (19, 8)]]
```

<details><summary>The comment in Lean</summary>

*It is one of the cases* (table).

</details>

## `tables-124`

The Adams spectral sequence of the sphere at 2 has in stem 124 the classes of the list on its page 2, with these fates; in the cases in which an open differential hits a class, that class is hit instead of permanent. No line of the stem 124 itself is open.

- Kind: table
- Used in: `twoPrimary_stableStem_124`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, stems 123, 124 and 125
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. `rows124` has 105 lines, the table has 105, and filtration, fate and length agree as multisets. There is no open line in stem 124. The seven lines of level 9000 are (10,4), (13,1), (14,2), (15,"1,3"), (16,4), (19,0), (23,0). I did not read `HasRows` in Reader.lean.

In Lean (`TwoPrimary124.lean`, `Stem124Two.lifts`, fingerprint `420ce241f715`):

```lean
  lifts : (table124 c).Lifts G

def rows124 : List Row :=
  [(6, .supports 5), (7, .hit 2), (7, .supports 5), (7, .supports 3), (8, .supports 2),
   (9, .supports 3), (9, .supports 3), (9, .supports 2), (10, .hit 2), (10, .hit 4),
   (10, .hit 4), (10, .permanent), (10, .supports 5), (11, .hit 2), (11, .hit 2), (11, .hit 3),
   (11, .supports 4), (11, .supports 2), (12, .hit 2), (12, .hit 2), (12, .hit 2), (12, .hit 3),
   (12, .supports 2), (13, .hit 2), (13, .hit 3), (13, .permanent), (13, .supports 3),
   (14, .hit 2), (14, .hit 2), (14, .permanent), (14, .supports 2), (14, .supports 2),
   (15, .hit 4), (15, .permanent), (15, .supports 2), (15, .supports 2), (16, .hit 2),
   (16, .hit 3), (16, .permanent), (16, .supports 3), (16, .supports 2), (17, .hit 2),
   (17, .hit 2), (17, .supports 2), (17, .supports 2), (18, .hit 2), (18, .hit 2), (19, .hit 2),
   (19, .permanent), (20, .hit 2), (20, .hit 5), (21, .hit 2), (21, .hit 2), (22, .hit 2),
   (22, .hit 3), (22, .supports 2), (22, .supports 2), (23, .hit 2), (23, .hit 2), (23, .hit 3),
   (23, .permanent), (24, .hit 2), (24, .hit 2), (25, .hit 2), (25, .supports 2),
   (25, .supports 2), (26, .hit 2), (26, .hit 3), (26, .supports 3), (26, .supports 2),
   (27, .hit 2), (27, .supports 3), (28, .hit 2), (28, .supports 2), (29, .hit 2), (29, .hit 2),
   (29, .supports 4), (30, .hit 2), (30, .hit 2), (31, .supports 2), (32, .hit 2), (32, .hit 3),
   (34, .supports 2), (35, .hit 2), (35, .hit 4), (38, .hit 2), (38, .supports 4), (39, .hit 2),
   (40, .supports 2), (41, .hit 3), (41, .supports 4), (41, .supports 2), (42, .hit 2),
   (42, .supports 2), (43, .hit 2), (43, .hit 4), (44, .hit 2), (44, .hit 3), (45, .hit 2),
   (46, .hit 2), (47, .hit 4), (50, .supports 3), (56, .hit 4), (57, .hit 2), (58, .hit 2)]

def table124 (c : List (ℤ × ℤ)) : TopCellTable where
  stem := 124
  rows := rows124.map fun x ↦ if x.2 = .permanent then
    (x.1, (c.lookup x.1).elim .permanent .hit) else x
  lifts := [10, 13, 16, 19, 23]
  doubles := []
```

<details><summary>The comment in Lean</summary>

*The lists are right* (standard; table).

</details>

## `lifts-124`

In stem 124 every element of filtration 10, 13, 16, 19 or 23 comes from the top cell of S/2, up to elements of higher filtration. In each of these filtrations at most one class is left. The rows have jump 0 for 10, 13, 19 and 23 and jump 1 for 16. If a class is hit, there is nothing to show in its filtration.

- Kind: table
- Used in: `twoPrimary_stableStem_124`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 1, stem 125: (10,2), (13,3), (19,0) and (23,0) level 10000, (15,1) to base 4 level 9999; iC = 2, stem 124: (10,4), (13,1), (19,0) and (23,0) level 0, (16,4) level 1
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. All rows are as cited, and the five sources (125; 10,2), (13,3), (15,1), (19,0), (23,0) are permanent in S/2. In each of the five filtrations one class at most is left, so the row gives the x for every y. If the class is hit, stage s equals stage s+1 and x = 0 works. The field follows in all 13 cases.

In Lean (`TopCell.lean`, `Lifts.lifts`, fingerprint `47cf73e43078`):

```lean
  lifts : ∀ s ∈ T.lifts, ∀ y ∈ (filtration finite_S).stage s,
    ∃ x, y - q x ∈ (filtration finite_S).stage (s + 1)
```

<details><summary>The comment in Lean</summary>

*In the listed filtrations every element comes from the top cell*, up to elements of higher filtration (table).

</details>

## `fourteen-124`

In stem 124 twice an element of filtration at least 14 has filtration at least 16. On (124,15), base "1,3", the multiplication by 2 has jump 1. On (124,14), base 2, it is open from jump 5 on, so some element on this class has a double in filtration 19 or higher; two elements on it differ by an element of filtration 15 or higher.

- Kind: table
- Used in: `twoPrimary_stableStem_124`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2, stem 124: (14,2) target [NULL], level 9995; (15,"1,3") to base 4, level 9999
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. It follows for every element of filtration at least 14: such an element is a multiple of one chosen element on (14,2), whose double has filtration at least 19, plus an element of filtration at least 15, whose double has filtration at least 16 because 2 raises the filtration. The row of (15,"1,3") is not even needed. The card says less than the table does: the row iC = 0, (124,19) base 0, target [NULL], level 5 says that the class in 19 is hit by a multiplication by 2 of jump at most 5. See the last lines of the next block. *Since then:* The row for (124,19) is now a hypothesis of its own, `nineteen-124`.

In Lean (`TwoPrimary124.lean`, `Stem124Two.fourteen`, fingerprint `12b8e7db88f0`):

```lean
  fourteen : ∀ y ∈ (filtration lifts.finite_S).stage 14,
    2 • y ∈ (filtration lifts.finite_S).stage 16
```

<details><summary>The comment in Lean</summary>

*Twice an element of $`F^{14}` lies in $`F^{16}`* (table).

</details>

## `fifteen-124`

If the class (124,16), base 4, is not hit, it detects the double of an element on (124,15), base "1,3": the double has filtration 16 and not more.

- Kind: table
- Used in: `twoPrimary_stableStem_124`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 2, stem 124: (15,"1,3") to base 4, level 9999
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The row is as cited: iC = 2, (124,15) "1,3" to base 4, level 9999, so jump 1. The basis agrees: base 4 is h0^2 times the generator 439, and base 3 in filtration 15 is h0 times the same generator. Bases 1 and 3 have the same d_2, so the sum is a cycle; it is permanent. The other hit classes in (124,16) are base 1 and base 2, so base 4 is not zero modulo them. If base 4 is not hit, twice an element on "1,3" is detected by it, so 2y is in filtration 16 and not in 17. This does not depend on what is hit in the filtrations 19 and 23. I found no top-level proof row for this one extension among the rows I filtered; I did not compute h0 times base 1 by hand, that comes from the table.

In Lean (`TwoPrimary124.lean`, `Stem124Two.fifteen`, fingerprint `289be1d39cb3`):

```lean
  fifteen : c.lookup 16 = .none → ∃ y : lifts.S.Group,
    2 • y ∈ (filtration lifts.finite_S).stage 16 ∧ 2 • y ∉ (filtration lifts.finite_S).stage 17
```

<details><summary>The comment in Lean</summary>

*If the class in the filtration $`16` is not hit, it detects a double* (table: the row from the filtration $`15` to $`16`).

</details>

## `nineteen-124`

If the class (124,19), base 0, is not hit by a differential, it detects a double: some element has a double of filtration 19 and not more. The table says that the class is hit by a multiplication by 2 with jump at most 5 and does not name the source. It can be (124,14), base 2, whose multiplication by 2 is open from jump 5 on; if (124,16) is hit, also (124,15), base "1,3".

- Kind: table
- Used in: `twoPrimary_stableStem_124`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 0, stem 124: (19,0) target [NULL], level 5; iC = 2, stem 124: (14,2) target [NULL], level 9995; C2_AdamsE2_ss.csv: (124,19), base 4, level 6
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. The statement follows also without the reading of the [NULL] row, by S/2. (124,19) base 0 is the monomial "8,1,293,1", its image in S/2 is base 4, "8,1,293,1,0". Base 4 is hit in S/2 by a differential of length at most 6. So the image of an element x on the class lies in filtration 20 or higher of S/2. There only (124,23) base 1 and (124,63) base 0 are left; all other lines from 20 on are hit or have a named target. The first is the image of (124,23) base 0 of S. The second goes to (123,63) of the top cell with jump 0, so an image from S cannot be detected by it. After a change of x by an element of filtration 23 the image is 0, so x = 2y by exactness, and x still has filtration exactly 19. (d) This holds in all cases for 16 and 23. Whether (124,16) is hit plays no part. If (124,23) of S is hit, its image is zero too and no change is needed. The row iC = 0, (124,19) base 0, [NULL], level 5 says the same. By (3.3) the class lies in the image of jumps up to 5. The paper spells out "hit" only for iC = 1 (Notation 3.6); for iC = 0 it is a reading. Tests of it: the named row (54,12), level 3, matches the row iC = 2 from (54,9), and with (54,11) this gives Z/4 + Z/2, the known 2-primary stem 54 (known group from memory). The unnamed rows (77,8) base 2, level 5, and (102,12) base 0, level 2, are of the same shape; the argument by S/2 gives in both that the class detects a double. I did not compare these two stems with a published group. Proof table: rows 2671753 and 2672040 are of type GI for (124,19), base 0, with an empty source, at r = 10 and then r = 6. I read them as "not hit with jump exactly r"; r = 6 then fits level 5. The paper pages I read do not explain GI. Row 1978189 says that the multiplication by 2 on (124,14) base 2 is 0 up to jump 4, which fits level 9995. One sentence of the card is too strong: "By filtration it is (124,14), base 2". If (124,16) is not hit, that is right. If it is hit, 2 times the element on (124,15) can jump further, and (124,15) is also a possible source, by filtration, with jump 4. Lean only says that some y exists, so the field is not affected. (e) The five pairs follow by hand. Let k be the number of classes left, k = 5, 6 or 7, and 2^j the order of 2G. Below filtration 16 four classes are left, and 2G lies in F^16, so 4 + j <= k. Also j <= 2 by the top cell. For k = 6 only one class is hit, so 16 or 19 is left and j >= 1. For k = 7 both are left, and the doubles of filtration 16 and 19 are different and not 0, so j = 2. For k = 5 this leaves j = 0, 1; j = 0 needs that just 16 and 19 are hit. This uses the fields `fourteen` and `lifts` (j <= 2, 4G = 0), not only the two cards. Not checked: the proof behind the differential into (124,19) of S/2 (its source is not named; (125,13) "2,5" from d_6 and (125,14) base 0 from d_5 are the open lines that fit), the full proof trees, the Lean build, the fingerprints, and the paper beyond pp. 12 to 17. *Since then:* The claim no longer says that the source must be (124,14).

In Lean (`TwoPrimary124.lean`, `Stem124Two.nineteen`, fingerprint `d0b5f23d8b6d`):

```lean
  nineteen : c.lookup 19 = .none → ∃ y : lifts.S.Group,
    2 • y ∈ (filtration lifts.finite_S).stage 19 ∧ 2 • y ∉ (filtration lifts.finite_S).stage 20
```

<details><summary>The comment in Lean</summary>

*If the class in the filtration $`19` is not hit, it detects a double* (table: the class is hit by a multiplication by $`2`, whose source is not named).

</details>

## `nine-124`

The open class in (125,9), base 3, h_5 x_{94,8}, hits nothing in stem 124. Reason: d_3 of x_{126,6} contains it. The product h_2 x_{126,6} is (129,7), base 0, and its d_3 is (128,10), base 3, which is h_2 h_5 x_{94,8} and not zero on page 3. So d_3(x_{126,6}) is h_5 x_{94,8} or its sum with (125,9), base 2, whose product with h_2 is hit by a d_2. Base 1 cannot occur, because it supports a d_3 itself. Base 2 is permanent; so on page 4 the class h_5 x_{94,8} is zero or equal to a permanent class, and all its later differentials are zero.

- Kind: ours, from the table
- Used in: `twoPrimary_stableStem_124_three`
- Source: this atlas, proofs/stems-push.md, section 22, step 4 (ours, unrefereed)
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv: (126,6), base 0, level 9997, target [NULL]; (129,7), base 0, to base 3, level 9997; (125,9), base 2, level 9000, and base 3, level 9993; (128,10), base 2, level 2; S0_AdamsE2_basis.csv and _relations.csv for the products with h_2
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. I could not refute the card. (125,9) base 3 is the monomial h_5 x_{94,8}, and (129,7) base 0 is h_2 x_{126,6}, the only class there. The product with h_2 holds exactly: h_2 x_{94,8} = h_1 x_{96,8} = h_0^2 x_{97,7} in (97,9), and h_5 x_{97,7} = h_3 D_2 h_6 in (128,8), so h_2 h_5 x_{94,8} = h_0^2 h_3 D_2 h_6, which is (128,10) base 3. Base 2 of (125,9) is h_6 times generator 82 of (62,8), and its product with h_2 is the monomial (128,10) base 2, hit by the d_2 on (129,8) base 1. On page 3 the place (125,9) has the bases 1, 2, 3: the bases 0 and 4 support independent d_2, and no d_2 comes in, because (126,7) supports none. Base 1 is not a d_3-cycle (d_3 is (124,12) base 0, not zero on page 3; row 720643), while the bases 2 and 3 have d_3 = 0, so d_3(x_{126,6}) lies in the span of the bases 2 and 3. The card does not state this exclusion of base 1, and it is needed: h_2 times base 1 is (128,10) base 2 too, so the product with h_2 alone does not exclude a summand base 1. (128,10) base 3 has level 3 with source (129,7) base 0, and the d_2 into the place hits only base 2, so base 3 is not zero on page 3. The d_3 on (129,7) base 0 is in the proof table: row 1647730 gets it by naturality along RP1_256 to S0, from a d_3 on RP1_6 (129,6) base 1 that is found by excluding the other values (row 1647723) and carried through RP1_8, RP1_10, RP1_12 and RP1_256. The table also rejects d_3(x_{126,6}) = 0 and = base 2 by the same Leibniz argument with h_2 (rows 2047477, 2047478); so base 3 and base 2 + base 3 are left, which would explain why the value is open in the table. If d_3 is base 3, that class is zero on page 4; if it is the sum, base 3 equals base 2 on page 4, and base 2 is permanent (level 9000; row 2022864, by naturality from C2h6). In both cases no differential from d_4 on is left on the class, in particular none of length 7, 10 or 14, and no other class of (125,9) reaches these pages. So the permanence of base 2 is needed only in the second case. The field `nine` says just this: the lengths 7, 10, 14 belong to (125,9) and 5, 8, 12 to (125,11), the two sets are disjoint, and the 13 cases are all combinations of at most one hit from each place with different targets; four cases stay, the empty one with 7 classes and (16,5), (19,8), (23,12) with 6 each. From the five pairs (5,0) and (5,1) drop out, and (6,1), (6,2), (7,2) give (n,j) = (4,1), (2,2), (3,2), which are the three groups. A small point on the card: x_{126,6} has level 9997 with [NULL], so the table itself gives no value; the statement is ours. Not checked: the case exclusions behind row 1647723 one by one, the proofs of the map data and of the row for base 2 further back, the relations of the Ext table by a computation of our own, the hypotheses of `Stem124Two` (another card), and whether the Lean file compiles. The paper speaks of 22 proof files with more than 21 million rows; I searched only the three files that are on the disk. *Since then:* The claim now says why base 1 cannot occur.

In Lean (`TwoPrimary124.lean`, `Stem124TwoNine.nine`, fingerprint `7b80acf669be`):

```lean
  nine : ∀ x ∈ c, x.2 ∉ [(7 : ℤ), 10, 14]
```

<details><summary>The comment in Lean</summary>

*The class in $`(125, 9)` hits nothing* (ours): no hit has one of its lengths $`7`, $`10` and $`14`.

</details>

## `narrow-counts`

The counts of the card capped-counts, to the stem 128, with five more differentials that are not zero: out of (114,6), base 0, a d_5; out of (114,12), base 0, a d_5; out of (115,6), base 0, a d_4; out of (126,6), base 0, a d_3; out of (126,21), base 0, a d_4. All five are conclusions of ours. The open class (125,9), base 3, is a permanent cycle, because the d_3 out of (126,6) hits it up to a permanent class. New lines in the stems 126 to 128 that are permanent cycles: (126,2) and (127,3) (h_6^2 and h_1 h_6^2, as theta_6 exists) and (128,2) (h_1 h_7, eta_7 exists), from print; (127,8), base 1, h_2 x_{124,7}, and the four open lines in (128,11) and (128,12), ours, by the weights over C. The caps are counted as on the card capped-counts, with these excluded targets besides: (126,17) and (126,18), which are themselves open lines, and (127,16), (127,19), (127,21), ours, by the weights; and the image of J and what tmf sees, among it one of the two classes in (125,25). The class (126,21) is no target either, since it supports the d_4. The exclusion of (126,17), (126,18) and (127,19), and the permanence of (127,8), (128,11) and (128,12), need our own table for the cofibre of tau. The caps that change or are new: 1 of 1 in stem 114, 1 of 1 in 115, 1 of 1 in 125, 1 of 5 in 126, 2 of 3 in 127, 4 of 5 in 128.

- Kind: table; print; ours
- Used in: `twoPrimary_stem_order_bounds_narrow`
- Source: Lin, Wang, Xu, Zenodo 14875701, S0_AdamsE2_ss.csv, all lines of the stems 91 to 128; map_S0_to_tmf.csv
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, Notation 3.5 (how a line is read)
- Source: Lin, Wang, Xu, arXiv 2412.10879v2, Theorem 1.4: h_6^2 survives, so theta_6 exists
- Source: Behrens, Hill, Hopkins, Mahowald, arXiv 1708.06854v4, p. 46: eta_7 exists (after Mahowald); Proposition 12.1
- Source: this atlas, proofs/stems-push.md §22 (the five differentials, and the stems 126 and 127), §18 (the weights), §§11 to 14; scripts/tables/ext_published_ranges.py, SETTLED, PERMANENT, BY_WEIGHT, HIT and NOT_HIT
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. My own program gives all four numbers in all 38 stems, and the bounds for 91 to 127 agree with narrowBounds and the JSON file. All five lines are open in the table, and each target is a line of level 9000 or, in (125,9), open. The caps need these exclusions. Stem 126: in (125,25) one dimension goes to the settled d_4, the other is seen by tmf (g^4 Delta h_1 g is not zero there); without either the cap is 2. Stem 127: (126,17), (126,18), and that (126,21) is no cycle; without any one the cap is 3. The card should name this last point. Stem 128: one dimension of (127,16), and (127,19), (127,21) and all eight image of J classes 57 to 64; without any one the cap is 5. In 114, 115 and 125 no exclusion is needed. The rows say what §22 says. For (126,21) the proof table itself rejects d_4 = 0 (row 154532), and tmf leaves only x_{125,25,2} + x_{125,25} + g^4 Delta h_1 g, perhaps plus a class already hit. (125,9) base 3 is permanent as in the card nine-124. (127,8) base 1 rests on the weights (d_9, d_10) and on the d_4 of x_{126,21} (d_13). Rank: I searched for an open line that could hit, by a shorter differential, a class recorded as hit by a longer one; there is none in 91 to 128, and the count bounds dimensions, so sums are covered. I ran the repository's weight program with the table of C-tau and without it. Without it (127,16) and (127,21) stay excluded, but (126,17), (126,18), (127,19) and the permanence of (127,8) and of the four lines in (128,11), (128,12) fail. That table is ours alone in these weights: this is the weakest point. Not checked: a second weight program, the C-tau table itself, which class of C-tau is the image of x_{114,12} (the place has a d_5 out and one into (113,17), as needed), Remark 1.4, theta_6 and eta_7 in print, the proof trees, Lean. *Since then:* The claim now names (125,25), (126,21) and what rests on our table for the cofibre of tau.

In Lean (`TwoPrimaryOrders.lean`, `narrowCounts`, fingerprint `abf037fdd771`):

```lean
def narrowCounts : List (ℤ × ℕ × ℕ × ℕ) :=
  [(91, 35, 18, 0), (92, 44, 12, 0), (93, 47, 27, 0), (94, 58, 12, 0), (95, 71, 39, 0),
    (96, 44, 16, 0), (97, 45, 18, 0), (98, 39, 20, 0), (99, 48, 13, 0), (100, 53, 23, 3),
    (101, 61, 21, 0), (102, 59, 33, 0), (103, 46, 17, 0), (104, 51, 20, 1), (105, 49, 24, 0),
    (106, 49, 19, 0), (107, 54, 24, 2), (108, 53, 21, 0), (109, 67, 29, 0), (110, 73, 32, 0),
    (111, 71, 29, 0), (112, 62, 26, 2), (113, 65, 27, 0), (114, 56, 30, 1), (115, 58, 18, 1),
    (116, 68, 27, 0), (117, 80, 32, 1), (118, 80, 38, 4), (119, 75, 29, 4), (120, 73, 32, 2),
    (121, 69, 34, 1), (122, 70, 26, 1), (123, 80, 37, 1), (124, 105, 37, 0), (125, 105, 61, 1),
    (126, 141, 40, 1), (127, 168, 93, 2), (128, 103, 51, 4)]

def CountedRows (E : StemSpectralSequence) (n : ℤ) (N a o : ℕ) : Prop :=
  ∃ L : List Row, HasRows E n L ∧ (∀ x ∈ L, x.2.Alive 2 ∧ 0 ≤ x.1) ∧ L.length = N ∧
    a ≤ L.countP (·.2.IsSource) ∧ L.countP (·.2.IsSource) ≤ a + o

def OrderInputs (E : StemSpectralSequence) (T : List (ℤ × ℕ × ℕ × ℕ)) : Prop :=
  ∀ c ∈ T, CountedRows E c.1 c.2.1 c.2.2.1 c.2.2.2
```

<details><summary>The comment in Lean</summary>

*The counts with caps and the five differentials of 2026-12-27*, to the stem $`128`. As `cappedCounts`, but the differentials out of $`(114, 6)`, $`(114, 12)`, $`(115, 6)`, $`(126, 6)` and $`(126, 21)` are known, and so is that the open class in $`(125, 9)` is permanent.

</details>

## `ehp-pieces`

James's EHP sequence at the prime 2, pi_{i+2}(S^{2n+1}) -> pi_i(S^n) -> pi_{i+1}(S^{n+1}) -> pi_{i+1}(S^{2n+1}), is exact on 2-primary parts at three places: pi_5(S^2) -> pi_6(S^3), pi_6(S^2) -> pi_7(S^3) and pi_8(S^4) -> pi_9(S^5). X k j stands for pi_{k+j+2}(S^{j+2}). All groups there are finite but pi_9(S^9), the last one in the third place; there H = 0, as pi_9(S^5) is finite. P and H are in Lean any maps that make the pieces exact.

- Kind: print
- Used in: `unstable_stems_three_four`
- Source: James, On the suspension sequence (1957), Theorem 1.2, with the sequence before it (p. 74); all three n are even
- Source: Toda, Composition methods (1962), Proposition 4.2, the sequence (4.4) (p. 35), used at these places on pp. 42-43
- Read again on 2026-12-28 by a fresh agent (claude-opus-5-6): **confirmed**. The indices are right at the three places, and one pair of maps, those of James, serves them. James does not state exactness on 2-primary parts; it follows from Theorem 1.2 and finiteness. Toda states it. *Since then:* The place in Toda is corrected. A fourth statement, exactness at pi_7(S^5), was in the card when it was read; the reader saw that it follows from the others, and it was removed.

In Lean (`UnstableStems.lean`, `EHPAt`, fingerprint `59c8d0e1623f`):

```lean
structure EHPAt (k j a b : ℕ) where
  /-- The map $`P`, a kind of Whitehead product with $`\iota_n`. -/
  P : Two (X a (2 * j + 3)) →+ Two (X k j)
  /-- The Hopf invariant $`H`. -/
  H : Two (X k (j + 1)) →+ Two (X b (2 * j + 3))
  /-- Exactness at $`S^n`. -/
  exact_E : ∀ x, twoMap (E k j) x = 0 ↔ x ∈ P.range
  /-- Exactness at $`S^{n+1}`. -/
  exact_H : ∀ x, H x = 0 ↔ x ∈ (twoMap (E k j)).range

  ehp₃₂ : EHPAt X E 3 0 2 1

  ehp₄₂ : EHPAt X E 4 0 3 2

  ehp₄₄ : EHPAt X E 4 2 1 0
```

<details><summary>The comment in Lean</summary>

*The EHP sequence at* $`S^n \to S^{n+1}` *in the stem* $`k`, on 2-primary parts, with $`n = j + 2`, where they are exact. The groups of $`S^{2n+1}` are in the stems $`a = k - n + 1` and $`b = k - n`.

</details>

## `ehp-edge`

The kernel of E: pi_{2n-1}(S^n) -> pi_{2n}(S^{n+1}) is generated by the Whitehead square [iota_n, iota_n], integrally. Lean says only that the kernel is generated by the element named. It is used for n = 4, where up to sign the square is 2 nu - E(x). Here nu is the class of a Hopf map that Lean takes (nu_4 in Lean): it generates an infinite cyclic complement of the suspensions in pi_7(S^4), which is proved, so it is +-(the Hopf map of Toda) + E(y); and x is an element of pi_6(S^3) whose 2-primary part generates. For another choice of nu the element x changes by 2y and perhaps its sign.

- Kind: print
- Used in: `unstable_stems_three_four`
- Source: Hatcher, Algebraic Topology, section 4.J, the text after Corollary 4J.3 (pp. 473-474)
- Source: Toda, Composition methods (1962), (5.8) (p. 43), with Lemma 5.4 (p. 41), for n = 4; his group contains the whole kernel
- Read again on 2026-12-28 by a fresh agent (claude-opus-5-6): **confirmed**. True for every nu that generates a complement: if nu = +-nu_4 + E(y), then x becomes 2y +- x. (5.8) of Toda is already the integral statement, since his group contains the whole kernel. Hatcher takes the coordinates of the square from the table value of pi_8(S^5), which is a conclusion here; for them Toda is the source. *Since then:* The claim names the sign, and the place in Toda says that it is integral.

In Lean (`UnstableStems.lean`, `Edge`, fingerprint `fb2620d4b91f`):

```lean
def Edge (j : ℕ) (w : X (j + 1) j) : Prop :=
  ∀ y, E (j + 1) j y = 0 ↔ y ∈ AddSubgroup.zmultiples w

  edge₄ : Edge X E 2 (2 • ν - E 3 1 ν')
```

<details><summary>The comment in Lean</summary>

*The kernel of the suspension at the edge of the stable range*: $`E \colon \pi_{2n-1}(S^n) \to \pi_{2n}(S^{n+1})` has the kernel generated by the Whitehead square $`w = [\iota_n, \iota_n]`; here $`n = j + 2`.

</details>

## `pi-7-3`

On 2-primary parts P: pi_8(S^5) -> pi_6(S^2) is onto, by P(nu_5) = +-(eta_2 nu').

- Kind: print
- Used in: `unstable_stems_three_four`
- Source: Toda, Composition methods (1962), Lemma 5.7 with its proof (p. 43)
- Read again on 2026-12-28 by a fresh agent (claude-opus-5-6): **confirmed**. The proof of Lemma 5.7 says that the 2-primary part of pi_6(S^2) is the image of his Delta. Given exactness the statement says that E is zero there, so it does not depend on the choice of P. *Since then:* The place was given as (5.7), which is another formula; it is corrected.

In Lean (`UnstableStems.lean`, `Inputs.P₄₂`, fingerprint `f7635bad2854`):

```lean
  P₄₂ : Function.Surjective ehp₄₂.P
```

<details><summary>The comment in Lean</summary>

$`P` maps $`\pi_8(S^5)` onto $`\pi_6(S^2)`: $`P(\nu_5) = \pm\eta_2 \circ \nu'`.

</details>

## `p-eta-9`

P is injective on pi_10(S^9): P(eta_9) = E nu' eta_7, which is not zero in pi_8(S^4).

- Kind: print
- Used in: `unstable_stems_three_four`
- Source: Toda, Composition methods (1962), (5.11) (p. 44); Proposition 5.8 and its proof (p. 43)
- Read again on 2026-12-27 by a fresh agent (claude-opus-5-6): **confirmed**. P(eta_9) = (2 nu_4 - E nu') eta_7 = E nu' eta_7. That this is not zero is in Proposition 5.8 itself. With the count the statement is equivalent to the order 2 of pi_9(S^5) at 2. *Since then:* The proposition is cited now.

In Lean (`UnstableStems.lean`, `Inputs.P₄₄`, fingerprint `936c4c563661`):

```lean
  P₄₄ : Function.Injective ehp₄₄.P
```

<details><summary>The comment in Lean</summary>

$`P(\eta_9) = [\iota_4, \iota_4] \circ \eta_7 = E\nu' \circ \eta_7 \neq 0`.

</details>

## `nu-prime`

The element x of pi_6(S^3) in the card ehp-edge has an order divisible by 4: its 2-primary part is a generator, +-nu' for Toda, and 2 nu' = eta_3^3 is not zero.

- Kind: print
- Used in: `unstable_stems_three_four`
- Source: Toda, Composition methods (1962), (5.3) (p. 40); Proposition 5.6 and its proof (p. 42), the order of nu'; (5.8) (p. 43)
- Read again on 2026-12-28 by a fresh agent (claude-opus-5-6): **confirmed**. True for every allowed nu: the 2-primary part of the element is an odd multiple of nu', of order 4, and the odd part may vary. Lean assumes only the divisibility; the rest of the claim is explanation.

In Lean (`UnstableStems.lean`, `Inputs.order_ν'`, fingerprint `b74d0b056f00`):

```lean
  order_ν' : 4 ∣ addOrderOf ν'
```

<details><summary>The comment in Lean</summary>

Its order is divisible by $`4`, as $`2\nu' = \eta_3^3 \neq 0`.

</details>

## `ehp-five`

For n odd the EHP sequence is exact on the whole groups. It is used for n = 5 at two places: pi_11(S^6) -> pi_11(S^11) -> pi_9(S^5) -> pi_10(S^6), with the maps H, P and E. X k j stands for pi_{k+j+2}(S^{j+2}).

- Kind: print
- Used in: `unstable_stems_three_four`
- Source: James, On the suspension sequence (1957), Theorem 1.1 (p. 74) and the exact sequence (1.10) (p. 77), where P is called Q
- Source: Toda, Composition methods (1962), (2.11) (p. 22), where P is called Delta
- Read again on 2026-12-28 by a fresh agent (claude-opus-5-6): **confirmed**. The indices are right, n = 5 is odd, and the groups are whole.

In Lean (`UnstableStems.lean`, `EdgeSequence`, fingerprint `2a3b5976f279`):

```lean
structure EdgeSequence (j : ℕ) where
  /-- The Hopf invariant $`H`. -/
  H : X (j + 2) (j + 1) →+ X 0 (2 * j + 3)
  /-- The map $`P`; it takes a generator to $`\pm[\iota_n, \iota_n]`. -/
  P : X 0 (2 * j + 3) →+ X (j + 1) j
  /-- Exactness at $`S^{2n+1}`. -/
  exact_P : ∀ x, P x = 0 ↔ x ∈ H.range
  /-- Exactness at $`S^n`. -/
  exact_E : ∀ y, E (j + 1) j y = 0 ↔ y ∈ P.range

  seq₅ : EdgeSequence X E 3
```

<details><summary>The comment in Lean</summary>

*The sequence at the edge of the stable range, for* $`n` *odd*: $$`\pi_{2n+1}(S^{n+1}) \xrightarrow{H} \pi_{2n+1}(S^{2n+1}) \xrightarrow{P} \pi_{2n-1}(S^n) \xrightarrow{E} \pi_{2n}(S^{n+1})` with $`n = j + 2`. For $`n` odd it is exact on the whole groups.

</details>

## `hopf-six`

The image of H: pi_11(S^6) -> pi_11(S^11) = Z consists of the even numbers. The value 2 is the one of [iota_6, iota_6], up to sign; the value 1 does not occur, as 6 is not a power of 2 (Adem). With the card ehp-five it follows in Lean that the Whitehead square of iota_5, which is P of a generator up to sign, is not zero and has order 2. Nothing about pi_10(S^6) is used for this.

- Kind: print
- Used in: `unstable_stems_three_four`
- Source: James, On the suspension sequence (1957), p. 97, before Theorem 7.5, for the value 1 (after Adem); p. 98, the proof of Lemma 7.6, for the value 2; H is the Hopf invariant, before (1.9)
- Source: Hatcher, Algebraic Topology, p. 428, before Proposition 4B.1, and p. 474, the value 2; the proof of Theorem 4L.9 (p. 497) shows the value 1 to be impossible, applied to the cofibre of the map
- Read again on 2026-12-28 by a fresh agent (claude-opus-5-6): **confirmed**. The image is exactly the even numbers. Theorem 4L.9 excludes every odd value: mod 2 the cofibre would have a truncated polynomial algebra on a class of degree 6. James only quotes Adem; Hatcher proves it. This holds for any H and P that make the sequence exact. No circle: none of these places uses pi_10(S^6). Toda, (5.10), would be one, and the card does not cite it.

In Lean (`UnstableStems.lean`, `Inputs.even₆`, fingerprint `86a244f1bbb6`):

```lean
  even₆ : ∀ x, x ∈ seq₅.H.range ↔ ∃ y, x = 2 • y
```

<details><summary>The comment in Lean</summary>

The Hopf invariants of the maps $`S^{11} \to S^6` are the even numbers: $`2` is the one of $`[\iota_6, \iota_6]`, and $`1` does not occur (Adem).

</details>

## `boundary-rule`

A map of spectra that raises the Adams-Novikov filtration by j takes an element detected by a class a to an element detected by the image of a. For the boundary map of a cofibre sequence with E_*(h) = 0 this is the geometric boundary theorem, with j = 1.

- Kind: print
- Used in: `threePrimary_stableStem_110_of_boundary`, `threePrimary_stableStem_109_of_boundary`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 2.3.4(a)-(c) (p. 54); for products Theorem 2.3.3
- **Not read again yet**

In Lean (`ShiftMap.lean`, `ShiftMap.detects`, fingerprint `2d5dc51639d7`):

```lean
  detects : ∀ {s a y}, DetectsAt s a y → DetectsAt (s + j) (page s a) (hom y)
```

<details><summary>The comment in Lean</summary>

*If $`a` detects $`y`, then $`f_*(a)` detects $`f(y)`.*

</details>

## `killed-image`

3 kills the image of the map: by exactness of the homotopy groups for a boundary map from S/3, or because 3 kills the class that is multiplied.

- Kind: standard
- Used in: `threePrimary_stableStem_110_of_boundary`, `threePrimary_stableStem_109_of_boundary`
- Source: Ravenel, Complex cobordism, 2nd ed., the long exact sequence of a cofibre
- **Not read again yet**

In Lean (`KilledClasses.lean`, `KilledMap.killed`, fingerprint `6ca943523a66`):

```lean
  killed : ∀ y, p • map.hom y = 0
```

<details><summary>The comment in Lean</summary>

$`p` kills the image.

</details>

## `unstable-page`

For each of 569 cells: the unstable Adams spectral sequence at 2 converges to the 2-primary part of the group with a last page of these dimensions, and multiplication by 2 is h0 on it. For the cells (sphere, stem) = (10,46), (18,48), (28,49), (28,50), (32,50) and (33,50) this includes that no differential longer than d8 occurs, which is not shown.

- Kind: ours
- Used in: `sphere_groups`, `groups`, `card_of_page`
- Source: our programs programs/unadams; proofs/unstable-groups.md, §§21 to 23 and, for the condition on d8, the table exact_orders_stems_34_50 of data/atlas.yaml; the data of tests/fixtures/unstable_propagation.json
- Source: Lin, Wang, Xu, Zenodo 14875701, the stable differentials that the programs start from
- **Not read again yet**

In Lean (`UnstableCells.lean`, `Page`, fingerprint `0fd9a2a2a46a`):

```lean
structure Page (G : Type*) [AddCommGroup G] (C : Cell) where
  /-- The filtration. -/
  stage : ℕ → AddSubgroup G
  /-- It decreases. -/
  anti : Antitone stage
  /-- It begins with the whole group. -/
  stage_zero : stage 0 = ⊤
  /-- It ends with zero. -/
  stage_top : stage C.layers.length = ⊥
  /-- The class of an element of filtration `f` on the last page. -/
  symb : ∀ f, stage f →+ (Fin (C.dim f) → ZMod 2)
  /-- Each class has a representative. -/
  surj : ∀ f, Function.Surjective (symb f)
  /-- The elements of class zero are those of higher filtration. -/
  symb_eq_zero : ∀ f (x : stage f), symb f x = 0 ↔ (x : G) ∈ stage (f + 1)
  /-- $`2` raises the filtration. -/
  two_mem : ∀ f, ∀ x ∈ stage f, 2 • x ∈ stage (f + 1)
  /-- On classes it is `h0`. -/
  symb_two : ∀ f (x : stage f),
    symb (f + 1) ⟨2 • (x : G), two_mem f x x.2⟩ = C.h0 f (symb f x)
```

<details><summary>The comment in Lean</summary>

*The group `G` has the last page `C`*: convergence, and multiplication by $`2`.

</details>

## `unstable-maps`

For each map in the data there is a homomorphism of the groups (E, H, P, or a composition) that takes the one filtration to the other and induces on the last page the matrix given.

- Kind: ours
- Used in: `sphere_groups`, `groups`
- Source: proofs/unstable-groups.md, §10, rules 1 and 2 (which maps are homomorphisms); §25 for compositions
- **Not read again yet**

In Lean (`UnstableCertificate.lean`, `Hypotheses.maps`, fingerprint `bec4c6868e03`):

```lean
  maps : ∀ m ∈ W.maps.toList, ∃ φ : G m.source →+ G m.target,
    ∃ h : ∀ x ∈ (page m.source).stage m.sourceFiltration, φ x ∈ (page m.target).stage m.targetFiltration,
      ∀ x : (page m.source).stage m.sourceFiltration, (page m.target).symb m.targetFiltration ⟨φ x, h x x.2⟩ =
        linear _ _ m.columns ((page m.source).symb m.sourceFiltration x)
```

<details><summary>The comment in Lean</summary>

*The maps*: there is a homomorphism that does on these layers what the data say.

</details>

## `unstable-known`

90 groups in the stems up to 32 that are known.

- Kind: print
- Used in: `sphere_groups`, `groups`
- Source: the tables of the atlas for these stems, with their citations, data/atlas.yaml
- **Not read again yet**

In Lean (`UnstableCertificate.lean`, `Hypotheses.groups`, fingerprint `4a83229335d7`):

```lean
  groups : ∀ g ∈ W.groups.toList,
    Nonempty (G g.1 ≃+ ∀ j : Fin g.2.length, ZMod (2 ^ g.2.get j))
```

<details><summary>The comment in Lean</summary>

*The known groups.*

</details>

## `unstable-assumed`

454 statements that a class of the last page has a representative of the order its chain says: the hidden extensions that are excluded. Neither the degrees nor the maps give them in the data; the atlas has them from the arguments of proofs/unstable-groups.md, or from the sources of its tables.

- Kind: ours
- Used in: `sphere_groups`, `groups`
- Source: proofs/unstable-groups.md, §§7 to 17, 23 and 24; some are read off groups of the printed sources of the atlas tables
- **Not read again yet**

In Lean (`UnstableCertificate.lean`, `Hypotheses.assumed`, fingerprint `5dc363e4c07a`):

```lean
  assumed : ∀ s ∈ W.steps.toList, s.why = .assumed →
    vec ((W.cell s.cell).dim s.tower.filtration) s.tower.gen ∈
      (page s.cell).killed s.tower.length s.tower.filtration
```

<details><summary>The comment in Lean</summary>

*The extensions that are not derived.*

</details>
