# The hypotheses of the conditional stems, as cards

*Written by `scripts/conditional_cards.py` from `conditional-inputs.yaml` and the Lean files; do not edit.*

The theorems in `lean/AtlasOfSpheres/Theory/Conditional/` say what follows if these 40 statements hold. None is proved in Lean, so what the
theorems are worth is decided here. What such a theorem gives and does not give: [`conditional-stems.md`](conditional-stems.md).

"Read again" means: by a reader who saw the claim, the Lean statement and the source, but not our notes. The readers so far are language models; no expert has
read this. *confirmed*: the source says it. *partly*: the source says less, or a step is missing; the note says which. *not checked*: the source was not at hand.
State: 35 confirmed, 5 partly.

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
- Used in: `twoPrimary_stableStem_110`, `twoPrimary_stableStem_110_of_map`, `stableStem_110`, `stableStem_110_of_map`, `twoPrimary_stem‹n›`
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
- Used in: `twoPrimary_stem‹n›`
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
- Used in: `twoPrimary_stem‹n›`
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
- Used in: `twoPrimary_stableStem_110_of_map`, `stableStem_110_of_map`, `twoPrimary_stem‹n›`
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

For the rows of S -> S/2 (for the stem 109: of S/2 -> S^1) with target in one filtration: the targets are independent; a target of a row of jump 0 is the image, on page 2, of a permanent cycle; no combination of the targets but zero is hit in the target of the map.

- Kind: table
- Used in: `twoPrimary_stableStem_110_of_map`, `stableStem_110_of_map`, `twoPrimary_stem‹n›`, `twoPrimary_stableStem_109`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_110_of_map`, `stableStem_110_of_map`, `twoPrimary_stem‹n›`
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

## `finite`

The stable stem 110 is finite; the same for 109.

- Kind: standard
- Used in: `stableStem_110`, `stableStem_110_of_map`, `stableStem_109`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 1.1.8 (Serre, p. 3)
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. Stated for unstable groups of spheres; the stable stem 110 is one of them by Freudenthal's theorem.

In Lean (`Stem110.lean`, `OnlyTwoAndThree.finite`, fingerprint `0320926eb8d0`):

```lean
  finite : Finite G
```

<details><summary>The comment in Lean</summary>

The group is finite.

</details>

## `primes-from-5`

The stable stem 110 has no element of prime order 5 or more; the same for 109.

- Kind: print
- Used in: `stableStem_110`, `stableStem_110_of_map`, `stableStem_109`
- Source: Ravenel, Complex cobordism, 2nd ed., Theorem 1.1.13 (image of J) and Theorem 1.1.14 (cokernel, in dimensions up to 3pq - 6), p. 5
- Read again on 2026-12-26 by a fresh agent (claude-opus-5-6): **confirmed**. At 5 the range 3pq-6 is 114, so 110 is inside, and it grows with p. The listed cokernel is in stems 38, 45, 76, 83, 86, 93, 114 at 5 and 82, 93 below 114 at 7, nothing in 110; for larger p the first class is above 110. The image of J has no odd torsion in degree 110.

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
- Used in: `threePrimary_stableStem_109`, `threePrimary_stableStem_110`, `stableStem_110`, `stableStem_110_of_map`, `stableStem_109`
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
- Used in: `threePrimary_stableStem_109`, `stableStem_109`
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
- Used in: `threePrimary_stableStem_109`, `stableStem_109`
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
- Used in: `threePrimary_stableStem_109`, `threePrimary_stableStem_110`, `stableStem_110`, `stableStem_110_of_map`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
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
- Used in: `twoPrimary_stableStem_109`, `stableStem_109`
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
