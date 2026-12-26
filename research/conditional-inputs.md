# The hypotheses of the conditional stems, as cards

*Written by `scripts/conditional_cards.py` from `conditional-inputs.yaml` and the Lean files; do not edit.*

The theorems in `lean/AtlasOfSpheres/Theory/Conditional/` say what follows if these 24 statements hold. None is proved in Lean, so what the
theorems are worth is decided here. What such a theorem gives and does not give: [`conditional-stems.md`](conditional-stems.md).

"Read again" means: by a reader who saw the claim, the Lean statement and the source, but not our notes. The readers so far are language models; no expert has
read this. *confirmed*: the source says it. *partly*: the source says less, or a step is missing; the note says which. *not checked*: the source was not at hand.
State: 16 confirmed, 3 not read again, 5 partly.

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

The map S -> S/2 gives a map of the Adams spectral sequences that converges to the map of the homotopy groups; both filtrations are finite; the sphere's sequence has the 2-primary stem as its limit; and an element goes to zero in S/2 if and only if it is twice an element. The last field, the rows, has cards of its own.

- Kind: standard
- Used in: `twoPrimary_stableStem_110_of_map`, `stableStem_110_of_map`, `twoPrimary_stem‹n›`
- Source: none named; a standard fact
- **Not read again yet**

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

For the rows of S -> S/2 with target in one filtration: the targets are independent; a target of a row of jump 0 is the image, on page 2, of a permanent cycle; no combination of the targets but zero is hit in S/2.

- Kind: table
- Used in: `twoPrimary_stableStem_110_of_map`, `stableStem_110_of_map`, `twoPrimary_stem‹n›`
- Source: Lin, Wang, Xu, Zenodo 14875701, cofseq_S0__C2__S0.csv, iC = 0; C2_AdamsE2_ss.csv
- Source: Lin, Wang, Xu, arXiv 2412.10876v2, (3.3) and (3.4) on p. 13, Notation 3.6 on p. 15
- Source: this atlas, scripts/conditional_map.py computes the image on page 2 from the relations of the data set; it is the target in all rows of jump 0 that are used
- **Not read again yet**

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
- **Not read again yet**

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

The stable stem 110 is finite.

- Kind: standard
- Used in: `stableStem_110`, `stableStem_110_of_map`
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

The stable stem 110 has no element of prime order 5 or more.

- Kind: print
- Used in: `stableStem_110`, `stableStem_110_of_map`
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
- Used in: `threePrimary_stableStem_109`, `threePrimary_stableStem_110`, `stableStem_110`, `stableStem_110_of_map`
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
- Used in: `threePrimary_stableStem_109`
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
- Used in: `threePrimary_stableStem_109`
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
- Used in: `threePrimary_stableStem_109`, `threePrimary_stableStem_110`, `stableStem_110`, `stableStem_110_of_map`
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
- Used in: `threePrimary_stableStem_109`, `threePrimary_stableStem_110`, `stableStem_110`, `stableStem_110_of_map`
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
- Used in: `threePrimary_stableStem_109`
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
