# Second reading: the stable stems 116, 119, 120, 127 and 128

A reading by a second instance of Claude (2026-12-26), not by a mathematician; nobody else has refereed it. The task was to refute claims of another instance about the order of the 2-primary part of five stems.
The five ranges are in `data/ext/stem-ranges-lwx-2.json`, with 4–7 for stem 120 (Konrad, 2026-12-26). The better lower ends in 127 and 128 and the consequences for 112, 113 and 121 (§7) are in since 2026-12-27, after another reading. Program: [`scripts/stems/weight_rule.py`](../scripts/stems/weight_rule.py), written without the code of the first reading; every number below is one of its outputs, or says otherwise.

## 1. Verdicts

A range $a$–$b$ means at least $2^a$ and at most $2^b$ elements.

| Stem | Range before | Claim | Verdict | What this reading gets |
|---|---|---|---|---|
| 116 | 7–9 | 8–9 | holds | the same |
| 119 | 7–14 | 8–14 | holds | the same |
| 120 | 2–8 | 3–8 | holds | 4–8 with $\bar\kappa^6\neq0$ (§6) |
| 127 | 13–24 | 15–24 | holds | the same |
| 128 | 4–20 | 6–20 | holds | 8–20 (§6) |

| Row from naturality | Verdict |
|---|---|
| $d_6(x_{113,10})$ contains $x_{112,16}$ | holds |
| $d_4(d_0x_{107,12})\neq0$ | holds; it contains $x_{120,20}$ |
| $d_3(x_{126,6})$ contains $h_5x_{94,8}$ | holds |
| so stem 120 is 3–7 | holds, from the second row alone; 4–7 with $\bar\kappa^6\neq0$ |

*Holds* means: the proof is complete as far as this reader can see, and the tables were read independently with the same result. It is conditional on the tables named in §5.
The two improvements (120 and 128) are this reader's own. The proof for 120 has been read by one more instance of Claude, which did not check the table entries it uses; the one for 128 was read again on 2026-12-27, with a program of its own, and gives $2^9$ (`stems-push.md` §18).

The proof of the first reading has one slip in a hypothesis (§3), and both programs had one gap (§4). Neither changes a result.

## 2. The rule

**Setting.** $E_r$ is the $\mathbb C$-motivic Adams spectral sequence at 2, with $d_r:(n,s,w)\to(n-1,s+r,w)$ for stem, filtration, weight. The class $\tau$ in $(0,0,-1)$ is a permanent cycle. $E_r^{cl}$ is the classical one. Standard facts:

- (a) $E_r[\tau^{-1}]=E_r^{cl}[\tau^{\pm1}]$. So a class of $E_r$ goes to 0 in $E_r^{cl}$ exactly if a power of $\tau$ kills it in $E_r$.
- (b) $S\to C\tau$ induces maps of spectral sequences; on $E_2$ the kernel is $\tau\cdot\mathrm{Ext}_{\mathbb C}$.

$F^v\subseteq\mathrm{Ext}^{cl}$ is the image of $\mathrm{Ext}_{\mathbb C}$ in weight $v$. It is a subspace, it grows when $v$ falls, and it needs no choice of a basis: "the weight of a class" is only short for the largest $v$ with the class in $F^v$.
$B_r^{cl}$ is what differentials shorter than $r$ hit. A number $v$ is *$r$-good* for a classical class $z$ that lives to $E_r^{cl}$ if some class of $\mathrm{Ext}_{\mathbb C}$ of weight $v$ over $z$ lives to $E_r$. If $v$ is $r$-good, so is every smaller number.

**Lemma 1 (one step).** Let $v$ be $m$-good for $z$, let $d_m(z)=0$ in $E_m^{cl}$, and let $T=(n-1,s+m)$. Suppose

- (H1) for each $a<m$: every element of $F^v\cap B_{a+1}^{cl}$ at $T$ is $d_a(x)$ modulo $B_a^{cl}$ for an $x$ for which $v$ is $a$-good;
- (H2) $\tau^k$ kills every $\tau$-torsion class of $\mathrm{Ext}_{\mathbb C}$ at $T$ in weight $v$.

Then $v-k$ is $(m+1)$-good for $z$.

*Proof.* Let $\tilde z$ of weight $v$ live to $E_m$ over $z$, and let $y\in\mathrm{Ext}_{\mathbb C}(T,v)$ represent $d_m(\tilde z)$. Its classical image lies in $F^v\cap B_m^{cl}$. Take the largest $a<m$ for which the image is not in $B_a^{cl}$. By (H1) it is $d_a(x)$ modulo $B_a^{cl}$, and $x$ has a lift $\tilde x$ of weight $v$ alive to $E_a$.
Let $u\in\mathrm{Ext}_{\mathbb C}(T,v)$ represent $d_a(\tilde x)$. As $a<m$, $u$ is 0 in $E_m$, so $y-u$ represents the same class of $E_m$ as $y$, and its image lies in $F^v\cap B_a^{cl}$. Repeat with a smaller $a$. In the end $y$ is replaced by some $t$ with classical image 0. By (a) for $r=2$, $t$ is $\tau$-torsion in $\mathrm{Ext}_{\mathbb C}$, so $\tau^kt=0$ and $d_m(\tau^k\tilde z)=0$. ∎

If (H1) fails for $v$, replace $\tilde z$ by $\tau\tilde z$ and $v$ by $v-1$, until it holds. This is where a lift loses weight although it meets no torsion.

**Lemma 2 (divisible by τ).** Let $\tilde z$ of weight $v$ live to $E_m$, and let $y\in\mathrm{Ext}_{\mathbb C}(T,v)$ represent $d_m(\tilde z)$. Then $y=\tau y'$ if one of these holds:

- (i) no differential of $C\tau$ shorter than $d_m$ arrives at $(T,v)$, and either $\tilde z$ is $\tau$ times a class of $\mathrm{Ext}_{\mathbb C}$, or no $d_m$ of $C\tau$ leaves the place of $\tilde z$ in weight $v$;
- (ii) in $C\tau$ every class of $E_2$ at $(T,v)$ supports a differential, or there is none.

*Proof.* (i) The image of $\tilde z$ in $E_m(C\tau)$ is 0, or its $d_m$ is. So the image $\bar y\in E_2(C\tau)$ is hit by a differential shorter than $d_m$; there is none, so $\bar y=0$, and (b) applies. (ii) $y$ is a permanent cycle, so $\bar y$ is one, and the only one is 0. ∎

In the proof of Lemma 1 each $u$ is then divisible by $\tau$ too, by the same argument, and so is $t$. So in case (i) or (ii) it is enough in (H2) to look at the torsion classes that are multiples of $\tau$.

**The weight rule.** If $v$ is $r$-good for $z$, then $d_r(z)\in F^v+B_r^{cl}$; in the cases of Lemma 2, $d_r(z)\in F^{v+1}+B_r^{cl}$. *Proof.* $d_r(z)$ is the image of $y$, or of $\tau y'$, and $y'$ has weight $v+1$. ∎

**Undetermined classes.** The table of Lin, Wang and Xu (LWX) gives a basis, and a row can be undetermined from $d_{r_0}$ on. The class that lives to $E_r$ is then a sum: the row, other undetermined rows of its place, and rows with a known $d_m$, $r_0\le m<r$. "No $d_r$ from this place" needs the rule for all such sums.

**Exclusion.** Let $C$ be spanned by the classes at the target that are permanent, undetermined or recorded as hit without a source, and $H$ by those that a known differential of any length hits. If $U\cap(C+H)\subseteq H$, where $U$ is the space from the rule, then no $d_r$ from the place kills anything beyond $H$. If the value of $d_r$ lay in $H$ and were not 0 on $E_r$, a source of a longer known differential would lose it.

## 3. The questions put to the proof

| Question | Answer |
|---|---|
| τ-torsion | A motivic differential onto a torsion class is invisible classically. The naive rule (weights must not fall) ignores this and is wrong 252 times on known differentials. (H2) pays for it. |
| Torsion that arises on a later page | Covered: $u$ is subtracted in $\mathrm{Ext}_{\mathbb C}$, so only torsion of $E_2$ is left. (H1) pays for it. |
| Hidden τ-extensions | They are the reason for "no shorter differential arrives" in Lemma 2 (i). If $d_a(\tilde z)=t$ with $\tau t=0$ and $\tau\{t\}$ is detected by $y$, then $d_m(\tau\tilde z)=y$ can happen with $y$ not divisible by τ. In $C\tau$ this shows as a $d_{m-a+1}$ onto $\bar y$, and Lemma 2 is silent. |
| Several classes in one place | $F^v$ is a subspace. Where it is not determined, the program uses a lower bound for sources and an upper bound for targets. At all seven targets that decide (§5) it is determined. |
| Crossing or longer differentials | The rule makes no statement about them and needs none: it speaks of $E_r$, page by page. |
| "Not this differential" or "not with this lift" | Not this differential. One good lift is enough, because the conclusion is about the classical $d_r(z)$. |
| Another source for the same target, another target for the same source | Not excluded by a single exclusion. The count in §6 therefore runs over all undetermined classes of the next stem and all targets. |

*The slip.* The first reading states (H1) for $F^v$ and then moves to a smaller weight $v_1$. The induction needs it for $F^{v_1}$, which is larger. Its program looks once and not again after the fall; this one repeats until nothing changes. No exclusion depends on it.

## 4. The comparison with the first reading (computed)

- Its 38 exclusions in the stems 98 to 127, and its 5 further ones, are all found here.
- Five more come out here: $d_{14}$, $d_{11}$, $d_{10}$, $d_{10}$, $d_9$ from $h_1h_6^2$, $x_{127,6}$, $h_1x_{126,6}$, $x_{127,7,2}+x_{127,7}$, $h_2x_{124,7}$ onto $x_{126,17}$. In stem 128 the difference is $d_7$ from the two classes of (128,11).
  Reason, by hand for (128,11): when a lift loses weight to an earlier boundary, it is replaced by a multiple of τ, so Lemma 2 (i) applies. The first program forgets this. That is safe, only weaker. None of the five changes a range.
- *The gap in both programs:* the value of an undetermined differential can be $c+y$ with $c$ permanent and $y$ hit later by a known differential. Then $c$ dies, and the weight of $c$ alone says nothing. Both programs looked at $c$ only. With such sums included (the set $H$ above) every exclusion stays.

**Tests on known differentials** (to stem 130, target filtration as in the table).

| | Number |
|---|---|
| known $d_r$, $r\ge3$ (206 to stem 90, 447 beyond) | 653 |
| forbidden by the rule | **0** |
| forbidden if the rule claimed one weight more | 370 |
| forbidden without the loss from torsion (H2) | 252 |
| forbidden without the loss from boundaries (H1) | 3 |
| places where the rule leaves out some class that could have been the value | 52 (15 to stem 90) |

So the 653 are not 653 equal tests. 370 of them would notice a rule that is too strong by one. (H1) is tested by 3 only and rests on the proof. Only 52 are of the kind that is used here, where the rule decides between possible values.
The description of the data set (`instructions.pdf`, pp. 11 and 13) names as inputs $d_2$ from secondary Steenrod operations and three differentials put in by hand; it mentions neither τ nor motivic homotopy. So the test is independent of the weights and of $C\tau$. The 653 are not independent of each other: many are products of others.

## 5. What the results rest on

**The decisive exclusions.** $v$ is the good weight of the source at that page, the target has the weight in the last column exactly, and the rule asks for at least $v+1$.

| Stem | Sources | cannot hit | $v$ | weight |
|---|---|---|---|---|
| 116 | (117,7), (117,10) | $h_0d_0x_{102,15}+h_0^4x_{116,16}$ (116,20) and $h_0$ times it (116,21) | 60 | 60 |
| 119, 120 | $h_4x_{105,15}+h_3^2x_{106,14}$ (120,16) | $h_0x_{119,22}$ (119,23), its last target: so it is permanent | 62 | 62 |
| 120 | all six in stem 121 | $h_1x_{119,20}$ (120,21) | 62 | 62 |
| 127, 128 | both of (128,11), both of (128,12) | $h_1x_{126,17}$ (127,18): with the next line they are permanent | 66 | 66 |
| 127, 128 | all in stem 128 from filtration 6 on | $h_1x_{126,18}$ (127,19) | 66 | 66 |
| 127, 128 | the same | $x_{127,21}+g^3C''$ (127,21) | 65 or 66 | 65 |

**The entries of our own tables, and the second checks.**

1. *Weights:* `data/ext/motivic-c-large.csv.gz`, columns `weight` and `tau_torsion`, at the places of the table above and between source and target. Three checks. The number of free classes equals the dimension in the LWX table in every place to stem 131, filtration 70.
   The spaces $F^v$ were found from products in the LWX table; the ranks of $h_0,\dots,h_6$ on them agree with the products in our table in all 19,844 cases that can be compared, and those products were not used to find them. $E_2(C\tau)$ computed from this table agrees with that of `algnov`, another program, in all 17,468 places to stem 131.
2. *Differentials of $C\tau$:* `algnov-180.csv`. After removing every use that is not needed, only the last step uses it, at six places (stem, filtration, weight): (116,20,60), (116,21,60), (119,23,62), (120,21,62), (127,18,66), (127,19,66). Needed is that no differential shorter than the one excluded arrives there. The table has none there except a $d_7$ at (127,18,66), which is not shorter than the $d_6$ and $d_7$ in question.
   The target (127,21) and one of the two classes gained in stem 127 need no $C\tau$ at all; without it 127 is 14–24 and the other four claims fall back to the published ranges.
   - The two entries for stem 116 are in the published machine table of Isaksen, Wang and Xu (Zenodo 6987227, `algNovikov-machine.csv`): $v_0^4v_2^{12}[4\text{-}8]$ and $v_0^5v_2^{12}[4\text{-}8]$, neither the value of a differential. That table ends at weight 61.
   - The other four have no published table to compare with. The dangerous mistake is an arrival that the table misses. The known differentials of LWX force 370 arrivals in $C\tau$, 87 of them in the stems 121 to 130: **none is missing**. This tests the kind of mistake, not the four entries themselves.
   - *Not done:* a second program for $\mathrm{Ext}_{BP_*BP}$ in the internal degrees 124 and 132. That is not a small computation.
3. *LWX:* their table of the sphere (Zenodo 14875701), with the reading of its levels as in [`stem-bounds.md`](stem-bounds.md) §6. The first open pages are taken as given.
4. The published ranges with their settled classes ([`stem-bounds.md`](stem-bounds.md) §6): what the image of J and tmf see, $\theta_6$ and $\eta_7$.

## 6. The count

Lower end: the permanent classes, less the largest number of them that the undetermined classes of the next stem can hit, each at most one, with the excluded pairs left out (a matching; no class counts twice). Upper end: permanent and undetermined classes. Without the rule the program gives the range of the file before these five in every stem from 91 to 128.

| Stem | permanent (of them new) | undetermined below them | can still be hit | lower | undetermined in the stem | upper |
|---|---|---|---|---|---|---|
| 116 | 9 | (117,7), (117,10) | 1: both reach only (116,17), one class | 8 | 0 | 9 |
| 119 | 10 | (120,12), (120,14) | 2 | 8 | 4 | 14 |
| 120 | 6 (1) | six in stem 121 | 3: two in (120,20), $g^6$ | 3 | 2 | 8 |
| 127 | 20 | five in stem 128 | 5 | 15 | 4 | 24 |
| 128 | 15 (4) | nine in stem 129 | 7 | 8 | 5 | 20 |

The upper ends do not move. With only the two classes of (128,12) permanent, as in the claim, stem 128 has 13 and 7: that is the claimed 6.

**Stem 120, at least $2^4$ (ours; first proved here, read once more).** $\bar\kappa^6\ne0$ (Behrens, Hill, Hopkins and Mahowald, arXiv 1708.06854v4, Proposition 12.1). Its filtration is at least 24. If $g^6$ (120,24) were hit, it would be at least 25, and the only class of stem 120 there is the image of J in (120,59). An element detected by that class is not zero in the $K(1)$-local sphere, while $\bar\kappa$ goes to $\pi_{20}L_{K(1)}S=0$.
So $g^6$ is not hit. Then at most two of the six permanent classes can be hit. The published range uses the same proposition, but only for "at least $2^2$".

**Stem 128, at least $2^8$ (ours; now $2^9$, `stems-push.md` §18).** $h_0x_{128,10,2}$ and $h_5x_{97,10}$ in (128,11) start with weight 68. Torsion at (127,13) and (127,14) costs one each. In weight 66 there is no torsion from (127,15) to (127,18), and the sources of the earlier boundaries allow 66. The lift is a multiple of τ and nothing shorter than $d_7$ arrives at (127,18,66), so $d_7$ lies in $F^{67}$; $h_1x_{126,17}$ has weight 66. $d_8$ and $d_{10}$ fall in the same way, and nothing else is left.

## 7. The three rows

They use only the tables of LWX and naturality: if $x$ lives to $E_r$ and its image has $d_r\neq0$, then $d_r(x)\ne0$.

- **$d_6(x_{113,10})$.** In the complex `CW_2_A_eta` (cells in dimensions 0, 1, 2) the images of $x_{113,10}$ and $x_{112,16}$ are the basis elements 3 of (113,10) and 3 of (112,16), and the table has $d_6(3)=3$, not hit before. The image of $h_3x_{105,15}$ is hit by a $d_2$. So $d_6(x_{113,10})=x_{112,16}$, perhaps plus $h_3x_{105,15}$.
  The file with the basis of this complex is empty in the copy on our disk. The basis was rebuilt from the relations, with the order of the basis found on six other complexes (it fits in all 4,670 places compared). Check: 774 $d_2$ and $d_3$ of the sphere go to those of the complex, none wrong.
- **$d_4(d_0x_{107,12})$.** In the cofibre of 2 the image is element 2 of (121,16), and $d_4(2)=3$, the image of $x_{120,20}$, not hit before. In the cofibre of σ the same. So $d_4(d_0x_{107,12})=x_{120,20}$, perhaps plus $h_0^2d_0x_{106,14}$.
- **$d_3(x_{126,6})$.** In the sphere $d_3(h_2x_{126,6})=h_0^2h_3D_2h_6=h_2\cdot h_5x_{94,8}$, not hit by a $d_2$. The other classes of (125,9) that could be added go under $h_2$ to 0 or to a class that a $d_2$ hits. So $d_3(x_{126,6})$ contains $h_5x_{94,8}$. This row does not touch stem 120.

LWX leave the rows undetermined although their tables contain the reason. Our explanation, that the exact value stays ambiguous, is a guess.

Consequences: the second row takes $x_{120,20}$, or its sum, out of stem 120: upper end 7, and the lower end stays (3, or 4 with $g^6$). The first two rows also give 112: 7–9, 113: 7–10, 121: 3–9 (computed; not part of the claims).

## 8. What is proved, computed, plausible

- *Proved, given the tables:* the rule (§2); the three rows (§7); $g^6$ is not hit (§6).
- *Computed, twice and independently:* the weights, the 43 exclusions, the five ranges.
- *Computed by one program only:* the differentials of $C\tau$ at the four places with weight 62 and 66. This is the weakest point.
- *Plausible only:* that the table of $C\tau$ is right there, from the 370 arrivals and from its agreement with the published table below.

## 9. What would refute it

| Claim | Refuted by |
|---|---|
| the rule | one correct classical $d_r$ whose value is not in $F^v+B_r$ |
| 116 | a differential that hits (116,20) or (116,21) |
| 119 | $d_7$ of (120,16) equal to $h_0x_{119,22}$; or an arrival in $C\tau$ at (119,23,62) by $d_2$ to $d_6$ |
| 120 | the same; or a proof that $h_1x_{119,20}$ is hit |
| 127, 128 | an arrival in $C\tau$ at (127,18,66) shorter than $d_7$, or any at (127,19,66) shorter than $d_{13}$; or a proof that a class of (128,11) or (128,12) dies |
| 120 at most $2^7$ | a mistake in the LWX tables of both cofibres, of 2 and of σ, at (121,16) |

## 10. Commands

LWX is the folder `kervaire_csv` of Zenodo 14875701, `algnov-180.csv` as in [`data/ext/README.md`](../data/ext/README.md). Each takes less than half a minute on one core.

```
uv run python scripts/stems/weight_rule.py LWX algnov-180.csv --compare
uv run python scripts/stems/weight_rule.py LWX algnov-180.csv --test
uv run python scripts/stems/weight_rule.py LWX algnov-180.csv --open 98 129
uv run python scripts/stems/weight_rule.py LWX algnov-180.csv --ranges
```

Not kept as programs: the search for the entries of $C\tau$ that are needed, the number 52 in §4, and the readings of §7.
