# Unstable groups from the unstable Adams spectral sequence

> **State:** a plan (2026-12-26). Konrad asked for a prototype of the unstable Adams spectral sequence at 2 for every sphere. Reading showed that the first half of it exists in print, so the plan starts from there. Stages 1 and 2 are done (§7), and so are the cells with two candidates that a comparison with a known group settles (§8); these groups are in the atlas. Whether to begin the general stage 3 is open.

## 1. What exists

Baer, *Automated proofs of unstable Adams differentials*, arXiv 2609.23984v1 (read for this note: §§1 and 2, the start of §3 and the section on higher differentials; the tables were read before, `docs/VERIFICATION.md`), with code and data under Apache 2.0 (Zenodo 22820890, `jfbaer/adams-ehp`; the data were used, the program was not run):

- The $E_2$ page $H^{s,f}\Lambda(n)$ of all spheres for $s+f\le76$, with the algebraic maps $E$, $H$, $P$, all compositions, and a map to $\operatorname{Ext}$ of $S/2$. Dimensions alone to $s+f<90$, not in the released data.
- Differentials $d_2$ to $d_8$, from the stable ones of the sphere and of $S/2$ by naturality and the unstable Leibniz rule, with proof chains.
- From these, the **orders** of the 2-primary groups for stems $\le50$, exactly or between two bounds. The atlas has them (`baer_orders_stems_33_50`, SPEC §2.3.2).
- Announced (§1.4 there): joint work with Balderrama, Belmont and Isaksen on all metastable groups whose stabilizations lie in the stems 0 to 66.

So a program of our own for $E_2$ would repeat known work. What the paper does not give is the **groups**, and it leaves some orders open.

**Not over ℂ.** Balderrama, Culver and Quigley (arXiv 2112.07479v5, §1.3.3) say that a motivic unstable Adams spectral sequence is much more delicate. We found no such spectral sequence in two web searches; that is no proof that there is none.

## 2. What is open in the atlas

Cells of `baer_orders_stems_33_50`, counted 2026-12-26, before the groups of §7 were entered. Metastable means $s\le3n-4$.

| | cells | order known, group not | one factor 2 open | more open |
|---|---|---|---|---|
| unstable, $s>3n-4$ ($n\le17$) | 229 | **122** | 62 | 45 |
| metastable | 401 | 292 | 75 | 34 |

The unstable part is the aim: the announced work does not cover it.

## 3. The test that was run

`scripts/tables/unstable_ext.py`: a Curtis algorithm in Python (conventions of (2.1) in Baer), all spheres at once: a class has a leading monomial $\lambda_I$, is born on $S^{i_1+1}$ and dies on a later sphere or never.

- The classes that never die agree with `classical-2.json` in all 81 degrees with $0<s+f\le27$.
- For $n\le16$, stems 1 to 15, the $E_2$ page equals Baer's order in 121 of 126 finite groups, is larger in 5 (all in stems 14 and 15, where there are differentials) and never smaller.
- Cost: 2 seconds to $s+f=27$, 86 seconds to 32, growing by about 2 in each degree or more. Enough as an independent check in low degrees; to 76 one takes the published data.

## 4. Stages

Each ends with a test, and the work can stop there.

| | Stage | Test | Needs |
|---|---|---|---|
| 1 | Read the published $E_2$ page, maps and compositions; keep the test of §3 as a script with a test | ranks equal ours for all spheres to $s+f=27$; stable classes equal our large table to 76 | download of about 25 MB from Zenodo; no computation |
| 2 | $E_\infty$ from the published differentials, the columns under $h_0$ (composition with $\lambda_0$ on the right), and from them the **list of possible groups** of each cell | blind on stems $\le32$: the known group is on every list | minutes |
| 3 | Shorten the lists: James's EHP sequence (`scripts/atlas/sequences.py`), the splittings of $S^2$, $S^4$, $S^8$, the stable group, products with elements of order 2, known exponents | blind again; count of the lists with one group | a source with a locator for each rule |
| 4 | The open orders: put in what Baer left out on purpose, the known groups to stem 32, and see which differentials follow | no contradiction; number of ranges that shrink | stages 2 and 3 |
| 5 | Groups that are forced enter the atlas as "concluded here" | a second reader for each kind of argument | **Konrad's word** |

**Point of decision: after stage 2.** If it leaves one group in few of the 122 cells, and stage 3 adds little, stop, and keep the shorter lists as information only.

## 5. What can go wrong

- **Hidden extensions by 2.** $h_0$ in $E_\infty$ gives only the extensions that are seen in filtration one. A list has to allow every hidden one that the filtrations permit. This is where most of the work will be, and it may leave many lists long.
- **Composition is not symmetric.** Twice a class is composition with 2 on the right, $\alpha\circ2$. On the left, $2\circ\alpha$ differs from it by a Whitehead product with the Hopf invariant of $\alpha$. The convention is to be tested on $\pi_7(S^4)$ and $\pi_{15}(S^8)$.
- **Naturality of names.** A class of $H\Lambda(n)$ is given by a leading monomial, so only up to classes with smaller ones; compositions must be taken with the published cycle representatives.
- **Trust.** The differentials are from an unrefereed preprint with machine proofs. They end with $d_8$; that no longer one occurs in the first 50 stems rests there on Davis–Mahowald (1990), whose details the author has not all verified, and on announced work. The orders in the atlas rest on the same; the 25 groups of §7 do not, they have an argument of their own. A group from this plan rests on them and must say so (`proofs_unchecked`).

## 6. Not planned

$E_2$ beyond $s+f=76$ (the cycles to 90 take more than 50 GB, §1.1 there), odd primes, and a page with charts of our own (the paper has interactive ones; link to them).

## 7. Results of stages 1 and 2 (2026-12-26)

**Stage 1.** The published $E_2$ page agrees with our own program for $S^2$ to $S^{29}$ in all 10,584 places with $s+f\le27$, and stably with our large table for $s+f\le76$, except in stem 0, where the published tower under $h_0$ is cut off.

**Stage 2.** `scripts/stems/unstable_groups.py` lists for each cell every group whose Adams filtration has the published last page as quotients, with doubling as $h_0$ says. Large cells are only sampled; then the list may lack groups.

- The dimensions of the last page add up to Baer's upper bound in all 1,297 cells of the tables.
- Blind: the group the atlas knows is on the list in all 571 cells with a complete list, 454 of them in stems $\le32$. In 142 of the 454 it is the only one.
- The enumeration agrees with all choices tried one by one in 136 random small cases.

| Cells in the stems 33 to 50, order known, group not | one group | two | three or more | only sampled, at least two |
|---|---|---|---|---|
| unstable, 122 | **7** | 17 | 68 | 30 |
| metastable, 279 | **18** | 29 | 120 | 112 |

The 292 metastable cells of §2 contain 13 whose group the atlas has from another table (stems 34 to 37, $n\ge30$).

The seven, 2-primary, by $(n,s)$:

| $(2,40)$, $(3,39)$ | $(7,37)$ | $(7,45)$ | $(9,36)$ | $(9,44)$ | $(15,44)$ |
|---|---|---|---|---|---|
| $(\mathbb{Z}/2)^2$ | $(\mathbb{Z}/2)^3$ | $(\mathbb{Z}/2)^3$ | $(\mathbb{Z}/2)^2$ | $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$ | $\mathbb{Z}/8$ |

The first two are the same group, as $\pi_i(S^2)\cong\pi_i(S^3)$. The 18: $(16,44)$, $(17,44)$, $(22,36)$, $(22,37)$, $(23,37)$, $(26,36)$, $(27,36)$, $(29,38)$, $(30,36)$, $(31,43)$, $(31,44)$, $(32,43)$, $(32,44)$, $(33,43)$, $(33,44)$, $(34,43)$, $(35,44)$, $(38,44)$; the script prints the groups.

**In the atlas (Konrad, 2026-12-26):** all 25, as `unstable_last_page_groups_stems_36_45`, concluded here; the argument is in its sketch. A second reader, another instance of Claude with a program of its own, was given 40 cells without the results and found the same 25 (and $(23,36)$, of order 2, which the atlas had).

**No differential after $d_8$** in the 25 places: for degree reasons one is possible in 18 of them, always into the filtrations 17 to 19 of the stem 35 or 21 to 23 of the stem 43. There the page has one class in each filtration, and it suspends to a class of the stable summand $\mathbb{Z}/8$, the image of $J$, which is no boundary.

**So,** by the rule of §4: few groups are forced, and the cheapest part of stage 3 adds little. The splittings of $\pi_i(S^2)$, $\pi_i(S^4)$ and $\pi_i(S^8)$, tried on all lists, contradict none and settle one more cell, $(2,34)$. Two other tools, the exponent of $S^3$ and the suspension, do more (§8).

## 8. Two candidates, one comparison (2026-12-27)

32 more groups, table `unstable_compared_groups_stems_34_49`. The argument is ours; nobody outside has refereed it. `scripts/tables/unstable_comparison.py` repeats it by trying all choices, and prints for each longer differential the map that excludes it; `tests/test_unstable_comparison.py` runs it on saved pages. Groups are 2-primary parts, $x_f$ is an element whose class has filtration $f$, and cells are $(n,s)$.

**What is used.**

- (a) Doubling takes $F^f$ to $F^{f+1}$, and is $h_0$ on the last page (§7). So the order of $2G$ is at least $2^r$, $r$ the rank of $h_0$ on the page. It is larger only if some $2x$ has a class that is no $h_0$-multiple; then $h_0$ is 0 on the class of a suitable $x$, and $2x$ lies at least two filtrations higher.
- (b) The suspension and James's map $H$ are maps of spectral sequences, and composition obeys a Leibniz rule (Baer, Propositions 2.1 and 2.2, v1, pp. 3–4). The values on the last page are in the data. A map of spectral sequences may raise the filtration: a class that goes to 0 on the page stands for elements that go somewhere higher, and both programs allow every such value.
- (c) The last page of the data has the order of the known group in the stable stems 20, 25 to 28, 35 to 38, 40 to 45, 48 and 49, and in the cells $(3,25)$, $(19,27)$, $(21,26)$, $(21,27)$, known from Mimura, Mori and Oda. So every class there survives and is no boundary, whatever the length of the differential.
- (d) $\pi_*(S^3)$ has no element of order 8 (James 1957, Corollary 1.22, p. 80, with $n=2$; stated for all homotopy groups of $S^{n+1}$, $n$ even).

**Longer differentials.** The data end with $d_8$. Baer's arXiv v1 does not say what happens after that; the manuscript in the data set does (`paper/lambda.tex`, "Higher differentials"): longer ones are possible for degree reasons, and are ruled out by work not all of whose details the author has verified. So we exclude them ourselves. In each cell all $d_r$, $r>8$, that the degrees allow, in and out, have a target that is nonzero under a map to a page of (c), or sources that carry no such differential. A target that is hit goes to one that is hit, so it is not hit. For the three cells asked about first:

1. $(15,43)$, page $10,21,22,23$. Into it: only the classes 21, 22, 23 can be hit, from the filtrations 4 to 6 of the stem 44; they suspend to the three classes of $\pi^s_{43}\cong\mathbb{Z}/8$. Out of it: only $d_{12}(x_{10})$, into filtration 22 of the stem 42; that class suspends to a nonzero one of $\pi^s_{42}$.
2. $(3,45)$, page $9,10,24$. Into it: $d_{14}$ from filtration 10 of the stem 46 into 24; under $H$ the class 24 goes to $(5,43)$ and on to the class 23 of $\pi^s_{43}$. Out of it: from 9 and 10 into the classes 22 and 23 of the stem 44. The class 23 goes under $H$ to a nonzero one of $\pi^s_{42}$. For 22 the sources are cycles: $x_9$ is the product of the class of filtration 5 in $(3,25)$ and that of filtration 4 in the stable stem 20 (`data/compositions.csv`: `3_25_5,28_20_4,3_45_9`), both permanent by (c), so it stands for a composition of an element of $\pi_{28}(S^3)$ with $\bar\kappa$; and $x_{10}=h_0x_9$.
3. $(3,41)$, page $10,11,20,21$. Into it: 20 and 21, nonzero in $\pi^s_{41}$. Out of it: $d_9$ into 19 of the stem 40, nonzero in $\pi^s_{40}$.

In the other cells the targets are nonzero in the stable stem, except these. Under $H$: filtration 15 and 16 of the stem 36 of $S^{10}$, in $(19,27)$; 15 of the stem 36 and 16 of the stem 37 of $S^{11}$, in $(21,26)$ and $(21,27)$; 13 of $(19,43)$ and 15 of $(19,44)$, in the stable stems 25 and 26. For 14 of $(19,44)$ and for 13 and 14 of $(21,44)$ the sources are the classes of filtration 3, 4 and 5 in the stem 45. All of them come from $S^{17}$, where the stem 44 ends with filtration 6; so they carry no $d_r$, $r>8$, there, and none on $S^{19}$ and $S^{21}$. No such differential is possible in or out of $(9,37)$, $(9,45)$, $(21,37)$ and the cells $n\ge30$ in the stems 37 and 38.

**The groups.**

1. *$S^3$ and $S^2$.* On $(3,45)$ $h_0x_9=x_{10}$, so there is an element of order 4; the order is 8 and by (d) the group is not $\mathbb{Z}/8$: $\mathbb{Z}/4\oplus\mathbb{Z}/2$. On $(3,41)$ the candidates are $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$ and $\mathbb{Z}/8\oplus\mathbb{Z}/2$; by (d) the first. The Hopf bundle gives $(2,46)$ and $(2,42)$, and $(2,34)$ from $\pi_{36}(S^3)$, $(\mathbb{Z}/2)^3$ (`stem_33_low_spheres`). The atlas does not carry these by the rule `classical_hopf_iso`, because that rule is stated on the integral base and a 2-primary value is on a base of its own; the tables therefore list the cells of $S^2$, as this one does.
2. *Stem 43*, $n=15,16,17,35,37$. The page is the tower $21,22,23$ and one or two classes in filtrations below 11 with $h_0=0$. By (a) $2G$ is larger than $h_0$ shows only if some $2x$ has class 21. Such an element suspends to a generator of $\pi^s_{43}\cong\mathbb{Z}/8$, which is not divisible by 2. So $|2G|=4$, and the group is $\mathbb{Z}/8\oplus\mathbb{Z}/2$ for $n=15,17$ and $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$ for $n=16,35,37$.
3. *Stem 49*, $n=37,38,42,43$. The classes 24 and 25 go to the two of $\pi^s_{49}\cong(\mathbb{Z}/2)^2$, where all doubles are 0. So no $2x\ne0$ lies in $F^{24}$, and $h_0$ on the classes 3, 4, 5 gives $\mathbb{Z}/8$, $\mathbb{Z}/8$, $\mathbb{Z}/4$, $\mathbb{Z}/2$ beside $(\mathbb{Z}/2)^2$.
4. *Stem 37*, $n=30,31,32$. A double not seen by $h_0$ lies in $F^5$ and involves the class that goes to filtration 5 of $\pi^s_{37}\cong(\mathbb{Z}/2)^2$; doubles are 0 there. So $|2G|$ is 2, 1, 1.
5. *Stem 38*, $n=30$ to $33$. Such a double comes from filtration 4 and lies in $F^6$ with a class that goes to filtration 6 of $\pi^s_{38}\cong\mathbb{Z}/2\oplus\mathbb{Z}/4$; but the only double $\ne0$ there has filtration 5. So $|2G|=2^4,2^4,2^7,2^4$, the smaller of the two candidates' values.
6. *$(9,45)$*, page $7,7,7,8,9$ with $h_0$ from the third 7 to 8. A double not seen by $h_0$ is $2x$, of class 9, with $x$ in the class of one of the first two or their sum. These suspend to 0 on the page, so $x$ goes to $F^8\pi^s_{45}=F^9\pi^s_{45}$, of order 2, and $2x$ to 0; but the class 9 stays nonzero. So $|2G|=2$: $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$.
7. *Stem 44*, $n=19,21,30,34$. $\pi_{61}(S^{17})\cong\mathbb{Z}/8$ (`unstable_last_page_groups_stems_36_45`), and its class 4 goes to the class 4 on $S^n$ and on to a generator of $\pi^s_{44}\cong\mathbb{Z}/8$. So the generator has an image of order 8 in $G$ and $G=\mathbb{Z}/8\oplus K$, $K$ the kernel of stabilization. For $n=19,21$ $K$ is the part $14,15$ or $13,14$ with $h_0=0$: $(\mathbb{Z}/2)^2$. For $n=30,34$ an $x_6$ in $K$ has the tower $6,\dots,10$ or $6,7,8$ under $h_0$, as many classes as $K$ has: $\mathbb{Z}/32$, $\mathbb{Z}/8$.
8. *$(10,37)$*, page $6,7,7,7,8$, $h_0=0$. Only $2x_6$, in filtration 8, is open. The class 6 comes from $\pi_{44}(S^7)\cong(\mathbb{Z}/2)^3$, so some $x_6$ has order 2, and $2F^7\subset F^9=0$: $(\mathbb{Z}/2)^5$.
9. *$(9,37)$*, page $5,6,7$, $h_0=0$. If $2x_5\ne0$, it has the class 7, which stays nonzero on $S^{10}$; but there all doubles are 0 by 8: $(\mathbb{Z}/2)^3$.
10. *$(11,37)$*, page $6,7,7,16$, $h_0=0$. The first three classes come from $S^{10}$, so from elements of order 2, and $2F^{16}=0$: $(\mathbb{Z}/2)^4$.
11. *$(21,37)$*, page $5,6,7,11$ with $h_0$ from 5 to 7. Only $2x_7$, in filtration 11, is open. The class 7 comes from $S^{10}$, so from an element of order 2, and $2x_{11}=0$: $\mathbb{Z}/8\oplus\mathbb{Z}/2$.
12. *$(11,36)$*, page $5,6,14,15$, $h_0=0$; three candidates. The classes 5 and 6 come from $\pi_{45}(S^9)\cong(\mathbb{Z}/2)^2$, and $2F^{14}\subset F^{16}=0$: $(\mathbb{Z}/2)^4$.
13. *$(10,36)$*, page $5,5,6,6,14,15,16$ with $h_0$ from 14 to 16. Only a $2x$ of class 14 is open. That class stays nonzero on $S^{11}$, where all doubles are 0 by 12: $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^4$.

**Second reading** (2026-12-27), another instance of Claude: with a program of its own, and without knowing the results, it found the same 32 groups. It compares all spheres of a stem at once and uses the suspension, the known groups, the exponent of $S^3$ and, for $(2,34)$, the Hopf bundle. In the stems 1 to 32, with all unstable groups of the stem withheld, it found the known group in 306 of 403 places, left it among several in 97 and contradicted it in none (42 more were too large). The exclusion of longer differentials without the map to $\mathbb{S}/2$ is from this reading; nobody has read it a second time.

**Check.** In 19 other places with two candidates the atlas has the group from another source ($(3,33)$ and near the stable range). The comparison with the stable group leaves exactly that group in all 19. The orders agree with Baer's tables in all 32.

**What rests on what.** All on Baer's $E_8$ page with its maps, and so on his $d_2$ to $d_8$. For some of these he needs the map to the Adams spectral sequence of $\mathbb{S}/2$ (Theorem 2.5 there, with a sketch of a proof), above all on $S^3$ and $S^5$; our own steps do not use it. On other groups that we concluded: step 7 on $(17,44)$, step 8 on $(7,37)$, step 12 on $(9,36)$, steps 9 to 11 on step 8, step 13 on step 12.

**Not settled by this,** of the cells with two candidates: $(3,36)$ and $(3,37)$ with their copies $(2,37)$ and $(2,38)$, $(7,44)$, $(13,37)$, $(17,36)$, $(19,38)$, $(21,38)$, $(25,37)$, $(25,38)$, $(25,44)$, $(26,37)$, $(29,36)$, $(37,44)$. In each the second candidate passes the comparison with the stable group and with the neighbours that were tried. Cells with three or more candidates were not worked out; in a trial the comparison left one group in ten of them: $(13,36)$, $(15,37)$, $(19,37)$, $(26,43)$, $(38,43)$, $(18,44)$, $(34,49)$, $(39,49)$, $(40,49)$, $(41,49)$. Longer differentials were not looked at there, so they are not in the atlas.

## 9. Beyond stem 50: the metastable range (2026-12-27)

**What is new.** 233 integral groups $\pi_{n+s}(S^n)$ with $51\le s\le89$, most of them with $5\le s-n\le12$: `metastable_groups_stems_51_89` (192) and `metastable_groups_stems_61_67` (41). Four infinite families in which the suspension to the stable group is an isomorphism: `metastable_stabilization_iso`.

**The families, with proof.** Let $s=n+k$. $E^\infty\colon\pi_{n+s}(S^n)\to\pi^s_s$ is an isomorphism at 2 for

| $k$ | $n$ | whole groups |
|---|---|---|
| 4 | $5$ mod 8, $n\ge5$ | isomorphism |
| 5 | $4$ mod 8, $n\ge12$ | isomorphism |
| 11 | $1$ mod 8, $n\ge9$ | isomorphism |
| 12 | $0$ mod 8, $n\ge8$ | $\pi^s_s\oplus\mathbb{Z}/3$ |
| 13 | $15$ mod 16 | isomorphism |

*Proof.* Here $s\le3n-4$, so $\pi^s_{s+1}(P_n)\to\pi_{n+s}(S^n)\to\pi^s_s\to\pi^s_s(P_n)$ is exact at 2. $\mathrm{Ext}(P_n)$ is $0$ in the stems $n+k$ and $n+k+1$ (computed for all $n$ mod 16; for these $k$ nothing else matters), so both outer groups are $0$. At an odd prime $p$ and $n$ odd the group is stable, as $s<p(n+1)-3$. For $n$ even it is $\pi_{n+s-1}(S^{n-1})\oplus\pi_{n+s}(S^{2n-1})$ (Serre), and the second summand is the $p$-part of $\pi^s_{k+1}$: $0$ for $k=5$, $\mathbb{Z}/3$ for $k=12$. ∎

**The kernel.** `scripts/stems/metastable_groups.py` has $K=\pi^s_{n+j}(P_n)$ for $5\le j\le13$ and all $n$ mod 16, and computes $\mathrm{Ext}(P_n)$ beside it. In 124 of the 144 places $\mathrm{Ext}$ with its $h_0$ is the group. In the other 20, all with $n+j\equiv6,7$ mod 8, the cell in dimension $n+j$ or $n+j+1$ supports differentials; their number is known from the image of $J$, and with it all agree. In Mahowald's Table 4.1 (1967) one place differs: $\pi_{n+11}(P_n)$, $n\equiv12$ mod 16, is printed as $\mathbb{Z}/16\oplus\mathbb{Z}/8$. There is an $h_0$-tower of length 5, and the order is $2^7$; so it is $\mathbb{Z}/32\oplus\mathbb{Z}/4$, in agreement with the known $\pi_{34}(S^{12})$.

**What each group rests on.** The 2-primary stable stems and the filtrations of their classes, for all. The brackets $\langle\alpha,2,\theta_5\rangle$ of Isaksen, Wang and Xu in the stems 68 to 72 and 76 to 79 and for $\pi_{161}(S^{77})$. Our own stable groups in the stems 82 and 84 to 87. Baer's preprint for 29 groups of the second table.

**Two readings.** The second reader wrote own programs, found all groups again, and repaired two steps (the bracket with $\kappa$; the class of order 2 in the stem 71). In three places of a list of two candidates, which is not in the atlas, it found the order wrong by a factor 2.

**Open next to this.** The classes $p_1$ (70), $x_1$ (79), $h_2h_4h_6$ (81), $gh_6+h_2e_2$ (83), $h_1f_2$ (85) and $h_1^2c_3$ (87): does each lift to the spheres with $s-n\le12$? A second source for $\theta_5$ on $S^{55}$ and $S^{56}$.

