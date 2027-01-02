# Unstable groups from the unstable Adams spectral sequence

> **State:** the argument behind the groups in the atlas, and what is still planned. Begun as a plan (2026-12-26): Konrad asked for a prototype of the unstable Adams spectral sequence at 2 for every sphere. Reading showed that the first half of it exists in print, so the plan starts from there. Stages 1 and 2 are done (§7), and so are the cells with two candidates that a comparison with a known group settles (§8); these groups are in the atlas. All spheres at once, in two independent ways: §10 (in the atlas) and §11.

## 1. What exists

Baer, *Automated proofs of unstable Adams differentials*, arXiv 2609.23984v1 (read for this note: §§1 and 2, the start of §3 and the section on higher differentials; the tables were read before, `docs/VERIFICATION.md`), with code and data under Apache 2.0 (Zenodo 22820890, `jfbaer/adams-ehp`; the data were used, the program was not run):

- The $E_2$ page $H^{s,f}\Lambda(n)$ of all spheres for $s+f\le76$, with the algebraic maps $E$, $H$, $P$, all compositions, and a map to $\operatorname{Ext}$ of $S/2$. Dimensions alone to $s+f<90$, not in the released data.
- Differentials $d_2$ to $d_8$, from the stable ones of the sphere and of $S/2$ by naturality and the unstable Leibniz rule, with proof chains.
- From these, the **orders** of the 2-primary groups for stems $\le50$, exactly or between two bounds. The atlas has them (`baer_orders_stems_33_50`, SPEC §3.5).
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

**Open next to this: closed (2026-12-31).** (The classes $p_1$ (70) and $x_1$ (79) lift to $S^{57}$ and $S^{62}$, so to all larger spheres: §16 and §19.) The classes $gh_6+h_2e_2$ (83), $h_1f_2$ (85) and $h_1^2c_3$ (87) go to 0 in the $K(1)$-local sphere, so §12 lifts them for $s-n\le12$; its table has the groups. $h_2h_4h_6$ (81) and $\theta_5$ are below.

**$\theta_5$ comes from $S^{55}$, and $h_2h_4h_6$ from $S^{69}$** (ours). Notation: $\Lambda$ the lambda algebra, $\Lambda(n)$ the admissible words with first index below $n$ ($E_2$ for $S^n$), and $0\to\Lambda(n)\to\Lambda\to\Lambda/\Lambda(n)\to0$, the quotient being $E_1$ for $P_n$ with the filtration lowered by one. The obstruction to lifting a permanent stable $x$ is $J(x)\in\pi^s_s(P_n)$; if $x$ is detected by a word of $\Lambda(n)$, then $J(x)$ has a higher filtration than usual, and a class $c$ of $\mathrm{Ext}(P_n)$ that detects $J(x)$ has boundary detected by the differential of that word in the spectral sequence of $S^n$ (geometric boundary theorem, used without reading a source for this note). The homologies were computed with `scripts/stems/metastable_groups.py`; the differentials of composites with the Leibniz rule of §25.

- $\theta_5$, $n=55$. $h_5^2=\lambda_{31}\lambda_{31}$ lies in $\Lambda(32)$. In stem 62 the homology of $\Lambda/\Lambda(55)$ above the filtration of $h_5^2$ is one class, $c$ of length 3 with leading word $(56,3,3)$. Its boundary is not 0 in $\mathrm{Ext}$ of $\Lambda(55)$. But $d_2(h_5\circ h_5)=d_2h_5\circ h_5+h_5\circ d_2h_5$ with $d_2h_5=h_0h_4^2$ is a boundary in $\Lambda(n)$ for $n\ge48$, and no other class can hit the boundary of $c$. So $J(\theta_5)\ne c$, hence $J(\theta_5)=0$. This agrees with what Baer's page shows (table `metastable_groups_stems_61_67`).
- $h_2h_4h_6$, $n=69$. The composite $\lambda_{63}\lambda_{15}\lambda_3$ lies in $\Lambda(64)$. In stem 81 the homology of $\Lambda/\Lambda(69)$ above filtration 3 is one class $c$ of length 4, leading word $(72,3,3,3)$, with boundary not 0. The differential $d_2(h_2\circ h_4\circ h_6)$, from $d_2h_4=h_0h_3^2$ and $d_2h_6=h_0h_5^2$, is 0 in $\mathrm{Ext}$ of $\Lambda(69)$, and nothing else can hit the boundary of $c$. So $\{h_2h_4h_6\}$ lifts to $S^{69}$.
- The other classes of $\pi^s_{81}$ have filtration at least 7 and lie above everything in $\mathrm{Ext}(P_{69})$ in that stem. In $\pi^s_{82}$, $h_6c_1$ (filtration 4) is born on $S^{64}$, so its obstruction has filtration at least 5, where $\mathrm{Ext}(P_{69})$ is 0 in stem 82; the rest have filtration at least 6. So all of $\pi^s_{81}$ and $\pi^s_{82}$ lift to $S^{69}$.

**The groups.** $0\to K\to\pi_{n+81}(S^n)\to\pi^s_{81}\to0$ at 2 for $n\ge69$, with $K=\pi^s_{82}(P_n)$, which is $8$, $8$, $(8,2)$, $(8,2,2)$ for $n=69,\dots,72$ (also Table 4.1 of Mahowald's memoir). It splits on $S^{69}$: a lift of $\{h_2h_4h_6\}$, of order 8, can be chosen with $8x=0$, because $8x$ has filtration at least 6 and $K$ lies in lower filtration. So $\pi_{150}(S^{69})$ to $\pi_{153}(S^{72})$ are the four cells added to `metastable_groups_stems_69_87`, the odd primes as in §9. Mahowald's Table 4.3 states these up to an alternative that it leaves undecided (whether $\pi^s_{82}$ maps to 0 in $\pi^s_{82}(P_n)$); we count them as worked out from the literature.

A second reader (another instance of Claude), given the claims and not the route, found the same, with the obstruction argument above. Not compared: the stable stems 81 and 82 with the paper of Isaksen, Wang and Xu (taken from the atlas).

## 10. All spheres at once, stems 33 to 50 (2026-12-27)

439 more groups, table `unstable_groups_stems_33_50`. The argument is ours and unrefereed; everything rests on Baer's data (pages, products, maps $E$, $H$, $P$). Groups are 2-primary parts, cells are $(n,s)$, and $x_f$ has a class of filtration $f$.

**Carrying representatives.** For a cell and each $j$ two subspaces of the last page are kept in each filtration: classes that have a representative $x$ with $2^jx=0$ (or $2^jx\in F^{f+r}$), and classes that detect some $2^jx$; each with a lower and an upper bound.

1. $E$, $H$, $P$, $y\circ-$, and $-\circ z$ for a suspension $z$ are homomorphisms on homotopy groups, so they commute with doubling. For $H$ this is so because it is induced by a map of loop spaces. $-\circ z$ for other $z$ is not used.
2. They move filtration by $0$, $-1$, $+1$ and the filtration of the factor. A lower bound goes forward along the image on the last page. An upper bound goes back to the preimage. If the image on the page is $0$, the element may go to something of higher filtration, and nothing is concluded.
3. Representatives of order $2^j$ can be added, so the classes that have one form a subspace.
4. A factor of a product must be a class of an element: one that may support a differential of any length is not used. The first version overlooked a circle here ($4\_38\_6=\nu_4\circ7\_35\_5$ and $H(4\_38\_6)=7\_35\_5$); the cells that depended on it are left out.

In each cell all filtered groups within the bounds are listed; their common part gives new bounds; repeat until nothing changes. Then the exact sequences $\pi_{i+1}(S^{2n+1})\to\pi_{i-1}(S^n)\to\pi_i(S^{n+1})\to\pi_i(S^{2n+1})$ are used for the orders and the groups, and the splittings for $n=2,4,8$.

**Counting ranks.** Write $o$ for $\log_2$ of the order and $r$ for the number of cyclic summands. From $\Omega^2S^5\{2\}\simeq\Omega^2S^3\langle3\rangle\times W_2$ and the fibration $W_2\to S^3\to\Omega^2S^5$: with $t(i)=r(\pi_iS^5)+\log_2|E^2\pi_{i-2}(S^3)|$,
$$t(i)+t(i+1)=o(\pi_iS^3)+o(\pi_{i-2}S^3)+o(\pi_{i+1}S^5).$$
So $t$ is an alternating sum of orders. The rank of $E^2$ on the last page bounds its image from below, and with the exact sequences from above. Together with exponent 4 on $S^3$ this gives the groups of $S^3$ and $S^5$. In the same way for $S^9$. This is a second way to the groups, with other input than the first.

**Longer differentials.** Baer's §4.6 says that no $d_r$ with $r>8$ occurs up to the stem 50, and gives no proof. Each one that the degrees allow is excluded here by a map or a product, or the cell is left out. One by hand: $d_{12}$ from filtration 10 of $(5,47)$ to 22 of $(5,46)$. Let $y\in\pi_{51}(S^3)$ have the class of filtration 23, whose stable image is $\eta\rho_{47}$. If $H(y)=0$, then $y$ is a suspension and $y=\eta_3\circ Ez$ with $z\in\pi_{50}(S^3)$. The stable image of $z$ has order at most 4. But $\eta a=\eta\rho_{47}$ needs an $a$ of order 32. So $H(y)\ne0$, and the only class of $(5,46)$ from filtration 22 on is the one of filtration 22, which therefore survives. The suspension carries this to $(6,46)$, $(7,46)$ and $(8,46)$.

**Decided by the theorem of §13:** $d_{12}=0$ from filtration 5 of $(7,35)$ to 17 of $(7,34)$, on which $(6,34)$, $(7,34)$, $(8,34)$, $(4,37)$ and $(9,35)$ hang; the long differentials at $(10,40)$, $(9,47)$, $(21,47)$, $(3,50)$, $(27,50)$; $d_6=0$ on the class of filtration 3 in the stem 47 for $33\le n\le36$.

**Four kernels.** At $(18,32)$, $(26,40)$, $(34,48)$ (filtration 5) and $(20,49)$ (filtration 8) the proof data give the rank of a differential and leave its value on one of two classes $e_0,e_1$ open (a non-empty `linear_part`); the chart shows one choice. None of the groups except that of $(20,49)$ depends on them: with all four open at once the program finds the same groups. They can be decided. In the first three, $H(e_0)$ is the class of a generator $\rho$ of $\mathbb{Z}/32\subset\pi^s_{15}$, up to $\eta\kappa$, and $H(e_1)=0$. For $m=n-1\equiv1$ mod 4, $[\iota_m,\iota_m]=E(w)$ with $H(w)=\eta$, so $P(\rho+a\eta\kappa)=E(w\circ\beta)$ with $H(w\circ\beta)=\eta\rho+a\eta^2\kappa\ne0$; if $P$ were 0, this would lie in $HP(\pi_{16})=2\pi^s_{16}=0$. So $e_0+e_1$ does not survive, and $e_1$ does, as the chart shows. At $(20,49)$ the chart shows $e_0$, and $e_0+e_1$ survives: $E$ onto $(21,49)$ is surjective ($\pi^s_{29}=0$ at 2), $E(e_0)=0$, and $E(e_1)$ survives; a preimage of lower filtration differs from one of filtration 8 by $P(\theta_4)$. So the group is $\mathbb{Z}/2\oplus\pi_{70}(S^{21})=\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$.

**$(3,49)$.** The programs leave $(\mathbb{Z}/2)^6$ and $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$. The class of filtration 13 is $\alpha\circ\bar\kappa^2$, $\alpha\in\pi_{12}(S^3)$ of filtration 5. If it led some $2y$, then $2y\circ\eta=0$. But $\bar\kappa^2\eta$ is detected by $z$ in filtration 10 (Isaksen, Table 24), and the product with $\alpha$ is the class of filtration 15 of $(3,50)$, not 0. So the exponent is 2, and $(2,50)$ and $(4,49)=(3,49)\oplus(7,46)$ follow.

**Five by hand.** On $(15,38)$ the programs leave two groups: $4\nu\bar\kappa\ne0$ in $\pi^s_{23}$ and $P(4\nu\bar\kappa)\ne0$, so the class of filtration 8 that suspends to $P(2\nu\bar\kappa)$ has a double of filtration 10; with $h_0$ from 7 to 8 this is $\mathbb{Z}/8$ beside $\mathbb{Z}/16$. On $(17,38)$ $P$ takes the class of filtration 7 to one whose double is $P$ of the class of filtration 10: again $\mathbb{Z}/8$. $(8,45)$ is $(7,45)\oplus(15,38)$, and in the same way $(8,39)$ is $(7,39)\oplus(15,32)$. On $(3,50)$ a third double of filtration 12 would make the rank at least 5 and the number of doubles at most 2. On $(5,48)$ the open $d_4$ is zero by the orders of the neighbours, and the count gives one double.

**Checks.** With the stable stems as the only groups given, the reader's program finds 408 known groups in the stems 1 to 32 and 86 in the stems 33 to 50, none wrong. That a group agrees with several programs tests the arguments, not Baer's data, which all share. `scripts/stems/unstable_propagation.py` derives 398 of the 439 groups again and writes each chain of steps down; `tests/test_unstable_propagation.py` checks the chains from saved data, without the program. The test names the other 41 and what they rest on: §14, a product, a count of ranks, or a search over all cells with an argument by hand (§15).

## 11. A second way through all spheres, stems 33 to 50 (2026-12-27)

Two more programs, written without sight of each other's results or of §10. They confirm 172 of the 217 groups of §10, contradict none, and settle 20 cells that the atlas did not have then; these are listed below. All counts compare with the first version of the table of §10, with its 217 groups. The first is `scripts/stems/unstable_neighbours.py`, with `unstable_pages.py` and `unstable_structures.py`. The second is not kept in the repository.

**The method.** For a cell take all abelian 2-groups with a filtration whose quotients are the last page, with $2x=h_0x$ up to filtration $\ge f+2$, up to isomorphisms that are the identity on the page. A map between two cells is a homomorphism that shifts the filtration and has the published map as leading term. A group is struck out if a neighbour has no group left that admits such a homomorphism; repeat until nothing changes. No exact sequence is used. The maps, with their shift:

| Map | Shift | Condition |
|---|---|---|
| $E$ | 0 | |
| $H$, to $S^{2n-1}$ | $-1$ | |
| $P$, from $S^{2n+1}$ | $+2$ | |
| $\alpha\mapsto\alpha\circ\beta$ | filtration of $\beta$ | $\beta$ a suspension, $1\le t\le17$, $t\le n+s-2$; if $2^k\beta=0$, then $2^k$ kills the map |
| $\beta\mapsto\alpha\circ\beta$ | filtration of $\alpha$ | $\beta$ of any stem $t\le50-s$; that $2^k\alpha=0$ kills the map is used only for $t\le n+s-2$ |

Whether a homomorphism exists is a linear problem in a finite group; `tests/test_unstable_structures.py` compares the solver with brute force.

**What is left out.** Cells with an open differential; places where the rank of a differential is published but not its kernel (`linear_part` in the proof chains), and what later differentials make of them; cells that a $d_r$, $r\ge9$, could touch. Such a differential counts as excluded if the known order equals that of the page, if the target is detected in a place that is not hit, or if the source is spanned by images and products of permanent cycles. The first program leaves out 220 cells for this up to stem 51, the second only 26 up to stem 50.

**What came out.** Input: 608 known groups, those of the stems $\le32$ that could be used, the stable ones, and some metastable ones.

- The first program leaves one group in 224 unstable cells of the stems 33 to 50 that were not input, the second in 250. The 224 are among the 250, with the same groups. In 230 of the 250 the atlas has a group by now, always the same one.
- Blind, with only the stable groups put in: the first program strikes out no known group. Of the unstable cells it lists, the true group is the only one left in 372 of 436 in the stems $\le32$ and in 86 of 115 above. This run was made with a stricter rule for uncertain kernels, which left out a few more cells. The second also loses none. The *orders* of the known groups were used against late differentials even there.

**The 217 groups of §10.** Both programs: 155. Only the second: 17: $(4,42)$, $(4,47)$, $(9,39)$, $(10,39)$, $(11,39)$, $(12,39)$, $(29,39)$, $(30,39)$, $(31,39)$, $(32,39)$, $(35,48)$, $(36,48)$, $(37,48)$, $(38,48)$, $(39,48)$, $(40,48)$, $(45,50)$. Neither: 45: $(2,44)$, $(2,49)$, $(3,43)$, $(3,48)$, $(3,50)$, $(4,39)$, $(4,46)$, $(4,48)$, $(5,38)$, $(5,39)$, $(5,43)$, $(5,46)$, $(5,47)$, $(5,48)$, $(6,40)$, $(6,41)$, $(6,44)$, $(7,36)$, $(7,43)$, $(7,46)$, $(8,36)$, $(8,37)$, $(8,38)$, $(8,46)$, $(9,34)$, $(9,43)$, $(10,33)$, $(10,34)$, $(11,35)$, $(13,35)$, $(13,42)$, $(14,42)$, $(15,45)$, $(16,45)$, $(17,45)$, $(18,45)$, $(19,45)$, $(21,49)$, $(30,49)$, $(35,42)$, $(36,49)$, $(37,46)$, $(41,50)$, $(42,50)$, $(43,50)$. These rest on §10 alone as far as our two programs go. Where the first program has a list for such a cell, the group of §10 is on it.

**Not in that version of the atlas,** and in the table of §10 now. By both programs:

| $(n,s)$ | 2-primary group | $(n,s)$ | 2-primary group |
|---|---|---|---|
| $(14,35)$ | $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{3}$ | $(35,40)$ | $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{6}$ |
| $(18,42)$ | $(\mathbb{Z}/8)^{2}\oplus(\mathbb{Z}/2)^{2}$ | $(41,46)$ | $\mathbb{Z}/16\oplus(\mathbb{Z}/2)^{5}$ |
| $(19,34)$ | $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^{5}$ | $(41,47)$ | $\mathbb{Z}/32\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{6}$ |
| $(28,34)$ | $\mathbb{Z}/16\oplus(\mathbb{Z}/4)^{2}\oplus(\mathbb{Z}/2)^{3}$ | $(42,47)$ | $\mathbb{Z}/32\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{5}$ |
| $(28,45)$ | $(\mathbb{Z}/16)^{2}\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{5}$ | $(42,48)$ | $\mathbb{Z}/16\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{5}$ |
| $(32,41)$ | $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^{7}$ |  |  |

By the second program only:

| $(n,s)$ | 2-primary group | $(n,s)$ | 2-primary group |
|---|---|---|---|
| $(25,41)$ | $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{6}$ | $(31,40)$ | $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{9}$ |
| $(27,40)$ | $(\mathbb{Z}/4)^{2}\oplus(\mathbb{Z}/2)^{6}$ | $(32,40)$ | $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{12}$ |
| $(28,40)$ | $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{7}$ | $(33,40)$ | $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{9}$ |
| $(29,40)$ | $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{7}$ | $(34,40)$ | $\mathbb{Z}/16\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{6}$ |
| $(30,40)$ | $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{7}$ |  |  |

The orders are in Baer's ranges. Five of the first eleven are settled by a program behind §10 as well.

**What this does not test.** All programs, those of §10 included, rest on one data set, that of an unrefereed preprint: the last page, the maps and the compositions. Agreement tests the programs and the argument, not the data. The rules were read once by a further instance of Claude, on paper; it found none false and named conditions, which are kept.

**Baer's data, computed again.** One reader computed the Ext groups again in his whole range, the maps and products to $s+f\le58$, and replayed the 123,622 steps of the proofs of the differentials; none fails up to the stem 51. Two defects were found that touch no order: $(20,49)$ above, and `rank.csv` lacks a class of $\mathrm{Ext}(\mathbb{S}/2)$ in the stem 49. Of 26 differentials entered by hand all are proved, the last one, $d_3$ on $(10,46)$, filtration 14, as follows.

**$d_3$ in the 46-stem of $S^{10}$.** Write $x$ for the class of $(10,46)$ in filtration 14 and $y$ for that of $(10,45)$ in filtration 17. $d_3(x)$ is 0 or $y$. On $S^9$ a class $a'$ of the stem 46, filtration 13, has $d_4(a')$ with $E(d_4(a'))=y$. Its suspension $a=E(a')$ is a product of two classes on the last page, $\alpha\circ\beta$ with $\alpha$ in $(10,18)$, filtration 5, and $\beta$ in $(28,28)$, filtration 8 (also with $\kappa$ and with $\bar\kappa$ as the second factor); so $d_4(a)=0$ by the Leibniz rule. If $d_3(x)$ were 0, $y$ would live to $E_4$ and $d_4(a)=y\ne0$. So $d_3(x)=y$, and the class of $(10,47)$ in filtration 10 has $d_3=a$: both as in Baer's data. Even without this no group would depend on it: a comparison of all 864 maps and products at $S^{10}$ shows the same page from $E_5$ on in both cases.

## 12. An obstruction that vanishes after K(1)-localization (2026-12-27)

56 more integral groups in the stems 69 to 87 (and four in the stem 81 added later, §9), table `metastable_groups_stems_69_87`. Ours and unrefereed. Notation of §9: $s=n+k$, $K$ is the part that dies stably, and everything is at 2.

**Theorem.** Let $s\ge1$, let $x\in\pi^s_s$ go to $0$ in $\pi_sL_{K(1)}\mathbb{S}$, and let $\varphi\colon\pi^s_s\to\pi^s_s(P_n)$ be the obstruction to a lift to $S^n$. Then $\varphi(x)$ goes to $0$ in $\pi_sL_{K(1)}P_n$.

*Proof.* $\varphi$ is induced by a map of spaces $QS^0\to QP_n$: the second stage of the Goodwillie tower of the identity at $S^n$ is a principal fibration over $QS^n$, and one takes $n$ loops of its classifying map. Let $C$ be the fibre of the unit map $QS^0\to\mathrm{Im}J\times\mathbb{Z}$. As $\pi_*\mathrm{Im}J\to\pi_*L_{K(1)}\mathbb{S}$ is injective in positive degrees, $x$ comes from $\pi_s(C)$. Miller and Priddy ("On $G$ and the stable Adams conjecture", §4, p. 342) state $KO^*(C)=0$, with reference to Snaith. So $\Sigma^\infty C$ is $K(1)$-acyclic, and $C\to QP_n\to\Omega^\infty L_{K(1)}P_n$ is null. ∎

**Use.** Let $x$ lift to $S^{n+1}$ and not to $S^n$. Then $\varphi(x)=i_*\beta\neq0$, $i$ the bottom cell of $P_n$ and $\beta\in\pi^s_k$. In $\pi_*L_{K(1)}P_n$, computed from $KO_*P_n$ and $\psi^3$:

- $n\equiv0$ mod 4: $i_*$ is injective on the image of $J$ and the classes $\mu$, $\eta\mu$.
- $n\equiv1$ mod 4: not 0 on $\rho$, $\eta\rho$, $\mu$, $\eta\mu$ ($\rho$ in degrees 7 mod 8); 0 in degrees 3 mod 8 and on $\eta^2\rho$.
- $n\equiv2$ mod 4: injective in degrees 7 mod 8; in degrees 3 mod 8 the kernel has order 2; $\mu$ goes to a class $\ne0$, and $\eta\rho$, $\eta^2\rho$, $\eta\mu$ go to 0.

Where $\pi^s_k$ has nothing else, such an $x$ lifts. For $k\le12$ the rest is $\nu^2$, $\epsilon$ and $\eta\epsilon$, and with the other arguments of §9 only $p_1$ (stem 70; on $S^{57}$, $S^{59}$ to $S^{61}$) and $h_2h_4h_6$ (stem 81; on $S^{73}$, $S^{74}$) need a computed algebraic Hopf invariant.

**Larger spheres.** A section of $\pi_{n+s}(S^n)\to\pi^s_s$ suspends to one on every larger sphere. So one split group settles all larger spheres in the stem where the classes of the next stem lift. Of the groups known before, 272 are of this kind and all agree; $\pi_{144}(S^{67})$, $\pi_{145}(S^{68})$, $\pi_{161}(S^{76})$ and $\pi_{162}(S^{76})$ are new by this alone.

**Two readings.** The first version used Baer's preprint and a periodicity in $n$ that is not proved. The second reader proved the theorem, did without both for $k\le12$, and looked for a counterexample among the known groups. There is none, but few classes are born in the places that the theorem excludes. 49 groups with $13\le k\le16$ still rest on Baer's data, 26 of them also on the periodicity; they are not in the atlas.

**Not read:** Snaith's proof of $KO^*(C)=0$ (LNM 496); that the second stage is principal is from memory (Goodwillie, Calculus III).

## 13. Images of J under P (2026-12-27)

Ours and unrefereed; at 2. $P^m$ is the real projective space, $P\colon\pi^s_s\to\pi_{2n+s-1}(S^n)$ in the stable range is $b\mapsto[\iota_n,\iota_n]\circ b$, and $v$ is the 2-adic valuation.

**Theorem.** Let $n$ be even, $s=4m-1$, and $z$ the element of order 2 in the image of $J$ in $\pi^s_s$. Then $P(z)\ne0$

- for $n\equiv2$ mod 4, $n\ge6$, $s\equiv7$ mod 8;
- for $n\equiv0$ mod 4, if $q\ge3+v(j)$, where $j=(n+s+1)/4$ and $2^{q+1}$ is the order of $KO_{n+s}(P^n)$.

*Proof.* Mahowald (Ann. of Math. 116 (1982), pp. 65–66) has maps $\Omega^nS^n\to QP^{n-1}$, compatible with the filtrations, that are the stabilization on the quotients. If $P(z)=0$, then $z=H(y)$, and $z$ on the top cell of $P^n$ is the image of an element of $\pi^s_{n+s}(P^n)$. In the $K(1)$-local homotopy of $P^n$ that element gives $c\in C=KO_{n+s}(P^n)$ with $(\psi^3-1)c=0$. $C$ is cyclic and $\psi^3=9^j$ on it. The value on the top cell is an odd multiple of $z$ only if $c$ generates $C$; so $2^{q+1}$ divides $9^j-1$, that is, $q+1\le3+v(j)$. In the first case take $KU$: $C$ is $\mathbb{Z}/2^{n/2}$, and $\psi^3-1=3^i-1\equiv2$ mod 4, $i=(n+s+1)/2$ odd. ∎

**Use.** $P(z)$ has filtration at least 2 more than $z$, and $E(P(z))=0$. If every class of higher filtration in its cell is stably not 0, the class $P(z)$ on the page survives, so no differential hits it. This makes 51 differentials zero that Baer's data leave open, and fixes 19 orders that he gives as ranges; with the steps of §10 it leaves one group at 30 more places. An example: $x=\sigma'\circ\zeta'$ in the stem 34 of $S^7$ has order 8, as in the stems 10, 18 and 26, since $P(4\zeta')=\pm E(4x)$ on $S^8$.

**Two readings.** The first version had $q>3+v(j)$ and a longer proof; the one here is the second reader's, who also reproduced the 51 zeros and the orders with programs of its own. 56 known groups and 124 classes on the last pages could contradict the theorem, and none does. The groups come from the programs of §10; the second reader checked the orders and only a part of the groups.

**Not read:** Snaith and Kuhn, whom Mahowald cites for the maps. $KO_*(P^n)$ was computed again; $\psi^3$ on it is from memory (Adams, Vector fields on spheres).

**Left over** with two groups: $(18,40)$. The others that were open here follow in §14 and §15.

## 14. Elements of order 8 and 16 from J (2026-12-27)

Ours and unrefereed; at 2. $J$ is the fibre of $\psi^3-1$ on $KO$, and $v\colon\pi_{n+s}(S^n)\to J_s(P^{n-1})$ comes from Mahowald's map $\Omega^nS^n\to QP^{n-1}$ (§13); it is compatible with $E$ and with $H$. Here $s>n$.

**Rule.** Let $2^e$ kill $J_s(P^{n-1})$, and let $D\in\pi_{n+s}(S^n)$ have order exactly $2^e$ with $v(D)$ of order $2^e$. If the group has an element $y$ of order at least $2^{e+1}$, then it contains $\mathbb{Z}/2^{e+1}\oplus\mathbb{Z}/2^e$.

*Proof.* $v$ is 0 on the element of order 2 in $\langle y\rangle$, since that is a multiple of $2^ey$, and not on the one in $\langle D\rangle$. So the two cyclic groups meet in 0. ∎

**The exponent.** For $s\equiv6$ mod 8, $KO_s(P^m)=0$ and $J_s$ is a quotient of $KO_{s+1}$: exponent 16 in the stem 38 and, for $m\le10$, in the stem 46. For $s\equiv2$ mod 8, $J_s$ is an extension of $KO_s(P^m)=\mathbb{Z}/2$ by $\mathbb{Z}/8$, which splits: the generator comes from the bottom cell, where it lifts to an element of order 2. So the exponent is 8. For $m=15$ the top cell splits off and adds $J_{s-15}(S^0)$. The table on p. 98 of Mahowald's paper is not used.

**The element $D$.** It lies at the foot of the tower of $h_0$ in high filtration.

- *Value.* On $S^5$ to $S^7$ take $\nu_n\circ\rho_{39}$, on $S^9$ to $S^{12}$ $\sigma_n\circ\rho_{31}$ and $\sigma_n\circ\rho_{39}$, on $S^{8k+1}$ in the stems 34, 42, 50 the suspension of an element whose $H$ generates the image of $J$. From sphere to sphere the tower continues by $E$ and $h_0$, and $KO_{s+1}(P^{p-1})\to KO_{s+1}(P^p)$ is an isomorphism or has index 2 in the same places. So $v(D)$ generates the cyclic summand of order $2^e$.
- *Order.* $8\nu_n=0$ for $n\ge5$ and $16\sigma_n=0$ for $n\ge9$. In the other cases with $s\equiv2$ mod 8, $8D$ could only be the stable class $\eta\circ\mu$, whose value in $KO_s$ is not 0, while $v(8D)=0$.
- *Survival.* If a later differential hit the tower, $2^{e-1}D$ would lie in the filtration of $\eta\circ\mu$ or be 0, against its value.

**Some groups need more.**

- *$(16,34)$, $(16,42)$.* Let $y$ have order 16. $S^{17}$ has exponent 8 there, so $8y=P(w)$, and $H(8y)=0$ gives $2w=0$. $v(8y)=0$. If the $e$-invariant of $w$ is not 0, compare with $D'=E(4D)$, $D$ on $S^{15}$: it dies on $S^{17}$, so $D'=P(w')$ with $w'$ of the same $e$-invariant, and $v(P(w))=v(D')\ne0$, a contradiction. If it is 0 and $w\ne0$, the filtrations of $8y$ and $P(w)$ differ.
- *$(22,38)$.* If $y$ had order 32, $16y$ would lie in filtration 8 or more, where $v$ is injective; but $v(16y)=0$.
- *$(14,38)$.* The programs leave a second group, $\mathbb{Z}/16\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$. On $S^{15}$ a multiple of 4 is detected in filtration 11, and it is $4E^2(z)$ with $z$ on $S^{13}$; so $4E(z)$ on $S^{14}$ is not in the tower, and the multiples of 4 are not cyclic.
- *$(11,47)$.* $J_{47}(P^{10})=\mathbb{Z}/16$, so stably $16y$ is not the element of order 2 in the image of $J$, because $Q S^0\to QP^\infty\to QS^0$ is an equivalence (Kahn–Priddy; from memory, not read). An element $t$ of order 16 with $8t$ stably that element would be $16y=8t$ if $y$ had order 32.

- *$(10,47)$.* If $y$ had order 32, $16y$ would lie in filtration 9 or more with $E(16y)=0$ and $H(16y)=0$, by $(11,47)$ and since $16$ kills $(19,38)$; there $H$ is injective on the kernel of $E$.

**Where it is used.** $(16,34)$, $(18,34)$, $(9,38)$, $(10,38)$, $(11,38)$, $(13,38)$, $(14,38)$, $(22,38)$, $(7,42)$, $(15,42)$, $(16,42)$, $(17,42)$, $(9,46)$, $(11,47)$, $(29,50)$, $(30,50)$, $(31,50)$, $(34,50)$; $(10,47)$ and $(6,43)$ follow by exact sequences. The table `unstable_groups_stems_33_50` has all of them, and 23 more groups that the programs of §10 leave alone once the differentials of §13 are known.

**Two readings.** Two further instances of Claude read the rule without sight of each other. Both found it right; one supplied the order and the value of $D$, which the first version stated without proof, and replaced the element $D$ on $S^7$.

## 15. The tower at the top splits off, and more groups by hand (2026-12-27)

Ours and unrefereed; at 2, on Baer's data; notation of §10 and §14, $x_f$ has a class of filtration $f$. $k\,l\dots$ in a table stands for $\mathbb{Z}/2^k\oplus\mathbb{Z}/2^l\oplus\cdots$.

**Theorem.** Let $n$ be odd, $s\in\{34,38,42,46,50\}$, $2^e$ the order of the part of $J_s(P^{n-1})$ that comes from $KO_{s+1}$. In the cells below the tower of $h_0$ at the top of the page is a direct summand $\mathbb{Z}/2^e$, and $v$ sends it isomorphically onto that part: $s=34$, $n=3,\dots,13$; $s=38$, $n=7,\dots,29$; $s=42$, $n=3,\dots,17$; $s=46$, $n=7,9,11$; $s=50$, $n=3$ and $7,\dots,23$.

*Proof.* If $T=\mathbb{Z}/2^e$ has a generator whose value generates a quotient of order $2^e$, then $T$ maps isomorphically and splits off. $KO_{s+1}(P^m)$ is cyclic for $m$ even, and $P^m\to P^{m+2}$ multiplies a generator by $2^d$, where $2^d$ is the quotient of the orders. *Start:* an element of $\pi_{n+s}(S^n)$ whose $H$ generates the image of $J$ (on $S^8$, $S^{16}$) or is $\eta\rho$ (on $S^{11}$, $S^{19}$) has a generating value after one suspension, respectively at once. *Step:* if $t$ on $S^n$ has a generating value, then $E^2(2^it)$ has $2^{i+d}$ times a generator, and the page names the class that detects it; so the value at the foot of the next tower is fixed up to a unit. The same goes backwards. Above the tower only the stable class $\eta\mu$ is left, of order 2 and with a value in $KO_s$; it changes nothing. ∎ Where the string of $h_0$ is broken, as in the stem 38 of $S^9$ to $S^{13}$, this proves the hidden extension.

**Arguments cell by cell.** 38 groups that one program alone had settled were gone through again by a second reader, by hand from the page. 33 hold; for $(5,49)$ there was a gap, closed in §17. The ideas:

- *A kernel that splits off.* If the kernel $K$ of a power of $E$ is elementary and no element of it but 0 is a double, then $K$ is a summand. That a class is no double follows from $2x\circ\eta=0$, from $h_0$, or from its value under $v$.
- *Stem 45, $n=23$ to 26.* The image $C$ of $(25,45)$ in $(27,45)$ is $4\,4\,1^4$; the two classes that $E^2$ kills split off, and on $S^{26}$ $P(\pi^s_{20})=\mathbb{Z}/8$ does.
- *Stem 46.* $(25,46)$ has an element of order 8 outside the summand $\mathbb{Z}/32$, because $4\nu\bar\kappa=\eta^3\bar\kappa\neq0$. $(40,46)$, $(39,46)$, $(38,46)$ follow one from the other from $(41,46)$: in $(40,46)$ $16x_2=8P(\sigma)$, and $P(\sigma)-2x_2$ has order 8.
- *Stem 47.* In $(31,47)$ the summand $\mathbb{Z}/4$ of $(35,47)$ stays, and three classes of $\ker E^4$ split off, one of them by its value in $J_{47}(P^{30})=\mathbb{Z}/32\oplus\mathbb{Z}/2$. $(33,47)$ and $(34,47)$ follow. In $(21,47)$ the class of filtration 8 is no double, since $H$ on $(20,47)$ would not be 0 on the half.
- *Stems 43, 44, 48 to 50.* Three differentials are 0: from $(26,49)$, filtration 6, since $HP=2$ and $4\nu\bar\kappa\neq0$; from $(28,43)$, filtration 3, since the top cells of $P^{30}/P^{27}$ are not attached to the bottom one; from $(20,45)$, filtration 7, by the value of its target under $v$.
- *Products.* $\pi_i(S^4)$ and $\pi_i(S^8)$ from their two factors: $(4,38)$, $(4,45)$, $(4,50)$, $(8,35)$, $(8,42)$, $(8,43)$, $(8,47)$.

**How many readers.** Each group of the table was found by two programs that do not use each other's lists, or by one program and a second reader's argument. A search over all cells at once, without the lists of the program that found most of them, gives 346 of 381 groups again and contradicts none; the 36 added last each have two sources.

**Three more classes that are not hit.** $(22,38)$, filtration 11, and $(26,50)$, filtration 15. The classes just below them in filtration, 10 and 13, are permanent and come from $S^{16}$ and $S^{26}$ with the Hopf invariants $\rho_{23}$ and $\eta^2\rho_{23}$, a generator of the image of $J$ and $\eta^2$ times one. As in §14, their values in the $K(1)$-local group of $P^{n-1}$ are four times a generator of $\mathbb{Z}/16$ and of $\mathbb{Z}/8$, and what the class in question detects has a value that is not 0 either. $(6,35)$, filtration 16. If it were hit, there would be $z\in\pi_{42}(S^{11})$ with $P(z)$ detected by the class of $(5,35)$ in filtration 16, as those in higher filtration are suspensions. $\pi_{42}(S^{11})$ is $\mathbb{Z}/16\oplus\mathbb{Z}/2$ and $\pi^s_{31}(J)$ is $\mathbb{Z}/64$, so the value of $z$ there is divisible by 4. The attaching map of the 5-cell to $P^3$ is killed by 4, so $P(z)$ has the value 0 in the $J$-homology of $P^4$. But the class in question has a value that is not 0.

**A differential that was only computed.** $(6,47)$, $(7,47)$, $(6,48)$ and with them $(8,47)$, $(4,50)$ need that nothing goes from $(6,48)$, filtration 7, to $(6,47)$, filtration 11. An integer program over all exact sequences says so; here is a proof, by another reader. $\eta^2\bar\kappa^2$ is stably not 0 and is detected in filtration 12 (two hidden extensions, Isaksen, *Stable stems*, Table 24), so on $S^{11}$ in filtration at most 12. As $[\iota_5,\eta^2]=0$, there is $w\in\pi_{53}(S^6)$ with $H(w)=\eta^2\bar\kappa^2$, for example $\sigma''\circ\bar\kappa^2$, as $H(\sigma'')=\eta^2$; $w$ has filtration at most 13. The classes of $(6,47)$ in filtration 8, 10 and 13 are suspensions and can be subtracted, the one in filtration 6 has another Hopf invariant. So the class in filtration 11 detects an element. The other targets are stable, or their Hopf invariants are not hit (§13). For $S^7$, $S^8$ suspend, for $S^4$ split.

The filtration of $w$ is at least 11 by a product in Baer's data, so $H(w)$ has filtration at least 10, and up to 12 there is only the class in 12.

**$(7,48)$, $(8,48)$, $(26,50)$.** $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^8$, by the program and by hand: the cokernel of $E$ from $S^6$ has representatives of order 2, so the image splits off. $S^8$ splits. $(26,50)$ comes from two programs without common lists.

**A third reading** went through the arguments of this section and found no wrong group. In $(5,49)$ it left one differential open, from filtration 9 to 14; see §17.

## 16. Beyond stem 50, further from the stable range (2026-12-27)

**What is new.** 99 integral groups with $51\le s\le89$ and $13\le s-n\le18$: `metastable_groups_stems_51_89_wider`. The proof is in the entry; it uses neither Baer's data nor a periodicity.

**What each group rests on.** The step of §12, which is ours and rests on $KO^*(C)=0$ (Miller and Priddy, who cite Snaith) and on the second stage of the Goodwillie tower; the machine-computed stable groups of Lin, Wang and Xu; our own computation of $\pi_*^s(P_n)$ for all $n$ mod 32. The step for $i_*\eta\kappa$ decides five groups: $(60,75)$, $(67,82)$, $(68,83)$, $(71,87)$, $(72,87)$.

**Where $K$ is not what Mahowald's Table 4.1 prints.** In four classes the order is the same and the type is not (the fourth, $k=18$, $n\equiv30$ mod 32, is proved below). $\pi^s_{n+14}(P_n)$, $n\equiv10$ mod 16, is $\mathbb{Z}/4\oplus\mathbb{Z}/2$, as $h_0[11]h_2=[0]h_3^2$ in $\mathrm{Ext}$. $\pi^s_{n+15}(P_n)$, $n\equiv5$ mod 8, contains $\mathbb{Z}/4$, as the bottom of $P_n$ is a Moore spectrum and twice the coextension of $\kappa$ is $i\eta\kappa$; the known $\pi_{40}(S^{13})$ needs it. And $\pi^s_{n+15}(P_n)$, $n\equiv8$ mod 16, has cyclic summands of orders 64 and 8, the lengths of its $h_0$-towers, where the table has 32 and 16.

**The test on known groups.** 17 right, none wrong, no answer in 75 places. Two rules were repaired after a known group contradicted them, so $(55,69)$ and $(54,69)$ are no blind successes. No answer has $s-n\ge17$.

**Fifteen of them came later,** with their own second reading. Five classes that the dataset of Lin, Wang and Xu leaves undecided had been counted as stable: $h_0e_2$ (stem 80), $x_1$ (79), $p_1+h_0^2h_3h_6$ (70), $h_4D_2$ (73), $\Delta h_1H_1$ (87). Isaksen, Wang and Xu give a differential on each. Without them no group changes, here or in §12; the 68 groups in the stems concerned were gone through again. $(57,70)$ and $(62,79)$ become settled. $(58,71)$, $(74,87)$, $(58,72)$, $(68,82)$, $(72,86)$ split because a smaller sphere does. For $(57,71)$, $(56,71)$, $(55,71)$, $(71,86)$ and $(57,72)$ the filtration of $\alpha\eta\theta_5$ is higher than that of the one candidate in $K$. In $(64,78)$ an extension in $K$ is excluded, as $P_n^{n+1}$ is a wedge for even $n$. $(41,56)$, $(57,72)$ and $(73,88)$ have $n\equiv9$ mod 16, where $K=(\mathbb{Z}/2)^5$ by the known $\pi_{33}(S^9)$. Less sure than the others: $(62,79)$; $(71,86)$, which needs that no class of filtration 7 in the stem 86 is born late; and $(72,86)$, which follows from it.

**The summand $\mathbb{Z}/8$ at $(62,79)$: a differential that vanishes** (ours). It is a summand of $\pi^s_{80}(P_{62})$, with the classes $a$, $h_0a$, $h_0^2a$ of $\mathrm{Ext}^{f,f+80}(P_{62})$, $f=1,2,3$, and it needs that $a$ is a permanent cycle; the step that was not obvious is $d_3(a)=0$. Here $\mathrm{Ext}^{1,81}$ is spanned by $a$; let $\iota$ be the bottom cell $S^{62}\to P_{62}$ and $p\colon P_{62}\to S^{62}$ the boundary map of $S^{61}\to P_{61}\to P_{62}$, which raises the filtration by 1 and has $p\iota=2$. Four facts of Ext, computed by our program (`test_the_d3_at_62_79` in `tests/test_stunted_projective.py`):

1. $h_0a=\iota_*(h_2h_4)\neq0$.
2. $p_*a=h_2h_4$, the class of $\nu^*$ in the stem 18.
3. In $\mathrm{Ext}^{4,83}(P_{62})=(\mathbb{F}_2)^2$, which is where $d_3(a)$ lies, $h_0$ is injective and the kernel of $p_*$ is spanned by one class $b$.
4. $d_2$ from $\mathrm{Ext}^{3,83}(P_{62})=\langle y,h_0^2a\rangle$ to $\mathrm{Ext}^{5,84}$ takes $h_0^2a=h_0\iota_*(h_2h_4)$ to 0 and $y$ to an element $w$ with $p_*w=d_2(f_0)=h_0^2e_0\neq0$; and $p_*(h_0b)=0$.

*$d_2(a)=0$:* $\mathrm{Ext}^{3,82}(P_{62})$ is spanned by one class $z$ with $h_0z=b\neq0$, and $h_0d_2(a)=d_2(h_0a)=0$. *$d_3(a)=0$:* $h_2h_4$ is a permanent cycle of the sphere, so $p_*d_3(a)=d_3(h_2h_4)=0$: hence $d_3(a)$ is $0$ or $b$. And $\iota_*(h_2h_4)$ is a permanent cycle, so $h_0d_3(a)=d_3(h_0a)=0$ in $E_3$. But $h_0b$ is not a boundary: the only boundaries of $d_2$ there are $0$ and $w$, and $p_*w\neq0=p_*(h_0b)$. Hence $d_3(a)=0$.

*The later differentials* (with the program's pages): on $E_r$, $4\le r\le7$, the only value left for $d_r(a)$ besides 0 is $h_0^{r-3}b$, and $h_0$ takes it to $h_0^{r-2}b$, which is not 0 and not a boundary, while $h_0d_r(a)=d_r(h_0a)=0$. $d_8(a)$ could only be $h_0^5b$, where $h_0$ and $p$ decide nothing; the restriction to $A(2)$ does: the program finds $a$ permanent there and $h_0^5b$, which is not 0 there, not hit. This last step rests on the program's computation over $A(2)$, which nobody has checked by hand. *Not boundaries:* there is nothing in stem 81 in the filtrations 0 and 1, so $a$, $h_0a$ and $h_0^2a$ are not hit; and nothing else survives, so $\pi^s_{80}(P_{62})=\mathbb{Z}/8$.

The same holds for $P_{30}$. So $\pi_{141}(S^{62})$ has $\mathbb{Z}/8$ where Table 4.1 of Mahowald's memoir ($k=18$, $n\equiv14$ mod 16) prints $\mathbb{Z}/2\oplus\mathbb{Z}/4$.

**Open next to this.** 22 groups with a list of two to five candidates, and 75 without. $\mathbb{Z}/8$ or $\mathbb{Z}/4\oplus\mathbb{Z}/2$ in $\pi^s_{n+17}(P_n)$, $n\equiv3$ mod 8, helps with five more.

## 17. Exact orders where the preprint has ranges (2026-12-27)

Table `exact_orders_stems_34_50`: 44 orders in the stems 34 to 50, ours and unrefereed, on Baer's last page. Besides the counting of §10 there are these inputs.

- **Mukai's orders of $[\iota_n,\alpha]$** (GTM 13, Tables 1 and 2 and the relations after Lemma 3.6), $\alpha$ in the stems up to 24. If $[\iota_n,\alpha]=0$, an element of $\pi_*(S^{n+1})$ has the Hopf invariant $\alpha$; if only one class can carry it, that class is permanent. The table serves only for upper bounds on the image of $P$. Its order 2 for $[\iota_{10},\eta\sigma]$ and $[\iota_{10},\bar\nu]$ is a mistake, as Toda's groups give 0; at $n=26$ Baer's orders speak for the same. An entry that is too large does no harm here.
- **Products that are 0 by our own argument:** $[\iota_{21},\nu^*]$, $[\iota_{29},\nu^*]$, $[\iota_{13},\eta\eta^*\sigma]$, $[\iota_{13},\eta^2\bar\rho]$, $[\iota_{27},\nu\bar\sigma]$, $[\iota_{30},\bar\sigma]$, $[\iota_{11},\zeta_{27}]$, where $\zeta_{27}$ generates the image of $J$ in the stem 27. (For the last one the pattern does not apply; the order that used it is argued in §30.) The pattern: if $v=[\iota_n,\alpha]$ is detected by a class that is hit after one suspension, then $v\circ\theta=[\iota_n,\alpha\circ\theta]$ for $\theta=2,\eta,\nu$; the right side is 0, and the product on the page is not.
- **Differentials longer than $d_8$.** For 34 to 50 Baer's program finds none; where an order needs this, its note says so.

**An error on the way.** The first version had $2^7$ and $2^{11}$ for $\pi_{65}(S^{22})$ and $\pi_{66}(S^{22})$. Two readers refuted it: the kernel of $E$ on $\pi_{64}(S^{21})$, a group of order $2^6$, has order at least 4, and $H$ goes to a group of order 4, so the order is at most $2^6$. A leading class had been taken that is already a boundary. The other arguments were searched for the same mistake; there is none.

**Two readings.** The second reader's program uses neither the ranges nor the orders claimed. Left out are $(12,33)$, $(12,34)$ and $(20,50)$, where a step has one source only.

**Nineteen more groups.** Eight from two programs: $(6,45)$ is $(\mathbb{Z}/2)^3$, $(30,46)$ is $\mathbb{Z}/32\oplus(\mathbb{Z}/2)^6$, $(31,49)$ is $(\mathbb{Z}/8)^2\oplus(\mathbb{Z}/2)^3$, $(9,41)$ is $(\mathbb{Z}/2)^9$, $(22,43)$ is $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus\mathbb{Z}/2$, $(23,41)$ is $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^6$, $(23,43)$ is $(\mathbb{Z}/8)^2\oplus\mathbb{Z}/2$, $(24,43)$ is $(\mathbb{Z}/8)^3\oplus\mathbb{Z}/2$. Each comes from two programs that do not know each other's lists; both take the orders and the zeros above as given. Three from one program and a second reader's proof by hand. $(11,46)$ is $E^2$ of $(9,46)$, that is, $\mathbb{Z}/16\oplus(\mathbb{Z}/2)^5$ modulo an element of order 2 that is not divisible by 8: $\mathbb{Z}/16\oplus(\mathbb{Z}/2)^4$. $(21,35)$: the kernel of $E$ to $S^{22}$ is $(\mathbb{Z}/2)^2$, one of its elements is a double and the other is not, and the quotient is $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^4$; so the group is $\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$. $(5,49)$ is $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$: if the differential left open in §15 were not 0, the order would be $2^6$, and Cohen's splitting would give six cyclic summands; but one element of order 4 is seen on the page.

Eight come from the orders of this section. Given the order, the program of the comparison below leaves one group, and the program of §14 finds the same one, without the lists of the first: $(20,34)$ and $(36,50)$ are $\mathbb{Z}/64\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^6$, $(12,37)$ is $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^6$, $(24,41)$ is $(\mathbb{Z}/8)^2\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^7$, $(28,42)$ is $\mathbb{Z}/64\oplus\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^5$, $(31,48)$ is $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{10}$, $(32,48)$ is $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{14}$, $(32,49)$ is $(\mathbb{Z}/8)^3\oplus(\mathbb{Z}/2)^4$. Both use the same orders, so an error there would not show.

**A comparison of the whole table.** Another program, written without sight of ours, starts from the known groups, Baer's data and 104 zeros of ours, and gives for each place a list of the groups that are possible. In 323 of 420 places the list has one group, the one of our table; in 96 it has several, ours among them; in one it has no list. It contradicts none. This tests the steps from the zeros to the groups, not the zeros.

## 18. Mahowald's Theorem 1.5 as a sieve (2026-12-27)

For odd $n$ the theorem gives a surjection of $\pi_{n+s}(S^n)$ onto $J_s(P^{n-1})$. The end of its proof reaches the $s$ with $8k+n+7\le s\le16k$ for some $k$ (erratum `mahowald_1982_theorem_1_5_range`): $s\ge38$ on $S^7$, $s\ge40$ on $S^9$. We put it on the lists of possible groups that the program of §15 had left in 114 open cells, 44 of them on odd spheres. It decides none. It shortens lists only in the stem 46, to groups with an element of order 32: on $S^{13}$ from 69 to 32, on $S^{15}$ from 89 to 51. On $S^{17}$ to $S^{23}$ it would do the same, but there the stem is below the range of the proof. So a further group needs another input.

## 19. Splitting on a smaller sphere (2026-12-27)

**The rule.** Let $s\le3m-4$ and let the 2-primary part of $\pi_{m+s}(S^m)$ be isomorphic to $\pi^s_s\oplus\pi^s_{s+1}(P_m)$. Then for every $n>m$ it is $\pi^s_s\oplus\pi^s_{s+1}(P_n)$. *Proof.* In $\pi^s_{s+1}\to\pi^s_{s+1}(P_m)\to\pi_{m+s}(S^m)\to\pi^s_s$ the order forces the first map to be 0 and the last to be onto. A short exact sequence of finite abelian groups whose middle is isomorphic to the sum of the ends splits (Miyata). The section suspends to $S^n$. The stem $s+1$ lifts to $S^m$, so to $S^n$, and the first map is 0 there. ∎

If the program leaves more than one group for $\pi^s_{s+1}(P_m)$, all must have the same order, and only the one in the sum may be isomorphic to a subgroup of $\pi_{m+s}(S^m)$; so it is on $S^{34}$ for $s=51$ and on $S^{42}$ for $s=59$.

The rule needs $\pi^s_{n+k}(P_n)$, not only its order. The program of `stunted-projective-groups.md` was run for $15\le n\le85$, $k\le19$. With $k=s+1-n$ the rule applies to 770 places where the atlas has the group, and gives it each time. It gives 17 new groups, and §20 one more: `metastable_groups_by_splitting`. In particular $\pi^s_{n+17}(P_n)=\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$ for $n=19,27,35,43,51,59,67$, the question that §16 left open; the known $\pi_{70}(S^{27})$ needs the same.

**Not decided:** $\pi_{138}(S^{64})$, where $\pi^s_{75}(P_{64})$ is $(\mathbb{Z}/8)^2$ or $\mathbb{Z}/16\oplus\mathbb{Z}/4$, and $\pi_{143}(S^{64})$. Everywhere else the smaller spheres have no group of this form yet. In $\pi_{118}(S^{51})$, $\pi_{134}(S^{59})$ and $\pi_{150}(S^{67})$ the lifts are open.

## 20. The splitting on the open places (2026-12-28)

$(25,40)$ is $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^{10}$, so $\pi_{65}(S^{25})=\mathbb{Z}/12\oplus(\mathbb{Z}/2)^{10}$. The rule of §19 starts at $S^{21}$ for $s=40$, and $\pi^s_{41}(P_{25})=(\mathbb{Z}/2)^5$ by step 27 of `stunted-projective-groups.md`. The group is one of the two that §17's programs had left.

**A wider form of the rule.** The section on $S^m$ needs only that $\pi_{m+s}(S^m)\to\pi^s_s$ is onto and that every extension with this middle group is split; $m$ need not be in the metastable range. That the map is onto can be read off where every stable class of Baer's last page is the image of one on $S^m$. The section then starts at $S^9$ for $s=35$, 36, 43, at $S^{15}$ for $s=41$, 44, at $S^{16}$ for 45, $S^{21}$ for 40, 47 and $S^{23}$ for 48, 49. No known group contradicts it. For $s=34$, 38, 42, 46 and 50 it starts nowhere below the stable range.

**What is left there** is a question about $P_n$ alone: $\pi_{n+s}(S^n)=\pi^s_s\oplus\pi^s_{s+1}(P_n)$ for

| $(n,s)$ | order of $\pi^s_{s+1}(P_n)$ | left |
|---|---|---|
| $(22,40)$ | $2^5$ | $\mathbb{Z}/8\oplus\mathbb{Z}/4$, $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$ |
| $(23,40)$ | $2^5$ | $(\mathbb{Z}/2)^5$, $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$ |
| $(24,40)$ | $2^9$ | $(\mathbb{Z}/2)^9$, $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^7$ |
| $(23,44)$ | $2^3$ | $(\mathbb{Z}/2)^3$, $\mathbb{Z}/4\oplus\mathbb{Z}/2$ |
| $(24,44)$ | $2^5$ | $(\mathbb{Z}/2)^5$, $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$ |

For $(24,40)$ the orders make $0\to\pi^s_{17}\to\pi^s_{41}(P_{24})\to\pi^s_{41}(P_{25})\to0$ exact, with elementary groups at both ends; only its extension is open. A map $P_n\to L_{K(1)}S^0$ as in step 27 exists for other $n$ too and may exclude more.

**Not from this rule:** $(20,40)$. The group of $S^{19}$ would have to map onto the stem 40, and on Baer's last page one class is missing there.

## 21. The $E_2$ page by a program of our own (2026-12-28)

`programs/unadams`, in Rust: $E_2$ of all spheres at once with $E$, $H$, $P$ and all compositions. It does not use the lambda algebra, on which Baer's program and our Python script rest, but a minimal resolution of each sphere in the category of unstable modules (how: `programs/unadams/README.md`).

**The whole range of Baer's $E_2$ page takes 42 seconds and 0.4 GB** on 16 threads (8 cores, no other work on the machine). For the same step his README gives about 6 hours to 76 on a laptop, and 3.2 minutes to 70.

| stem + filtration to | 40 | 50 | 60 | 66 | 76 |
|---|---|---|---|---|---|
| time | 0.15 s | 0.7 s | 3.4 s | 8.8 s | 42 s |
| memory | 10 MB | 21 MB | 66 MB | 137 MB | 0.4 GB |
| time with compositions | – | 1.3 s | 5.7 s | 15 s | 73 s |
| memory with compositions | 37 MB | 127 MB | 397 MB | 0.8 GB | 2.6 GB |

From 66 to 76 the time grows by a factor of 5 and the memory by 3. If that goes on, 90 would take 7 to 10 minutes and 2 to 3 GB; this is not measured.

**Compositions.** To 76 the program computes 13.9 million values, and 697,790 compositions of basis elements are not 0.

**Comparison** (`scripts/tables/unstable_compare.py`). The bases differ, so it compares what does not depend on them, in stems above 0 (the compositions also with factors in stem 0):

| | against | range | differences |
|---|---|---|---|
| dimensions | Baer's data | $S^2$ to $S^{76}$, $s+f\le76$; 40,516 places not 0 | 600, all explained below |
| ranks of $E$ and of each $E^k$ | the same | 36,930 places not 0 | none |
| rank of $H$ | the same | 7,739 places not 0 | the same 600 |
| ranks of $P$ and of $HP$ | the same | 5,072 and 3,204 places not 0 | none |
| ranks of $x,y\mapsto x\circ y$, on either factor and on the tensor product | Baer's data | 423,837 pairs of places in his table | none; 238,425 pairs are only in ours |
| dimensions, ranks of $E^k$ | our Python script | $S^1$ to $S^{27}$, $s+f\le27$ | none |

The 600 places lie in the infinite towers under $h_0$ of the even spheres (stem $n-1$), from filtration 28 on, where his files stop; each lacks exactly one class. In stem 0 the towers stop there too; below that the dimensions and maps agree, except $P$ into the last three filtrations before the cut.

In each of the 238,425 pairs both factors and the product lie in infinite towers under $h_0$ (stem 0, or stem $n-1$ on an even sphere). Such products are easy to know, and his table does not list them.

Equal ranks do not prove that there is one isomorphism of all pages that respects all maps and compositions. No second program has checked that.

**What the next stages need.**

- *Names.* The scripts `scripts/stems/unstable_*.py` use Baer's classes. Either they are changed to ours, or an isomorphism that respects the maps and compositions is computed; whether they leave choices is not known.
- *Differentials.* Done in §22, with the stable differentials of Lin, Wang and Xu; without external data these are a task of their own.

## 22. The differentials by our own rules (2026-12-28)

`unadams --moore` computes the map from the odd spheres to Ext of $S/2$, and a second program in the same folder, `unadams-pages`, the differentials $d_2$ to $d_8$ of all spheres to stem + filtration 76. The rules are Baer's: naturality for $E$, $H$, $P$ and the map to $S/2$, and the Leibniz rule for compositions (`programs/unadams/README.md` has them in full). His differentials are not an input.

**What is taken from others.**

- *The stable differentials* of the sphere and of $S/2$: Lin, Wang and Xu, *Machine proofs for Adams differentials and extension problems among CW spectra*, the data set (Zenodo 14875701, CC BY 4.0). `scripts/stems/unstable_input.py` translates them. Their classes are monomials; which of our classes a generator is, follows from their relations. Of 191 generators to 76, 24 keep more than one choice; a fact is then used only if it holds for each choice, which weakens what is known of 2 of 1,379 classes.
- *The Leibniz rule* $d_r(x\circ Ey)=d_r(x)\circ y+x\circ d_r(Ey)$ for $x$ on $S^n$ in stem $s$ and $y$ on $S^{n+s-1}$: Proposition `prop:leibniz` of Baer 2026, which cites Bousfield and Kan (1973) and Ivanov, Mikhailov and Wu (2018). The proof of Ivanov, Mikhailov and Wu is read in §25. We use it only if $x$ and $y$ live to $E_r$. The other Leibniz rule, that of `research/stems-procedure.md` §11, is not used.
- *That the map to $S/2$ is one of spectral sequences* (Mahowald; Theorem `thm:mah` there). Our algebraic map is computed from the resolutions; to 76 it is 0 on double suspensions (26,421 classes) and, where $H$ is not 0 stably (1,288 classes), its top cell is $H$.

**The map to $S/2$ against Baer's.** The ranks agree with his `C2.csv` in all but nine places. In six of them our map is not 0 on the class of Hopf invariant one in stem $2^k-1$, whose image has filtration 0; his file leaves these out. The other three are $(5,52,8)$, $(7,54,8)$ and $(15,62,8)$, all with image in stem 49, filtration 7 of $S/2$. There his file has no row, so his map is read as 0. But by his own `H.csv` and `E.csv` a class in each has a Hopf invariant that is not 0 stably, and the top cell of the map is the stable $H$. So rows seem to be missing in his file. His proof chains use the 0 in three places: for $d_2$ and $d_5$ on $(5,52,8)$ and for $d_2$ on $(7,54,8)$. No result of ours depends on it (§23).

**Time.** On 16 threads: $E_2$ with all maps, compositions and the map to $S/2$ in 83 seconds and 2.7 GB, the differentials then in 64 seconds on one thread with 1.4 GB. No rule contradicts another one.

**The blind test** (`scripts/tables/unstable_compare_pages.py`): the rank of each $d_r$ in each place of $S^2$ to $S^{76}$ where source and target are not 0 on Baer's page and lie in the range. **No rank that both decide is different.**

| | $d_2$ | $d_3$ | $d_4$ | $d_5$ | $d_6$ | $d_7$ | $d_8$ |
|---|---|---|---|---|---|---|---|
| equal and not 0 | 7,888 | 2,095 | 1,416 | 0 | 0 | 0 | 0 |
| equal and 0 | 14,357 | 7,025 | 4,156 | 2,604 | 2,099 | 1,786 | 1,454 |
| only we decide | 410 | 1,463 | 2,043 | 1,752 | 1,322 | 1,267 | 1,015 |
| only Baer decides | 2 | 6 | 0 | 1 | 2 | 0 | 0 |
| both open | 132 | 351 | 457 | 423 | 391 | 336 | 242 |

These are the numbers with our tables to stem + filtration 84, compared to 76. With tables to 76 only Baer decides in 13 places. One rule was added after the first count, which had 35: if $x$ survives to $E_r$ and not beyond, then $d_r(x)\ne0$.

A rank of his counts as decided only if no open differential of an earlier page touches the place. Most places that only we decide lie near the end of his range, above stem + filtration 60. The test is not independent in everything: the rules are the same, and so may be the stable input.

**What he decided by hand.** Of his 17 $d_3$ by contradiction (`python/stable/Contradiction3.txt`) our rules find 14, with the same rank. The other three stay open here: $(10,38,10)$, $(10,46,14)$ and $(14,36,7)$, as (sphere, stem, filtration). §23 has an argument for each. The eleven places that only he decides are these three, $(10,52,14)$, $(14,50,11)$ and $(14,58,15)$, all $d_3$; $d_2$ on $(8,60,7)$ and $(8,61,5)$; $d_5$ and $d_6$ on $(24,41,3)$; $d_6$ on $(16,33,3)$. His second list by hand, of $d_4$ (`Spurious4.txt`), was not compared line by line.

**A second test, against Toda's method.** For the 574 finite groups in the stems 1 to 32 that Toda, Mimura, Mori, Oda, Miyauchi and Mukai give, the classes that may survive to $E_9$ bound the order from above. In 563 the bound is the order, in 11 it is twice the order, and in none it is smaller.

**Without the Leibniz rule** (`--naturality-only`) no rank is different either, but 3,734 places that Baer decides stay open (with tables to 76, before the rule added later), and 547 of the 574 orders come out.

**What stays open.** Differentials from $d_9$ on, and the places in the table.

## 23. The groups of the atlas from our own pages (2026-12-28)

The scripts of §§7 to 14 start from the classes and differentials of `programs/unadams`. `scripts/stems/unstable_own.py` reads them; Baer's archive can be given in their place, for comparison. The tables go to stem + filtration 84, because in high filtration the targets from the stems 46 to 51 lie beyond 76. That takes 19 minutes for $E_2$ and the compositions and 5 for the differentials.

**Result.** Every group and every order in the tables that rest on these scripts comes out as before, or is untouched; none is contradicted. `scripts/tables/unstable_compare_sources.py` compares the dimensions, the ranks of $h_0$, $E$, $H$, $P$ and the bounds for the orders in each cell.

| Table | Cells | |
|---|---|---|
| `unstable_groups_stems_33_50` | 439 | 402 derived again by `unstable_propagation.py`; 37 rest on §§14 to 17 |
| `unstable_last_page_groups_stems_36_45` | 25 | all derived again |
| `unstable_compared_groups_stems_34_49` | 32 | all derived again, with the same output line by line |
| `baer_order_two_stems_36_48` | 12 | same page, same order |
| `exact_orders_stems_34_50` | 44 | 22 follow from the exact sequences alone; for 22 the bounds are those that Baer's page gives, and the inputs of §17 are needed as before |
| `baer_orders_stems_33_50` | 121 | his printed ranges, a citation; ours agree, in 64 cells they are narrower |

The 37 groups are those that the test names in `OTHERWISE`. For each of them the page, the maps and the bounds are the same from both sources, so the arguments of §§14 to 17 read the same on our page. They have not been carried out again.

**Places that our rules leave open and the groups need.**

- The orders of the groups decide $d_4$ on $(13,30,5)$ to $(16,30,5)$, $(8,37,6)$ and $(14,42,7)$, as before, and also $d_3$ on $(10,38,10)$ and $(10,46,14)$, which Baer entered by hand. The program checks this: without these differentials the page of the target is too large for the exact sequences.
- $d_3$ on $(14,36,7)$, entered by hand too: the target $(14,35,10)$ detects $[\iota_{14},\eta^2\bar\kappa]=[\iota_{14},\eta^2]\circ\bar\kappa$, and $[\iota_n,\eta^2]=0$ for $n\equiv2\pmod 4$ (Hilton and Whitehead; Golasiński and Mukai (2.2)). So the target is hit, and one differential only can do it.
- In $(10,24,5)$, $(18,32,5)$, $(26,40,5)$ and $(34,48,5)$ the rank is known and the kernel not. It is the class with $H=0$, by the argument in the program.
- $(24,41)$: $d_5$ and $d_6$ from filtration 3 stay open. The atlas has this group from §17, not from the page alone. $(14,50,11)$ touches only orders for which the atlas has a range.

**What stays external.** The stable differentials of the sphere and of $S/2$ by Lin, Wang and Xu; two stable extensions by 2 by Isaksen, Wang and Xu; the known groups of the literature; the arguments by hand in `unstable_propagation.py` (`PERMANENT`, `NOT_HIT`, `ORDER_IN_J`, `KERNEL_CASE`) and in §§14 to 17. None of Baer's decisions by hand is an input.

**The neighbour program** (`unstable_neighbours.py`) with the same known groups: no known group is excluded from either source, and no cell with one group left has another one from the other source. One group is left in 853 cells from our pages, in 821 from Baer's. In $(10,37)$, $(11,37)$ and $(14,35)$ only his page settles it, because this program does not use the decisions about $(10,38,10)$ and $(14,36,7)$ above.

**The three rows** that seem to be missing in Baer's map to $S/2$, $(5,52,8)$, $(7,54,8)$ and $(15,62,8)$: `unadams-pages` was run to 76 with these rows taken out of our map as well. The output is the same line by line. So no differential of ours depends on them, in either direction.

**Seven new groups.** Our pages decide more than Baer's near the stem 49, and the propagation then gives seven groups that the atlas did not have:

| $(n,s)$ | $\pi_{n+s}(S^n)$ at 2 |
|---|---|
| $(10,43)$ | $(\mathbb{Z}/8)^2\oplus(\mathbb{Z}/2)^5$ |
| $(7,49)$, $(9,49)$ | $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^4$ |
| $(8,49)$ | $(\mathbb{Z}/8)^2\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^6$ |
| $(7,50)$, $(9,50)$ | $\mathbb{Z}/8\oplus\mathbb{Z}/2$ |
| $(8,50)$ | $(\mathbb{Z}/8)^2\oplus(\mathbb{Z}/2)^2$ |

Six of the seven need the Leibniz rule and classes beyond stem + filtration 76 (§24, a second reading).

`unstable_neighbours.py`, which does not use the propagation, finds the five in the rows of $S^7$, $S^9$ and $(8,50)$ too; for $(8,49)$ it leaves four groups, this one among them, and leaves out $(10,43)$. Both programs start from the same differentials, which nobody else has. After the second reading and the second computation (§24) they are in the atlas: tables `unstable_group_pi_53_s10` and `unstable_groups_s7_s8_s9_stems_49_50`. The propagation also gives $(21,45)$, from both sources: $\mathbb{Z}/16\oplus(\mathbb{Z}/2)^7$.

## 24. A second reading of the seven groups of §23 (2026-12-28)

By another instance of Claude than the one that wrote §23, with a helper that got the seven groups and the sources before §23 and the scripts, and was asked to refute them. **All seven hold, given the inputs below. Six of them were not reached independently.** All seven are in the atlas, and nobody has refereed any of it. Places are (sphere, stem, Adams filtration).

| $(n,s)$ | Verdict | Weakest step |
|---|---|---|
| $(10,43)$ | holds | the extensions, which take $(9,43)$ from our own table |
| $(7,49)$, $(8,49)$, $(7,50)$, $(8,50)$, $(9,50)$ | hold | $d_3\neq0$ on $(7,50,6)$, below |
| $(9,49)$ | holds | the same, and $d_3=0$ on $(9,49,7)$ |

**$(10,43)$ rests on naturality alone.** Baer's page determines a $d_4$ on $(9,44,9)$; its image under $E$ kills the one open class, in $(10,43,13)$. No rule for compositions and nothing beyond stem + filtration 76 is used. The differential on $(9,44,9)$ itself was not derived again.

**The other six rest on two places that Baer leaves open.** Each of their pages differs from his by one class. Let $x$ be the class of $(7,50,6)$ and $p$ the one of $(9,49,7)$. `unadams-pages --naturality-only` leaves $d_3x$ and $d_3p$ open (values $0$ or not). With the Leibniz rule for compositions of §22 (Baer's Proposition `prop:leibniz`, not the generalised rule of `research/stems-procedure.md`) both are decided, through the permanent class $\bar\kappa$:

- **$d_3x\neq0$.** (1) The stable $d_3$ on the class of $(67,9)$ is not $0$ (Lin, Wang and Xu). (2) By naturality the $d_3$ of the class $w$ of $(8,67,9)$ over it is one of two classes of $(8,66,12)$. (3) $\nu_7\circ E^2(d_3w)$ is then the same for both. (4) On $E_2$, $\nu_7\circ E^2w=x\circ\bar\kappa$, and its $d_3$ is $\nu_7\circ E^2(d_3w)=b\circ\bar\kappa\neq0$ for a class $b$ of $(7,49,9)$. (5) As $d_3(x\circ\bar\kappa)=d_3x\circ\bar\kappa$, $d_3x\neq0$.
- **$d_3p=0$.** $p\circ\bar\kappa$ survives to $E_7$ by naturality alone. So $d_3p\circ\bar\kappa=0$, while the one other value $m$ of $d_3p$ has $m\circ\bar\kappa\neq0$ in $(9,68,14)$.

With these two facts the orders and the extensions follow from the page. Where $d_3x=0$, the group in $(7,50)$ would be $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$; where $d_3p\neq0$, the group in $(9,49)$ would be $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$.

**The inputs.** For all seven: $E_2$ with $E$, $H$ and compositions, and the differentials (our programs; Baer's ranks agree to 76). For the six besides: **products and $E$ beyond stem + filtration 76** (computed a second time, below); the stable $d_3$ on $(67,9)$; the Leibniz rule (§25). $(8,49)$ and $(8,50)$ are $(7,s)$ plus $(15,s-7)$ by the Hopf fibration; $(15,42)$ and $(15,43)$ are groups of the atlas, and no open place touches them.

**Later differentials.** By the degrees, $d_9$ or longer could act on most of the seven. For each of them the lower bound of the order from the exact sequences and known groups (`Late` in `unstable_propagation.py`) is the size of the page, so none can make the group smaller. Baer's printed lower bounds are these orders too, except for $(9,49)$, where he has $2^6$ and the sequences give $2^7$.

**Also tried.** The page tables were computed again from the stored $E_2$ data and are the same byte for byte. The seven groups come out unchanged when the inputs by hand of `unstable_propagation.py` are left out, one kind at a time, except that $(8,49)$ then needs `ORDER_IN_J` (for $(15,42)$). No arbitrary choice of a kernel or an image touches the seven.

**Not read:** $(21,45)$ and the narrower order ranges of §23.

**The second computation** (2026-12-29, `programs/unstable-check`). A new program that shares no code with `unadams`: the admissible basis of Adem instead of Milnor's, one minimal resolution for each sphere asked for, chain maps for $E$ and for compositions. It is the same method, not another one: the lambda algebra would need up to $10^{10}$ monomials in one place. Its claims do not depend on a basis, and it stops if one fails. **All hold.** Here $x$, $p$, $m$, $\nu_7$ and $\bar\kappa$ are the only classes of their places.

- **For $d_3x\neq0$.** $x\circ\bar\kappa\neq0$. For every $y$ of $(8,67,9)$, $\nu_7\circ E^2y=x\circ\bar\kappa$ if $y$ is not stably 0, and else 0. On $(7,49,9)$ the map $y\mapsto y\circ\bar\kappa$ has rank 1, and its kernel is 0 on $S^{11}$; so it does not contain $b$, which is 0 only from $S^{18}$ on. For every $v$ of $(8,66,12)$, $\nu_7\circ E^2v=b\circ\bar\kappa\neq0$ if $v$ is not stably 0, and else 0.
- **$d_2w=0$.** A lift of the stable class is $E^2$ of a class of $S^6$, and $E^2$ of $(6,66,11)$ has no class that is stably 0.
- **$b\circ\bar\kappa$ is not a $d_2$ boundary.** $(7,70,11)$ is spanned by the kernel of $E^2$ and a composite of permanent classes of $(7,52,8)$ and $(59,18,3)$, and $E^2(b\circ\bar\kappa)\neq0$.
- **For $d_3p=0$.** $m\circ\bar\kappa\neq0$. It is not a $d_2$ boundary, as $(9,69,12)$ is a composite of permanent classes of $(9,21,5)$ and $(30,48,7)$. And $p\circ\bar\kappa$ is a composite $(9,23,3)\circ(32,46,8)$, where every class of both places is permanent. **So $p\circ\bar\kappa$ is a permanent cycle**, and no naturality beyond stem + filtration 76 is needed for it.

**What the second program does not give:** differentials. It takes from the two programs for differentials, within stem + filtration 76, that $d_3x$ can only be $0$ or $b$, $d_3p$ only $0$ or $m$, that $d_2x=0$, $d_2p=0$ and that the factors of the composites above are permanent; from Lin, Wang and Xu that the stable $d_3$ on $(67,9)$ is not 0; and the rule that $d_r$ of a composite follows from those of its factors.

## 25. The Leibniz rule for compositions, read (2026-12-29)

**The text.** Ivanov, Mikhailov and Wu, *Leibniz rule on higher pages of unstable spectral sequences* (arXiv:1503.08314v3; in print Proc. Edinburgh Math. Soc. 61, 265–282, not compared). Read with the proofs.

**Theorem 3.2** (p. 9). Let $\mathcal M$ be a monad on pointed sets over the free group functor, filtered by normal subfunctors with $F_i\circ F_j\to F_{i+j}$, and $A$ an $\mathcal M$-algebra. Composition induces a well-defined $\odot\colon E^r(A)\times E^r(S^*)\to E^r(A)$, and for $a\in E^r_{k,l}(A)$, $b\in E^r_{s,t}(S^*)$
$$d^r(a\odot\sigma b)=(-1)^{l+t}\,d^ra\odot b+a\odot d^r\sigma b,$$
$\sigma$ the suspension. Example 3.3 applies it to the accelerated $p$-lower central series of Milnor's construction, for any prime $p$. The proof was followed step by step and holds; p. 10 has misprints (erratum `imw_2018_leibniz_proof_indices`).

**Against our rule** (§22).

| | the theorem | the rule as used |
|---|---|---|
| factors | $a$ any class of $E^r$; $b$ a class of $E^r$ of the sphere **below** the one where the composition takes it | $x\in E_r$ on $S^n$, stem $s$; $y\in E_r$ on $S^{n+s-1}$, not only $Ey$ on $S^{n+s}$: the same |
| product | $a\odot\sigma b$ lies in $E^r$ | the same |
| signs | $(-1)^{l+t}$ | none at 2 |
| pages | every $r\ge1$ | $2$ to $8$ |
| spheres | all; the sum $E(S^*)$ is written from $S^3$ on, which the proof does not use | all |
| second factor not a suspension | only that $a\odot b$ is defined, no rule for $d^r$ | none of the two programs uses one |

**Two things the text does not give.** It identifies $E^1$ with the lambda algebra, and $\odot$ with its product, for odd $p$ only (§§3.3 and 3.4). At $p=2$ that $\odot$ on $E_2$ is the composition that our programs compute (the product of the lambda algebra, the Yoneda product of unstable Ext) is classical: Bousfield, Curtis, Kan, Quillen, Rector and Schlesinger, Topology 5 (1966), and Bousfield and Kan, Trans. AMS 177 (1973), 319–343. Neither was read. And it does not treat convergence: that a composite of permanent classes detects the composite of the elements follows from its §2.1 (the pairing is composition of maps) and the convergence of the series for spheres, which is classical and was not read.

**The uses.**

- *The six groups of §24.* Covered. $d_3x\circ\bar\kappa=d_3(x\circ\bar\kappa)$ is the rule with $a=x$ on $S^7$, $b=\bar\kappa$ on $S^{56}$. $d_3(\nu_7\circ E^2w)=\nu_7\circ E^2(d_3w)$ is the rule with $a=\nu_7$ and $b=Ew$ on $S^9$, a class of $E_3$ since $w$ on $S^8$ is one. The first reading wrote $\nu_5\circ w$, which would need $w$ to be a suspension of a class of $S^7$; the form with $\nu_7$ needs no such thing. That $p\circ\bar\kappa$ is permanent is the pairing alone.
- *Baer's pages*, so every table that starts from them, and *`unadams-pages`* (§22): the rule in the form above, forwards and backwards. Covered. So are the steps "a composite of permanent classes is permanent" in §§8 to 17 and 24, and "a composite has at least the sum of the filtrations", which is the filtration condition of the theorem.
- *$y\circ-$ and $-\circ Ez$ on groups* (§10) are homomorphisms of homotopy theory and use no spectral sequence.
- *The differentials by hand* (the 104 zeros that the second program of §10 takes as input, on which 53 of its groups rest): from naturality, from $J$ and $K(1)$, and from composites. The 16 relations for compositions named one by one in the report of that work have the form of the theorem. The 922 relations in its list do not record which rule gave them; they were not checked one by one.

## 26. Every group of the atlas as input (2026-12-30)

The earlier runs of the propagation (§10) started from the published groups; the groups read off Baer's pages were its output, not its input. A run with **all** of them as input, the arguments of §§14 to 20 included, and with the exact orders of §17, gives two more groups, a short list for a third cell, and two more exact orders. Ours and unrefereed; at 2; on Baer's pages; cells are $(n,s)$.

| $(n,s)$ | $\pi_{n+s}(S^n)$ at 2 |
|---|---|
| $(16,36)$ | $(\mathbb{Z}/2)^7$ |
| $(21,45)$ | $\mathbb{Z}/16\oplus(\mathbb{Z}/2)^7$ |
| $(25,42)$ | one of $(\mathbb{Z}/8)^2\oplus(\mathbb{Z}/2)^5$, $(\mathbb{Z}/8)^2\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$; order $2^{11}$ |

Orders: $2^8$ for $(5,50)$ and $2^{11}$ for $(9,48)$, where Baer has ranges (the run also gives $2^8$ for $(13,48)$, which the atlas had). **$(9,48)$ rests on our own groups $(9,49)$, $(8,50)$, $(9,50)$ of §23**, and so on what §24 lists; without one of them the order is again $2^{10}$ or $2^{11}$.

**$(16,36)$ by hand** (second reader). In $\pi_{n+s}$ the sequence $(31,22)\xrightarrow{P}(15,36)\xrightarrow{E}(16,36)\xrightarrow{H}(31,21)\xrightarrow{P}(15,35)$ is exact. $\pi^s_{21}=\langle\sigma^3,\eta\bar\kappa\rangle$, and $\sigma^3=H(\sigma^*_{16}\circ\sigma^2)$, $\eta\bar\kappa=H(\eta^*_{16}\circ\bar\kappa)$: so $H$ is onto, and both lifts have order 2 (the second as $2\eta^*_{16}=0$). $\pi^s_{22}=\langle\nu\bar\sigma,\eta^2\bar\kappa\rangle=H\langle\nu^*_{16}\circ\bar\sigma,\ \eta^*_{16}\circ\eta\bar\kappa\rangle$, so $P=0$ on it. Hence $(16,36)\cong(15,36)\oplus(\mathbb{Z}/2)^2$, and $(15,36)=(\mathbb{Z}/2)^5$ (§10). $H(\eta^*_{16})=\eta_{31}$, $H(\nu^*_{16})\equiv\nu_{31}$ mod $2\nu_{31}$ and $2\eta^*_{16}=0$ are Toda, Lemma 12.14 (p. 154), read on the page image. $\sigma^*_{16}$ is in the stem 22, beyond Toda's book: that its Hopf invariant is an odd multiple of $\sigma_{31}$ is read here off Baer's map $H$, not off a printed source; the lifts have order 2 as their second factors are suspensions of elements of order 2.

**$(21,45)$ by hand** (second reader). The order is $2^{11}$, the size of the page. $E^2(19,45)$ is $\mathbb{Z}/16\oplus(\mathbb{Z}/2)^5$. The two remaining classes are $P$ of an element of $\pi_*(S^{43})$, in filtration 15 and of order 2, and $z$ in filtration 7, with $H\neq0$ on $S^{20}$. $z=Ez'$, $H(z')\in\pi^s_{26}=(\mathbb{Z}/2)^2$, so $2z\in E^2(19,45)$; by the filtrations it is $0$ or $8x$ with $x$ a generator of $\mathbb{Z}/16$, and $z$ may be changed to have order 2. The second program (§10, `unstable_neighbours.py`) finds this group too.

**$(25,42)$ is not entered as a group.** The propagation gives $(\mathbb{Z}/8)^2\oplus(\mathbb{Z}/2)^5$. The second reader checked the order, the two chains of three classes and two of the extensions by other maps. A third reader, looking for a second argument, excluded the rest of the open classes but two: with $x$ the element with $H(x)=\bar\sigma$ on $S^{24}$ and $w$ the class of filtration 6 that dies on $S^{26}$, what is **not proved by hand is that $2x$ is neither $w$ nor $P(\eta\mu_{17})$** (filtration 12), alone or together. Every other class of filtrations 6, 12 and 22 is excluded stably: $2\pi^s_{42}$ is detected in filtrations 7 and 8 only. If one of the two survived, the group would be $(\mathbb{Z}/8)^2\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$. **One program and two partial readings**, so the atlas has the order and names both candidates; a further short attempt at a proof on 2026-12-30 gave nothing. The other two groups and the orders do not depend on this.

**The second reader** (another instance of Claude, asked to refute these claims) refuted none. It found no input that depends on a claimed cell, the lower bounds unchanged without the inputs by hand of the propagation, and $(5,50)$ already from the stable groups and the stems $\le32$. It did not check Baer's data or the pages.

### What is still open in the stems 33 to 50

105 cells of `baer_orders_stems_33_50` have no group here (64 with $s>3n-4$). For **54** the order is exact and only extensions by 2 are open; the list of candidates is what the bounds of the propagation and, where it applies, the neighbour program leave. **It is information, not a value.** A second reader found none missing and none wrongly excluded by a removal test: with all groups of the stems above 32 taken out of the input and only their orders given, neither program struck out a true group (625 cells for the bounds, 464 for the neighbour program). That tests consistency, on the same data, and is no proof that the filters are sound; the table was computed with the three new groups as input. For **51** a differential is missing: one of $d_9$ or longer that no map excludes, or one that Baer's data leave open.

**Each candidate assumed in turn** (2026-12-31). The lists in the table are now shorter in 30 cells, together 238 candidates instead of 442. Each candidate is assumed to be the group, the whole propagation is run with it as one more known group, and the candidate is rejected if the run ends in a contradiction. This reaches along chains of maps, further than the neighbour program, which looks one step away. $(24,46)$, with 65 candidates, is above the program's limit of 60 and was left as it was. No list came down to one, so no group is new.

```bash
uv run python scripts/stems/unstable_case_split.py DIR --jobs 7
```

with `DIR` Baer's unpacked archive; about 20 minutes. The inputs are the groups and the exact orders of the atlas, without the group at $(25,42)$.

- **No list depends on $(25,42)$**: with that cell taken out of the pages altogether (`--drop 25,42`) the lists are the same. The runs that keep it find its one group themselves, from the same one program.
- **No list rests on the neighbour program.** The command does not use it, and intersecting its lists with these removes nothing.
- **An unknown $h_0$** (a product $y\circ h_0$ that the tables do not give) used to be read as $h_0=0$, which the rules would have taken as a constraint. It now constrains nothing. Baer's tables have no such case in these stems (they list every non-zero composition up to stem + filtration 76, and no page class lies beyond), so no list and no group changed.
- **Control** (`tests/test_unstable_case_split.py` has a part of it): with half of the known groups of the stems 33 to 47 withheld, on the pages of the test fixture, 66 cells had a choice, the split cut 245 candidates to 191 and never rejected the true group. A second pass, rejecting a candidate if some neighbouring open cell then has none left, rejected nothing more.
- **Second reading** (another instance of Claude, asked to refute): it could not refute a rejection by the propagation; it read that an assumed group enters only through the orders of $2^jG$, that the rules are consequences and that their shortcuts can only miss a contradiction. It traced two rejections, at $(14,45)$ and $(26,42)$. It did not check the page data and maps, which classes are taken as permanent, or the other rejections.

**One extension for many cells.** In a stem, the cells whose lists differ by one extension share it: on each page one question of the form $2x=y$ is open, with $x$ of filtration 4 to 6 and $y$ of filtration 7 to 10.

| $s$ | cells | $x$, $y$ in filtrations |
|---|---|---|
| 40 | $n=20,22,23,24$ | $4\to8$ on $S^{20}$, $4\to7$ on $S^{22}$ (two places on $S^{23}$, $S^{24}$) |
| 47 | $n=13,15,18,19,20$ | $5\to9$ on $S^{13}$, $5\to10$ on $S^{20}$ |
| 48 | $n=11$ to 15, 20, 21, 28 | $6\to8$ on $S^{11}$, $4\to8$ on $S^{28}$ |

$x$ is not visibly a composite with a suspension of order 2, else the propagation would have used it. The next tool would be Toda brackets or a formula for $2x$ from $H(x)$; we have not found one that applies.

**$(18,40)$.** $\mathbb{Z}/32\oplus(\mathbb{Z}/4)^2\oplus(\mathbb{Z}/2)^2$ or $\mathbb{Z}/16\oplus\mathbb{Z}/8\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$. The class of filtration 19, $P^4c_0$, is stably $\eta\rho_{39}$ and no double. Left open is whether some $16y$ has the class of filtration 14. That needs more than the page: for instance $J_{40}(P^{17})$ and the value of that class in it.

**The five questions about $\pi^s_*(P_n)$** (§20). The program of `stunted-projective-groups.md` leaves the same two candidates, so each needs an argument by hand as in step 27 there.

| $s$ | $n$ | $\log_2$ order | candidates, or their number | missing |
|---|---|---|---|---|
| 33 | 12 | 7–8 | — | the order: a differential (d9 or later, or one open in Baer) |
| 34 | 12 | 12–14 | — | the order: a differential (d9 or later, or one open in Baer) |
| 35 | 10 | 10 | 8^2·4·2^2, 8^2·2^4 | extensions by 2 |
| 38 | 12 | 13 | 32·8·4·2^3, 32·4^3·2^2, 32·4^2·2^4 | extensions by 2 |
| 38 | 16 | 18 | 32·16·8^2·2^3, 16^3·8·2^3, 16^2·8^2·2^4 | extensions by 2 |
| 40 | 7 | 9–10 | — | the order: a differential (d9 or later, or one open in Baer) |
| 40 | 8 | 17–19 | — | the order: a differential (d9 or later, or one open in Baer) |
| 40 | 18 | 11 | 32·4^2·2^2, 16·8·4·2^2 | extensions by 2 |
| 40 | 20 | 9 | 4^2·2^5, 4·2^7 | extensions by 2 |
| 40 | 22 | 12 | 8·4^2·2^5, 8·4·2^7 | extensions by 2 |
| 40 | 23 | 12 | 4^2·2^8, 4·2^10 | extensions by 2 |
| 40 | 24 | 16 | 4^2·2^12, 4·2^14 | extensions by 2 |
| 41 | 7 | 8–9 | — | the order: a differential (d9 or later, or one open in Baer) |
| 41 | 8 | 16–18 | — | the order: a differential (d9 or later, or one open in Baer) |
| 41 | 10 | 8–9 | — | the order: a differential (d9 or later, or one open in Baer) |
| 41 | 20 | 10 | 8·2^7, 4^2·2^6, 4·2^8 | extensions by 2 |
| 42 | 6 | 11 | 8·4·2^6, 8·2^8 | extensions by 2 |
| 42 | 10 | 9–10 | — | the order: a differential (d9 or later, or one open in Baer) |
| 42 | 20 | 16 | 32·8^2·4·2^3, 32·8·4^3·2^2, 32·8·4^2·2^4 | extensions by 2 |
| 42 | 24 | 15 | 16·8^2·2^5, 8^3·2^6 | extensions by 2 |
| 42 | 26 | 11 | 16·8·2^4, 8^2·4·2^3 | extensions by 2 |
| 43 | 4 | 16–17 | — | the order: a differential (d9 or later, or one open in Baer) |
| 43 | 12 | 10–12 | — | the order: a differential (d9 or later, or one open in Baer) |
| 43 | 14 | 7–8 | — | the order: a differential (d9 or later, or one open in Baer) |
| 43 | 18 | 5 | 8·4, 8·2^2 | extensions by 2 |
| 44 | 4 | 12–14 | — | the order: a differential (d9 or later, or one open in Baer) |
| 44 | 10 | 10–12 | — | the order: a differential (d9 or later, or one open in Baer) |
| 44 | 11 | 4–5 | — | the order: a differential (d9 or later, or one open in Baer) |
| 44 | 12 | 9–10 | — | the order: a differential (d9 or later, or one open in Baer) |
| 44 | 13 | 5 | 8·2^2, 4·2^3 | extensions by 2 |
| 44 | 14 | 8–9 | — | the order: a differential (d9 or later, or one open in Baer) |
| 44 | 22 | 10 | — | a differential (d9 or later, or one open in Baer) |
| 44 | 23 | 6 | 8·4·2, 8·2^3 | extensions by 2 |
| 44 | 24 | 8 | 8·4·2^3, 8·2^5 | extensions by 2 |
| 45 | 10 | 6–7 | — | the order: a differential (d9 or later, or one open in Baer) |
| 45 | 11 | 4–5 | — | the order: a differential (d9 or later, or one open in Baer) |
| 45 | 12 | 8–10 | — | the order: a differential (d9 or later, or one open in Baer) |
| 45 | 13 | 6 | 5 | extensions by 2 |
| 45 | 14 | 6 | 16·2^2, 8·2^3 | extensions by 2 |
| 45 | 20 | 12 | 16·4·2^6, 16·2^8 | extensions by 2 |
| 46 | 10 | 12 | 16·8·4·2^3, 16·8·2^5 | extensions by 2 |
| 46 | 12 | 11–13 | — | the order: a differential (d9 or later, or one open in Baer) |
| 46 | 13 | 11 | 12 | extensions by 2 |
| 46 | 14 | 13 | 13 | extensions by 2 |
| 46 | 15 | 13 | 8 | extensions by 2 |
| 46 | 16 | 19–21 | — | the order: a differential (d9 or later, or one open in Baer) |
| 46 | 17 | 13 | 8 | extensions by 2 |
| 46 | 18 | 12 | 8 | extensions by 2 |
| 46 | 19 | 13 | 5 | extensions by 2 |
| 46 | 20 | 16 | 8 | extensions by 2 |
| 46 | 21 | 14 | 32·8·2^6, 16·8·2^7, 8^2·4·2^6 | extensions by 2 |
| 46 | 22 | 14 | 32·8·2^6, 16·8·2^7, 8^2·4·2^6 | extensions by 2 |
| 46 | 23 | 15 | 32·8·2^7, 16·8·2^8 | extensions by 2 |
| 46 | 24 | 23 | 65 | extensions by 2 |
| 47 | 12 | 9–12 | — | the order: a differential (d9 or later, or one open in Baer) |
| 47 | 13 | 13 | 32·4^2·2^4, 32·4·2^6 | extensions by 2 |
| 47 | 14 | 19 | 32·8^2·4·2^6, 32·8·4^3·2^5, 32·8·4^2·2^7 | extensions by 2 |
| 47 | 15 | 17 | 32·4^2·2^8, 32·4·2^10 | extensions by 2 |
| 47 | 16 | 20–22 | — | the order: a differential (d9 or later, or one open in Baer) |
| 47 | 17 | 17 | 32·4^3·2^6, 32·4^2·2^8, 32·4·2^10 | extensions by 2 |
| 47 | 18 | 15 | 32·4^2·2^6, 32·4·2^8 | extensions by 2 |
| 47 | 19 | 14 | 32·4^2·2^5, 32·4·2^7 | extensions by 2 |
| 47 | 20 | 15 | 32·4^2·2^6, 32·4·2^8 | extensions by 2 |
| 48 | 9 | 11 | 4 | extensions by 2 |
| 48 | 10 | 10–12 | — | the order: a differential (d9 or later, or one open in Baer) |
| 48 | 11 | 8 | 4^2·2^4, 4·2^6 | extensions by 2 |
| 48 | 12 | 11 | 4^3·2^5, 4^2·2^7 | extensions by 2 |
| 48 | 13 | 8 | 4^2·2^4, 4·2^6 | extensions by 2 |
| 48 | 14 | 15 | 8·4^2·2^8, 8·4·2^10 | extensions by 2 |
| 48 | 15 | 14 | 4^2·2^10, 4·2^12 | extensions by 2 |
| 48 | 16 | 19–20 | — | the order: a differential (d9 or later, or one open in Baer) |
| 48 | 17 | 14 | 4 | extensions by 2 |
| 48 | 18 | 16 | — | a differential (d9 or later, or one open in Baer) |
| 48 | 19 | 8–9 | — | the order: a differential (d9 or later, or one open in Baer) |
| 48 | 20 | 8 | 4^2·2^4, 4·2^6 | extensions by 2 |
| 48 | 21 | 8 | 4^2·2^4, 4·2^6 | extensions by 2 |
| 48 | 28 | 10 | 4^2·2^6, 4·2^8 | extensions by 2 |
| 49 | 6 | 10–13 | — | the order: a differential (d9 or later, or one open in Baer) |
| 49 | 10 | 5–8 | — | the order: a differential (d9 or later, or one open in Baer) |
| 49 | 11 | 5–8 | — | the order: a differential (d9 or later, or one open in Baer) |
| 49 | 12 | 12–16 | — | the order: a differential (d9 or later, or one open in Baer) |
| 49 | 13 | 7–9 | — | the order: a differential (d9 or later, or one open in Baer) |
| 49 | 14 | 8–11 | — | the order: a differential (d9 or later, or one open in Baer) |
| 49 | 15 | 9–12 | — | the order: a differential (d9 or later, or one open in Baer) |
| 49 | 16 | 15–20 | — | the order: a differential (d9 or later, or one open in Baer) |
| 49 | 17 | 9–12 | — | the order: a differential (d9 or later, or one open in Baer) |
| 49 | 18 | 8–10 | — | the order: a differential (d9 or later, or one open in Baer) |
| 49 | 19 | 6–7 | — | the order: a differential (d9 or later, or one open in Baer) |
| 49 | 28 | 8 | 8·4·2^3, 4^2·2^4 | extensions by 2 |
| 50 | 5 | 8 | 4 | extensions by 2 |
| 50 | 6 | 7–12 | — | the order: a differential (d9 or later, or one open in Baer) |
| 50 | 10 | 8–10 | — | the order: a differential (d9 or later, or one open in Baer) |
| 50 | 11 | 9–11 | — | the order: a differential (d9 or later, or one open in Baer) |
| 50 | 12 | 14–23 | — | the order: a differential (d9 or later, or one open in Baer) |
| 50 | 13 | 11–13 | — | the order: a differential (d9 or later, or one open in Baer) |
| 50 | 14 | 12–15 | — | the order: a differential (d9 or later, or one open in Baer) |
| 50 | 15 | 9–12 | — | the order: a differential (d9 or later, or one open in Baer) |
| 50 | 16 | 13–18 | — | the order: a differential (d9 or later, or one open in Baer) |
| 50 | 17 | 9–12 | — | the order: a differential (d9 or later, or one open in Baer) |
| 50 | 18 | 9–10 | — | the order: a differential (d9 or later, or one open in Baer) |
| 50 | 19 | 9 | 16·2^5, 8·4·2^4, 8·2^6 | extensions by 2 |
| 50 | 20 | 13–16 | — | the order: a differential (d9 or later, or one open in Baer) |
| 50 | 28 | 14 | — | a differential (d9 or later, or one open in Baer) |
| 50 | 32 | 13 | 16·8·2^6, 8^2·4·2^5, 8^2·2^7 | extensions by 2 |
| 50 | 33 | 9 | 8·4·2^4, 8·2^6 | extensions by 2 |

## 27. The three open extensions of §26, class by class (2026-12-30; read off Baer's pages, ours, unrefereed)

**None of the three is decided.** A class is named by its leading monomial in the lambda algebra, $[i_1\,i_2\dots]=\lambda_{i_1}\lambda_{i_2}\cdots$; "dies on $S^m$" means that its image there is zero in the spectral sequence. By the filtrations of §26, $x$ and $y$ are among:

| $s$ | $x$ | $y$, and where it dies |
|---|---|---|
| 40 | $[11\,15\,7\,7]$, $[19\,7\,7\,7]$ (from $S^{20}$); $[21\,5\,7\,7]$ (from $S^{22}$, dies on $S^{36}$); $[23\,11\,3\,3]$ (on $S^{24}$, dies on $S^{26}$) | on $S^{20}$: $[17\,13\,1\,2\,4\,1\,1\,1]$, dies on $S^{21}$. On $S^{22}$ to $S^{24}$: $[20\,2\,4\,5\,3\,3\,3]$, dies on $S^{25}$. Also $[5\,6\,5\,2\,3\,5\,7\,7]$, which is stable |
| 47 | $[7\,11\,15\,7\,7]$ (stable); $[15\,13\,5\,7\,7]$ (from $S^{18}$, dies on $S^{30}$) | $[7\,5\,6\,5\,2\,3\,5\,7\,7]$ (dies on $S^{14}$), $[13\,5\,6\,2\,3\,5\,7\,3\,3]$ (on $S^{20}$), $[19\,4\,2\,2\,2\,4\,5\,3\,3\,3]$ (on $S^{21}$). Also $[4\,3\,5\,6\,5\,2\,3\,5\,7\,7]$, stable |
| 48 | $[9\,7\,13\,5\,7\,7]$ (stable); on single spheres further classes of filtrations 4 to 6 that die | $[9\,3\,5\,9\,3\,5\,7\,7]$ (dies on $S^{20}$); on $S^{28}$, $[25\,13\,1\,2\,4\,1\,1\,1]$ (on $S^{29}$). Also $[4\,6\,3\,5\,9\,7\,7\,7]$, stable |

**What this says.** For a stable $x$ and a stable $y$ the extension is decided by the stable group, and the programs of §10 use that. What is left to them is a $y$ that dies: such a $y$ lies in the image of $P$ on the last sphere before. So each open question has the form
$$2x\overset?=P(z)\quad\text{on }S^m,$$
with $m=20$ or $24$ in the stem 40, $m=13$, $19$ or $20$ in the stem 47, and $m=19$ or $28$ in the stem 48. Exactness then says only that $2Ex=0$ on $S^{m+1}$, which holds either way.

**Looked at, without a result.** Table 4.2 of Mahowald's memoir has a row for the stem 40, but it is built on the stable stems of 1967, which are wrong there (§2.9 of `research/mahowald-ideas.md` on its branch), and it leaves $\pi_{41}(P_n)$ unevaluated. For $x=[21\,5\,7\,7]$, with $H(x)=\bar\sigma$, a Toda bracket $\{\tau,\eta,\bar\sigma\}$ with $[\iota_{21},\iota_{21}]=\tau\eta$ would give $2x\in\tau\circ\{\eta,\bar\sigma,2\}$. We have not checked that factorisation in this degree, nor the value of the bracket, so it is only a route to try.

**Missing:** for one $m$ in each stem, a way to compute $2x$: a formula from $H(x)$, or a bracket with its value.

**$(25,42)$:** one short further attempt, without a proof; the cell has its order and two candidates (§26).

## 28. Without Baer's data (2026-12-30; ours, unrefereed)

§23 left three things that only Baer's data decided or that had not been carried out on our own pages: the arguments by hand for 37 groups and 22 orders, and 11 differentials. **All are settled.** At 2; places are (sphere, stem, Adams filtration). His archive is read here to compare, and his chains of proof told us where to look; no value of his is an input.

### The two pages are the same page

`scripts/tables/unstable_isomorphism.py` looks for linear maps, one in each tridegree, from our basis of $E_2$ to his, that commute with $E$, $H$, $P$ and all compositions. **There are such maps**: on the places with stem $\le53$, stem + filtration $\le76$ and sphere $\le77$ no equation contradicts another, and each of them is checked on the solution. They are invertible on every place on a sphere below 40; the 23 places where the free entries did not give an invertible map lie on $S^{40}$ and higher, in stems from 39 on, where his tables reach too few products. His files stop the infinite towers under $h_0$; the values between towers that they leave out are not compared.

Under these maps the last page that the scripts read, with its boundaries, is his, in the stems to 51 and on the spheres below 40, except:

- where our rules decide more than his page does (stems 43 to 51, and one basis choice of his at $(12,41,8)$); at $(7,49,14)$ and $(8,49,14)$ the boundaries have the same dimension and another span, where his are known only up to a sum;
- at $(16,30,5)$, where neither program knows which of the two classes is the cycle of $d_4$ and each takes one. The scripts give the same output, line by line, for each of the three choices.

So each statement about $E_2$, its maps, boundaries and cycles that §§14 to 17 use is a statement about our page. **The 37 groups and the 22 orders rest on our pages**, with one change: §17 used that $x\in(24,41,3)$ survives, which was Baer's decision (below). The 11 orders that are given "if no differential longer than $d_8$ occurs" keep that condition; our programs say nothing about $d_9$. This is a transfer and not a second writing of the arguments: our program of the sequences (`Late`) alone gives 22 of the 43 exact orders only as ranges.

The comparison of the last pages stops below $S^{40}$, while some sequences reach higher spheres through $P$; the second reader compared the ranks there and found no difference.

### The eleven differentials

| places | | how |
|---|---|---|
| $(10,38,10)$, $(10,46,14)$ | $d_3\neq0$ | the orders, as before (`check_decided`) |
| $(14,36,7)$ | $d_3\neq0$ | $[\iota_{14},\eta^2]=0$, as before (§23) |
| $(10,52,14)$, $(14,50,11)$, $(14,58,15)$ | $d_3\neq0$ | the program, given the three lines above (`programs/unadams/decided.csv`): the Leibniz rule with $(10,38,10)\circ(48,14,4)$ and $(14,36,7)\circ(50,14,4)$, $(14,36,7)\circ(50,22,8)$ |
| $(16,33,3)$ | $d_r=0$ | the orders: without the class the exact sequences give a contradiction |
| $(24,41,3)$ | $d_r=0$ | Mukai, below |
| $(8,60,7)$, $(8,61,5)$ | $d_2$ | the Hopf fibration, below |

**$(24,41,3)$.** The class $x$ with $H(x)\neq0$ on $(47,18,2)$, that is $\nu^*$. $[\iota_{23},\nu^*]=0$ (Mukai, Geom. Topol. Monogr. 13, Table 2, p. 357, column $n\equiv7$ mod 8, read on the page image). So some $y\in\pi_{65}(S^{24})$ has $H(y)=\nu^*$, and $y$ is detected in filtration at most 3. The places $(24,41,1)$ and $(24,41,2)$ are 0, and of the two classes of $(24,41,3)$ the only $d_2$-cycle that is not 0 is $x$. So $x$ is a permanent cycle. Then the exact order of §17 for $(24,41)$ no longer rests on Baer's $d_5=d_6=0$.

**$(8,60,7)$ and $(8,61,5)$.** The results: $d_2$ has rank 2 on $(8,60,7)$ and is 0 on $(8,61,5)$. Our program leaves both out: $(8,60,7)$, the source of the first and the target of the second, has more than 8 classes. On $E_2$, $(8,s,f)=E(7,s,f)\oplus\sigma_8\circ(15,s-7,f-1)$ (ranks checked for the sources and the target $(8,59,9)$). On the first summand $d_2$ is that of $S^7$, which the program has: rank 2 on $(7,60,7)$, as on Baer's page. On the second it is 0:

- All of $(15,54,4)$ is $E(14,54,4)$, and $d_2=0$ on $(15,54,4)$. So $d_2(\sigma_8\circ Ey)=\sigma_8\circ d_2(Ey)=0$ (Leibniz, §25).
- In $(15,53,6)$ all is in the image of $E$ but one class, and $z=c\circ Eb$ modulo that image represents it, with $c$ the class of $(15,15,2)$ and $b$ a class of $(29,38,4)$. Here $\sigma_8\circ z=(\sigma_8\circ c)\circ Eb$, $d_2(\sigma_8\circ c)=0$ (the program, on $(8,22,3)$) and $d_2c=0$. As $d_2z=0$, $c\circ d_2Eb$ is $d_2$ of a suspension in $(15,53,6)$, which is 0. So $d_2(\sigma_8\circ z)=\sigma_8\circ(c\circ d_2Eb)=0$.

### One order more, and two ranges

With the three derived differentials the exact sequences give on our pages: the 2-primary part of $\pi_{64}(S^{14})$ has order $2^{14}$, that of $\pi_{65}(S^{15})$ $2^{10}$ or $2^{11}$, that of $\pi_{66}(S^{16})$ between $2^{15}$ and $2^{17}$. Baer prints $2^{12}$ to $2^{15}$, $2^9$ to $2^{12}$ and $2^{13}$ to $2^{18}$. The groups that the scripts find are unchanged, and nothing contradicts. All three are in the atlas, the ranges in table `own_page_orders_stem_50`.

### The results and lists of §26 (2026-12-31)

**The four results of §26 hold on our pages** (computed; no second reading). The propagation on the tables of our programs gives $(16,36)=(\mathbb{Z}/2)^7$ and $(21,45)=\mathbb{Z}/16\oplus(\mathbb{Z}/2)^7$, with and without the other groups of §26 as input. The orders $2^8$ of $(5,50)$ and $2^{11}$ of $(9,48)$ follow from the exact sequences alone (`Late`), with the groups of the atlas as input; $(9,48)$ rests on the groups of §23 as before.

**The candidate lists too.** `unstable_case_split.py`, run on both sets of pages for the cells of §26 that are printed there only with a number of candidates: ten lists are the same, that of $(5,50)$ has 3 candidates on our pages and 4 on Baer's, all among those four. $(24,46)$, above the program's limit, has the same 65 candidates before the split. With the 42 lists compared in §29, every candidate list on our pages is contained in the one on Baer's.

### What is still taken from others

The stable differentials of the sphere and of $S/2$ (Lin, Wang and Xu), two stable extensions by 2 (Isaksen, Wang and Xu), the known groups and Whitehead products of the literature, and the arguments by hand. The table of Baer's printed ranges stays a citation.

**A second reading** (another instance of Claude, asked to refute) found no mathematical claim wrong and corrected several wordings. It reran the comparison and the orders; it did not rerun the three Leibniz deductions or the three choices at $(16,30,5)$. No test in the repository checks the statement about $(16,33,3)$, which uses known groups of the stem 32.

**Seen, not entered.** On our pages the order of $\pi_{55}(S^6)$ at 2 is at most $2^{10}$, and the atlas has $2^{10}$ to $2^{12}$, whose lower end rests on Baer's orders. Together the order is $2^{10}$; one reading only.

### To run it again

```bash
cargo run --release --bin unadams-pages -- 84 DIR STABLE_AND_DECIDED DIR/pages.csv
```

where `STABLE_AND_DECIDED` is the output of `unstable_input.py` followed by `programs/unadams/decided.csv`; `DIR` as in `programs/unadams/README.md`.

## 29. Longer differentials, wide places, and three orders (2026-12-31; ours, unrefereed)

On the pages of our programs, with the program of the sequences (`Late`); places are (sphere, stem, filtration), groups are (sphere, stem). Nothing below uses a value of Baer's, and none of it changes if only the groups of tables without `conclusion: atlas` are given.

**Six orders need no condition.** `exact_orders_stems_34_50` gives 22 orders "if no differential longer than $d_8$ occurs". For $(10,46)$, $(18,48)$, $(28,49)$, $(28,50)$, $(32,50)$ and $(33,50)$ the lower bound of `Late`, which holds against differentials of every length, is the size of the page. So the condition is dropped. $(18,48)$ and $(28,49)$ use nothing but the pages and the sequences; $(28,50)$, $(32,50)$ and $(33,50)$ use also the rule that keeps Whitehead products with the image of $J$ (`image_of_j_survives`, from the $K(1)$-local homotopy); $(10,46)$ uses two classes excluded from being hit by arguments of the same kind (`NOT_HIT`, `9_46_18` and `9_46_22`). For $(28,50)$, $(32,50)$ and $(33,50)$ this rule also excludes shorter differentials that the page leaves undecided, not only those longer than $d_8$.

**What the others rest on.** For the other sixteen the exact sequences leave a range, and `Late` names the differentials that would have to vanish:

| groups | open |
|---|---|
| $(12,38)$ | a $d_3$ on $(12,38,13)$, not a long one; the atlas argues it by a Whitehead product |
| $(14,45)$ | $d_r$ on $(14,46,5)$, $r\ge4$ |
| $(13..20,46)$, $(13..15,47)$, $(17..20,47)$ | a differential from stem 47, filtration 3 to 8, into the one class of filtration 18 or 22 of $(n,46)$ |

In the last row the targets are the tops of towers under $h_0$. §30 decides them; of this row only $(14,46)$ stays open, on a $d_4$ and not a long differential. Theorem 1.5 of Mahowald (Ann. of Math. 116 (1982), p. 68) has a second clause for stems like 46, but it concerns odd spheres only, and its proof reaches $S^{13}$ and $S^{15}$, not $S^{17}$ and $S^{19}$ (§18); we have not matched the classes it gives with those of the page. What would decide it: the order of the $v_1$-periodic group of $S^{13}$ to $S^{20}$ in stem 46, with the classes of the page matched to it.

**Places with more than 8 classes.** To stem + filtration 84 there are eight; all lie in stems above 51, so none bears on the groups of the atlas. The program still leaves them out.

**Three orders.** The narrowed table argues from Baer's orders; our pages give its three ranges without them: $(4,44)$ is $2^{13}$ or $2^{14}$, $(13,48)$ is $2^8$, and $(6,49)$ is $2^9$ or $2^{10}$ (this last with the rule on the image of $J$; without it, up to $2^{11}$). For $(6,49)$ one step more: of stem 50 only the class of $(6,50,6)$ can hit the two places $(6,49,8)$ and $(6,49,9)$ where something is undecided, and it supports $d_2$ or $d_3$. So exactly one of their classes dies, and **$\pi_{55}(S^6)$ has order $2^{10}$ at 2**. That $(6,50,6)$ dies is derived by the program with the Leibniz rule of §25; with naturality alone only the bound $2^{11}$ remains.

**A second reading** (another instance of Claude, asked to refute) refuted neither claim and named the arguments that four of the six orders use. A third (2026-12-31) checked those arguments and the step for $(6,49)$ by hand, given the pages, and confirmed all seven orders; the step for $(6,49)$ does not need the rule on the image of $J$. It did not check the pages themselves, nor the stable $d_3$ on $(67,9)$ of Lin, Wang and Xu.

**The case split of §26 without Baer's archive.** `unstable_case_split.py` also runs on the tables of our programs (computed; no second reading). It runs without a contradiction of its own and cuts 416 candidates in 56 cells to 190. Against the lists printed above: of 42 cells with a full list, 41 have the same list and $(19,50)$ a shorter one; none has a candidate that is not printed. The other 12 cells are compared in §28: nothing there is longer. An earlier version of this paragraph said that six of them have 4 candidates instead of 8; the comparison had read only the first four survivors of each and rounded the printed numbers.


## 30. The towers of stem 46 (2026-12-31; ours, unrefereed)

This decides the question that §29 left about the tops of the towers of $(n,46)$. At 2; places are (sphere, stem, filtration).

**The element.** $D\in\pi_{57}(S^{11})$ of the theorem of §15: of order 16, detected by $(11,46,18)$, with $2D$, $4D$, $8D$ detected by $(11,46,20)$, $(11,46,21)$, $(11,46,22)$, and with $v(D)$ a generator $a$ of $J_{46}(P^{10})=\mathbb{Z}/16$. Here $v$ is the map to the $J$-homology of $P^{n-1}$ on odd spheres, natural for $E^2$.

**Its values higher up.** $J_{46}(P^m)$ is the cokernel of $\psi^3-1$ on $KO_7(P^m)$; for $m=10,12,13,14,16,18,20$ this group is cyclic of order $2^4,2^5,2^6,2^7,2^8,2^8,2^9$, and the cokernel has order $2^4$ for $m=10$ and $2^5$ else (§§14, 15). The maps induced by the inclusions are injective on $KO_7$ for $m\le18$. So a generator of $KO_7(P^{10})$ goes to $2,8,16,16,32$ times a generator of $KO_7(P^m)$ for $m=12,14,16,18,20$, and
$$v(E^{n-11}D)\ \text{has order}\ 16,\ 4,\ 2,\ 2,\ 1\quad\text{for}\ n=13,15,17,19,21 .$$
The page says the same: $E$ kills the classes of $8D$, $4D$, $2D$ on the way, and that of $D$ on $S^{20}$. **Theorem 1.5 of Mahowald is not used**, only the map $v$; surjectivity is not needed for any sphere above $S^{11}$.

**Not hit.** A class is not hit if it detects an element that is not 0.

- *$S^{13}$.* Put $x=E^2D$. $v(8x)=8v(x)\neq0$, so $8x\neq0$; it has filtration $\ge22$, and $(13,46,22)$ is the only class there. So $(13,46,22)$ is not hit. For $(13,46,18)$: were it hit, $x$ would have filtration $\ge19$, hence $\ge20$. The elements of filtration $\ge20$ are the multiples of $y=E^2(2D)$: $y$ has filtration exactly 20, as $4y=E^2(8D)\neq0$ and nothing lies above 22, and $y$, $2y$, $4y$ are detected by 20, 21, 22. So $x$ would be a multiple of $2x$, hence 0. Its value is not.
- *$S^{15}$.* Put $x=E^4D$: $v(x)$ has order 4, so $2x\neq0$. Now $2x$ has filtration $\ge19$, and above 18 there is $(15,46,20)$ only: that class is not hit. Were $(15,46,18)$ hit, $x$ would have filtration $\ge20$, where $2\cdot$ anything is 0.
- *$S^{17}$, $S^{19}$.* $v(E^{n-11}D)\ne0$, the class has filtration $\ge18$, and nothing lies above 18: so $(17,46,18)$ and $(19,46,18)$ are not hit.
- *$S^{18}$.* $E$ of $E^7D$ has the value of $E^8D$, so $E^7D\ne0$, and $(18,46,18)$ is not hit.

**What follows.** With these seven places in `NOT_HIT` of `unstable_propagation.py` the exact sequences give the orders of $(13,46)$, $(15,46)$, $(17,46)$, $(18,46)$, $(19,46)$, $(20,46)$, $(13,47)$, $(15,47)$, $(17,47)$, $(18,47)$, $(19,47)$ and $(20,47)$ as lower and upper bound, the values of `exact_orders_stems_34_50`. So the condition "no differential longer than $d_8$" falls for these 12 orders. Four are left, taken up at the end of this section.

*A second reading* (another instance of Claude, asked to refute) refuted none of the seven; it computed the groups $KO_7(P^m)$ and $J_{46}(P^m)$ again and checked the classes on the page. It did not check that $v$ commutes with $E$ and $H$ (§§13, 14), the page itself, or the orders that follow.

*Weak points.* $D$ and its value come from §15, proved there on Baer's page and transferred by §28. The groups $KO_7(P^m)$ and the injectivity are a computation with the cofibre sequences of one cell at a time.

### The twelve orders a second time, by hand (ours, unrefereed)

Another instance of Claude derived the twelve orders from the page, the maps $E$, $H$, $P$, $h_0$ and the EHP sequences, without the program of the sequences and without seeing the table. It found ten as in the table. For $(17,46)$ and $(17,47)$ it left a range, because of one $d_5$ from $(17,47,3)$ onto the class of $(17,46,8)$ that $E$ kills. That closes as follows. The class $P(\theta_4)\in\pi_{63}(S^{17})$ is detected by $(17,46,4)$ and is not zero, as the page of $(17,47)$ has nothing in filtration $\le2$. The stable stem 29 has no 2-part, so $E\colon\pi_{63}(S^{17})\to\pi_{64}(S^{18})$ is onto, with the kernel generated by $P(\theta_4)$. The same computation gives $\pi_{64}(S^{18})$ the order $2^{12}$ without any use of the $d_5$. So $\pi_{63}(S^{17})$ has order $2^{13}$, which is the size of its page: the $d_5$ vanishes, and $(17,47)$ has order $2^{17}$. **All twelve agree.**

It also checked what this section takes from $v$: that it is a homomorphism and commutes with $E^2$ between odd spheres; the case of $S^{18}$ needs no $v$ there. That the maps $\Omega^nS^n\to QP^{n-1}$ commute with $E$, $H$ and $P$, as §§13 to 15 use them, rests on what Mahowald (p. 65) quotes from Snaith and Kuhn, whose papers were not read.

### The four orders left (ours, unrefereed)

**$S^{14}$.** The map $v$ exists on every sphere: the maps $\Omega^nS^n\to QP^{n-1}$ of Snaith are compatible with suspension (quoted by Mahowald, p. 65), so $v\colon\pi_{n+s}(S^n)\to J_s(P^{n-1})$ is natural for $E$, also for $n$ even. Put $x=E^3D\in\pi_{60}(S^{14})$, so $v(x)$ is the image of $2g$, $g$ a generator of $J_{46}(P^{12})=\mathbb{Z}/32$. In the exact sequence $J_{47}(S^{13})\to J_{46}(P^{12})\to J_{46}(P^{13})$ the first group is $J_{34}(S^0)=\mathbb{Z}/2$. So the image of $g$ in $J_{46}(P^{13})$ has order at least 16, and $v(4x)\neq0$. Hence $4x\neq0$. It has filtration $\ge21$, as $4D$ has, and above 21 the page of $(14,46)$ is empty: **$(14,46,21)$ is not hit.** Then $x$ has order 8, and $(14,46,18)$ and $(14,46,20)$ are not hit either: the elements of filtration $\ge19$ are the multiples of $2x$.

With $(14,46,21)$ in `NOT_HIT` the exact sequences give $\pi_{61}(S^{14})$, the group $(14,47)$, the order $2^{19}$. **Its condition falls.**

**$(12,38)$.** No differential longer than $d_8$ is possible here: the program leaves one open, a $d_3$ from $x=(12,38,13)$ into $(12,37,16)$. **It vanishes.** Suppose not. Then $d_3x=E(z)$ for the class $z=(11,37,16)$, a permanent cycle. So $E[z]=0$, as $(12,37)$ has nothing above filtration 16, and $[z]=P(w)$ with $w\in\pi_{50}(S^{23})$. That group is $\mathbb{Z}/8\oplus\mathbb{Z}/2$: its elements are $aH(\tilde x)+kE^3\gamma_0$, where $\tilde x$ is detected by $(12,38,4)$ and $\gamma_0\in\pi_{47}(S^{20})$ by $(20,27,13)$. Now $PH(\tilde x)=0$, and $H(P(E^3\gamma_0))=H([\iota_{11},\iota_{11}]\circ E\gamma_0)=H[\iota_{11},\iota_{11}]\circ E\gamma_0=0$, because 11 is odd (Toda, Propositions 2.2 and 2.7). So $H(P(w))=0$. But $H(z)$ is detected by $(21,27,15)$, which is not hit. ∎ So the order $2^{13}$ stands and needs no condition. The reason recorded for it before, $[\iota_{11},\zeta_{27}]=0$ with one class only that can carry $\zeta_{27}$, is not enough: $H$ can raise the filtration, and the pattern of §17 does not apply to this product, the class $(11,37,16)$ having no products by $h_0$, $\eta$ or $\nu$. A reader found this gap and gave the argument above; a second reader, asked to refute it, could not.

**$(14,45)$ and $(14,46)$** stay conditional, on a short differential and not a long one: $d_4$ from $(14,46,5)$ to the class of $(14,45,9)$ that $E$ kills, which our pages leave open. The orders $2^6$ and $2^{13}$ hold if it vanishes, and are one less each if it does not. Write $x$ for the source and $\alpha\in\pi_{60}(S^{27})$ for an element detected by $H(x)$, the class $(27,33,4)$. The question is whether the Whitehead product $P(\alpha)\in\pi_{58}(S^{13})$ vanishes, and we found no argument either way. $E(x)$ is a permanent cycle, so naturality for $E$ says only that the target lies in the kernel of $E$, and it does.

*A second reading* (another instance of Claude, asked to refute) refuted neither the argument for $S^{14}$ nor the orders that follow from it.

## 31. Orders in the stems 51 to 56 (2027-01-01; ours, unrefereed)

**The tables.** `unadams 90 --compositions --moore` (16 threads: 26 minutes, 12 GB at most), then `unstable_input.py 90` with the data of Lin, Wang and Xu, then `unadams-pages 90` on its output and `programs/unadams/decided.csv` (one thread: 16 minutes, 3 GB; no two rules contradict each other; 16 places are too wide and count as unknown). So: $E_2$ with $E$, $H$, $P$, compositions and the map to $S/2$, and $d_2$ to $d_8$, for all spheres to stem + filtration 90.

**Checks of the tables.** Up to 84 they are line for line those of a run to 86; up to 76 those of an earlier run. In 736 places of the stable range the dimension of $E_2$ is that of the basis of Lin, Wang and Xu. Against Baer to 76: $E$, $E^k$, $P$ and $HP$ agree everywhere; dimensions and $H$ differ in the 600 places of $S^1$ explained in §21; in $d_2$ to $d_8$ no rank that both decide is different. Every class of the run to 86 in that range has the same or a sharper state at 90, except what is said of permanence beyond $d_8$ at some spheres at the edge of the run to 86, which nothing below uses.

**The orders.** `scripts/stems/unstable_further.py` runs the bounds `Late` of §22 and later (every length of differential, the exact sequences, the images of $J$), written for the stems to 50, up to stem 56 (the run takes in stems 57 and 58 too, for what maps into them). Of the atlas it is given only stable groups. The result is `proofs/unstable-orders-51-56.csv`: for $2\le n\le s+2$, the groups with a $\mathbb{Z}$ left out, $\log_2$ of the order of the 2-primary part, as a lower and an upper bound.

| stem | 51 | 52 | 53 | 54 | 55 | 56 | together |
|---|---|---|---|---|---|---|---|
| groups | 51 | 53 | 53 | 55 | 55 | 57 | 324 |
| exact order | 38 | 33 | 37 | 39 | 43 | 36 | 226 |
| a range | 13 | 20 | 16 | 16 | 12 | 21 | 98 |

Entered in the atlas: table `unstable_orders_stems_51_56`, the 205 groups that it had nothing on. Left out of the table besides the 114 of the atlas: $\pi_{53}(S^2)$, which is $\pi_{53}(S^3)$, the atlas's in stem 50; and $S^2$ in stems 52, 53 and $S^3$ in stems 51, 52, for which Curtis and Mahowald, *The unstable Adams spectral sequence for $S^3$* (Contemp. Math. 96, 1989), may print the values. We have not seen that paper.

No range is wider than $2^{8}$. **Against the atlas:** no 2-primary group and no bound on an order in any table, in any stem to 56, lies outside (114 of the 324 groups are in the atlas, many by the metastable method of §9, which shares nothing with these pages but the stable input).

**The tables are high enough.** $d_r$ on a class of stem $s$ and filtration $f$ has its target in stem $s-1$ and filtration $f+r$, and what hits it comes from stem $s+1$ in a lower filtration. The tables hold $E_2$ in stem $s$ up to filtration $90-s$. Let $F(s)$ be the highest filtration of a class of stem $s$ that they show, over all spheres, the towers under $h_0$ on the even spheres $S^{s+1}$ left out. *There is no class above these filtrations in the stems 1 to 58.* Proof, by induction on $s$. Let $x$ be a class of $E_2(S^n)$, stem $s$, filtration $f>90-s$, not in such a tower. In the stable range $\mathrm{Ext}^{f,t}_A=0$ for $0<t-f<2f-\varepsilon$, $\varepsilon\le3$ (Adams; Ravenel, Theorem 3.4.5 (a)), and here $f>(s+3)/2$. So $x$ is 0 on some sphere further up: at some $m\ge n$ it is $\ne0$ on $S^m$ and 0 on $S^{m+1}$. By the exact sequence of $0\to\Lambda(m)\to\Lambda(m+1)\to\Lambda(2m+1)\to0$ it is $P(y)$, with $y$ on $S^{2m+1}$ of filtration $f-2$ and stem $s+1-m$. For $m=1$ it lies on $S^1$, which has nothing in a positive stem. For $2\le m\le s$, $y$ has a stem from 1 to $s-1$, in which no odd sphere carries a tower, so $f-2\le F(s+1-m)$ by induction; but $F(j)+2\le31$ for $j<58$ and $90-s\ge32$. For $m=s+1$, $y=h_0^{f-2}\iota_{2m+1}$. If $m$ is even, $P(y)$ is in the tower of $S^m$, left out. If $m$ is odd, $P(h_0^{j})=P(h_0^{j_0})\circ h_0^{j-j_0}$, and $P(h_0\iota_{2m+1})=0$: in `P.csv`, for odd $m$, only $P(\iota_{2m+1})$ is not 0. In the case of even $m$, $H(P(h_0^j\iota))\ne0$, so such a class is no suspension and $n=m$: it is in the tower left out already. ∎ The numbers, from `pages.csv` of the run to 90: $F(55)=28$, $F(56)=28$, $F(57)=29$, $F(58)=30$. So the stems 51 to 58, which the run of `Late` takes in, need nothing outside the tables, given the tables. The argument is for the spheres; the tables of $S/2$, which one rule uses as the target of a map, are not covered by it.

**A fault found and mended** (a second reader, another instance of Claude, 2027-01-01). The rule that excludes $d(a)=b$ by a map $F$ takes $F(a)=0$ when no map is built for $a$. $F(a)$ lies in the stem above that of $F(b)$, and the guard for the edge of the range tested the lower one, so at the last stem a map that was never built counted as 0. Run to 56 this made three bounds too narrow, at $(13,52)$, $(7,54)$ and $(8,54)$. The guard is mended; the table above is from the mended program. For the stems to 50 one lower bound changes, $(12,50)$ from $2^{19}$ to $2^{18}$ on the tables to 90, where the atlas has the wider $2^{14}$ to $2^{23}$; no group changes. The reader found no other fault in the constants written for the stems to 50, nor in the range. The checks by the exact sequences are not independent of the program, which enforces them; the reader did not check the differentials $d_2$ to $d_8$, and did not check by hand the rule on images of $J$ at the new places.

**A second fresh reader** (another instance of Claude, 2027-01-02), asked to refute the table after the fix, did not. It got the 324 rows again from the cached tables; tried about 766,000 instances of the Leibniz rule with product stems 50 to 57 (three misses, all one deduction the program does not make, none a false one); compared about 11,200 ranks of $d_r$ with Baer in the stems 50 to 58 (no difference; Baer uses the same rules); found the EHP sequence of $E_2$ exact wherever it looked in stems 45 to 59; and checked that no upper bound exceeds the size of the page and that the intervals fit one another in a linear program on the 2-local EHP sequences. Found: (a) $\pi_{64}(S^{10})$, given as $2^{14}$ to $2^{21}$, is at most $2^{20}$: a $d_3$ on $(10,54,18)$ follows from $d_4$ of a composite $x\circ Ey'$ that the program does not use. The wider bound stays. (b) The bounds depend on where the run is cut: up to stem 56 or 57 they are wider than those of the run to 58 given here, up to 59 six are narrower (not checked, not used), and up to 60 the program reports a contradiction, as it must: stem 60 is not whole in the tables. `Late` has no guard against an incomplete last stem; for the stems used here the proof above is that guard. **Not checked by either reader:** the lower bounds independently (they rest on `Late` excluding $d_9$ and longer), that $d_r$ commutes with $H$ and $P$ as assumed, the program that computes $E_2$, most of `Late` outside the rules on naturality and on images of $J$, and any one chain of $d_2$ to $d_8$ by hand.

**Open.** In the 98 ranges: differentials among $d_2$ to $d_8$ that the rules do not decide, and any $d_9$ and later that `Late` does not exclude. Not read: the places of the rules of §§22 to 30 that were argued for stems to 50 and apply at none of the new places; whether a hand-decided differential of the kind of §28 would narrow the new ranges. Nothing here is compared with another computation above stem 50 except through the atlas's 114 groups.

