# Unstable groups from the unstable Adams spectral sequence

> **State:** a plan (2026-12-26). Konrad asked for a prototype of the unstable Adams spectral sequence at 2 for every sphere. Reading showed that the first half of it exists in print, so the plan starts from there. Stages 1 and 2 are done (§7) and the groups they force are in the atlas; whether to go on is open.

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

**Two more within reach,** remarked by the second reader, not worked out: $(15,43)$ is $\mathbb{Z}/8\oplus\mathbb{Z}/2$ or $\mathbb{Z}/16$, and its class of filtration 21 maps to a generator of the stable $\mathbb{Z}/8$; $(3,45)$, the same group as $(2,46)$, is $\mathbb{Z}/4\oplus\mathbb{Z}/2$ or $\mathbb{Z}/8$, and 4 kills the 2-primary part of $\pi_i(S^3)$, $i>3$. In both a longer differential is still to be excluded.

**A taste of stage 3.** The splittings of $\pi_i(S^2)$, $\pi_i(S^4)$ and $\pi_i(S^8)$, tried on all lists, contradict none and settle one more cell, $(2,34)$: it is $\pi_{36}(S^3)$, whose 2-primary part $(\mathbb{Z}/2)^3$ the atlas has. The atlas does not carry it to $S^2$ by itself.

**So,** by the rule of §4: few groups are forced, and the cheapest part of stage 3 adds little. The other tools of stage 3 (James's sequence, the stable group, exponents) were not tried.

## 9. Beyond stem 50: the metastable range (2026-12-27)

Section 8 is the comparison of spheres (on its own branch until it is merged).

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

