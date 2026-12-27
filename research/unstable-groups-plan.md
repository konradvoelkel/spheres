# Unstable groups from the unstable Adams spectral sequence

> **State:** a plan (2026-12-26). Konrad asked for a prototype of the unstable Adams spectral sequence at 2 for every sphere. Reading showed that the first half of it exists in print, so the plan starts from there. Stages 1 and 2 are done (§7) and the groups they force are in the atlas. Stage 3 is built (§8); its groups are not entered yet.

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

**So,** by the rule of §4: few groups are forced, and the cheapest part of stage 3 adds little. Stage 3 with all maps does much more: §8.

## 8. Results of stage 3 (2026-12-27)

`scripts/stems/unstable_neighbours.py`, with `unstable_pages.py` and `unstable_structures.py`. Nothing of this section is in the atlas by itself; which cells enter is decided apart.

**The method.** For a cell take all abelian 2-groups with a filtration whose quotients are the last page, with $2x=h_0x$ up to filtration $\ge f+2$, up to isomorphisms that are the identity on the page. A map between two cells is a homomorphism that shifts the filtration and has the published map as leading term. A group is struck out if a neighbour has no group left that admits such a homomorphism; repeat until nothing changes. The maps, with their shift:

| Map | Shift | Condition |
|---|---|---|
| $E$ | 0 | |
| $H$, to $S^{2n-1}$ | $-1$ | |
| $P$, from $S^{2n+1}$ | $+2$ | |
| $\alpha\mapsto\alpha\circ\beta$ | filtration of $\beta$ | $\beta$ a suspension, $1\le t\le17$, $t\le n+s-2$; if $2^k\beta=0$, then $2^k$ kills the map |
| $\beta\mapsto\alpha\circ\beta$ | filtration of $\alpha$ | $\beta$ of any stem $t\le50-s$; that $2^k\alpha=0$ kills the map is used only for $t\le n+s-2$ |

Whether a homomorphism exists is a linear problem in a finite group; `tests/test_unstable_structures.py` compares the solver with brute force.

**What is left out.** Cells with an open differential; places where the rank of a differential is published but not its kernel (`linear_part` in the proof chains), and what later differentials make of them; 220 cells up to stem 51 where a $d_r$, $r\ge9$, is not excluded. It counts as excluded if the known order equals that of the page, if the target is detected in a place that is not hit, or if the source is spanned by images and products of permanent cycles.

**What came out.** Input: 608 known groups, all of the stems $\le32$ that could be used, the stable ones, and some metastable ones.

- One group is left in 225 cells of the stems 33 to 50 that were not input; the atlas did not have 199 of them when the run was made, 55 of these outside the metastable range.
- Blind, with only the stable groups put in: no known group is struck out. Of the unstable cells it lists, the true group is the only one left in 372 of 436 in the stems $\le32$ and in 86 of 115 above. The *orders* of the known groups were still used against late differentials. This run and the next line were made with an earlier, stricter rule for uncertain kernels.
- 192 of the 220 groups that rule gives come out in the blind run as well.
- A second program, by another instance of Claude that did not see the results, with $E$, $H$, $P$, $\eta$, $\nu$, $\sigma$ only, settles 224 cells. 197 are among the 225, with the same group each time; no conflict elsewhere.
- The splittings of $\pi_i(S^2)$, $\pi_i(S^4)$, $\pi_i(S^8)$ contradict nothing in 114 places.

**What this does not test.** All of it rests on one data set, that of an unrefereed preprint: the last page, the maps and the compositions. Agreement of programs tests the programs and the argument, not the data. The rules were read once by a further instance of Claude, on paper.
