# Unstable groups from the unstable Adams spectral sequence

> **State:** a plan (2026-12-26). Konrad asked for a prototype of the unstable Adams spectral sequence at 2 for every sphere. Reading showed that the first half of it exists in print, so the plan starts from there. Only the test of §3 was run.

## 1. What exists

Baer, *Automated proofs of unstable Adams differentials*, arXiv 2609.23984v1 (read for this note: §§1 and 2 and the start of §3; the tables were read before, `docs/VERIFICATION.md`), with code and data under Apache 2.0 (Zenodo 22820890, `jfbaer/adams-ehp`; only its README and file list were looked at):

- The $E_2$ page $H^{s,f}\Lambda(n)$ of all spheres for $s+f\le76$, with the algebraic maps $E$, $H$, $P$, all compositions, and a map to $\operatorname{Ext}$ of $S/2$. Dimensions alone to $s+f<90$, not in the released data.
- Differentials $d_2$ to $d_8$, from the stable ones of the sphere and of $S/2$ by naturality and the unstable Leibniz rule, with proof chains.
- From these, the **orders** of the 2-primary groups for stems $\le50$, exactly or between two bounds. The atlas has them (`baer_orders_stems_33_50`, SPEC §2.3.2).
- Announced (§1.4 there): joint work with Balderrama, Belmont and Isaksen on all metastable groups whose stabilizations lie in the stems 0 to 66.

So a program of our own for $E_2$ would repeat known work. What the paper does not give is the **groups**, and it leaves some orders open.

**Not over ℂ.** Balderrama, Culver and Quigley (arXiv 2112.07479v5, §1.3.3) say that a motivic unstable Adams spectral sequence is much more delicate. We found no such spectral sequence in two web searches; that is no proof that there is none.

## 2. What is open in the atlas

Cells of `baer_orders_stems_33_50`, counted 2026-12-26. Metastable means $s\le3n-4$.

| | cells | order known, group not | one factor 2 open | more open |
|---|---|---|---|---|
| unstable, $s>3n-4$ ($n\le17$) | 229 | **122** | 62 | 45 |
| metastable | 401 | 292 | 75 | 34 |

The unstable part is the aim: the announced work does not cover it.

## 3. The test that was run

A Curtis algorithm in 60 lines of Python (conventions of (2.1) in Baer), all spheres at once: a class has a leading monomial $\lambda_I$, is born on $S^{i_1+1}$ and dies on a later sphere or never.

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
- **Trust.** The differentials are from an unrefereed preprint with machine proofs. A group from this plan rests on them and must say so (`proofs_unchecked`).

## 6. Not planned

$E_2$ beyond $s+f=76$ (the cycles to 90 take more than 50 GB, §1.1 there), odd primes, and a page with charts of our own (the paper has interactive ones; link to them).
