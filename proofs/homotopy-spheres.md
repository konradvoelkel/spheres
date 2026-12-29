# The groups of homotopy spheres from the stable stems

**What is claimed.** For $1\leq n\leq126$ the table on `/groups-of-homotopy-spheres/`: the group $\Theta_n$ of homotopy $n$-spheres up to h-cobordism wherever the atlas has the stem $\pi^s_n$, and otherwise its parts at single primes with bounds for the order at the others.
The theorems below are cited; the combination, and every row that rests on a stem concluded by the atlas, is ours and refereed by nobody. The program is `scripts/atlas/homotopy_spheres.py`.

## 1. Cited facts

- **(E)** For $n\geq5$ and $n\not\equiv2$ mod 4 the sequence $0\to bP_{n+1}\to\Theta_n\to\pi^s_n/\operatorname{im}J\to0$ is exact. For $n\equiv2$ mod 4 the sequence $0\to bP_{n+1}\to\Theta_n\to\pi^s_n/\operatorname{im}J\xrightarrow{\Phi}\mathbb{Z}/2\to bP_n\to0$ is, with the Kervaire invariant $\Phi$. (Kervaire–Milnor; Isaksen–Wang–Xu 2023, Theorem 1.5, pp. 9–10.)
- **(O)** For $n\geq5$ the group $bP_{n+1}$ is cyclic: trivial for even $n$, of order 1 or 2 for $n=4k+1$, and of order $b_k=2^{2k-2}(2^{2k-1}-1)\cdot\operatorname{num}(8\zeta(1-2k))$ for $n=4k-1$ (same place). As $\zeta(1-2k)=-B_{2k}/2k$, the last factor is the numerator of $4B_{2k}/k$.
- **(K)** $\Phi\neq0$ in the dimensions 2, 6, 14, 30, 62 and 126 and in no other. (Browder; Mahowald–Tangora for 30; Barratt–Jones–Mahowald for 62; Hill–Hopkins–Ravenel; Lin–Wang–Xu 2024 for 126, a preprint whose proofs we did not check.)
- **(S)** $bP_{n+1}$ is a direct summand of $\Theta_n$ for $n=4m-1$, and for $n=4m+1$ if $4m+2\neq2^j-2$ (Brumfiel 1970, p. 217, with Theorem 1.1 there; the first case is Theorem 1.3 of Brumfiel 1968).
- **(J)** The image of J in degree $n>0$ is cyclic, of order the denominator of $B_{2s}/4s$ for $n=4s-1$, of order 2 for $n\equiv0,1$ mod 8, else trivial, and it is a direct summand of $\pi^s_n$ (Adams, Quillen; in the atlas the families of the image of J).
- **(4)** $\Theta_n=0$ for $n\leq4$: $n=1,2$ are classical, $n=4$ is in the table of Kervaire–Milnor (p. 504), and $n=3$ follows from the Poincaré conjecture (they say so there).

## 2. The steps

1. *The orders of $bP_{n+1}$.* By (E), $bP_n$ is the cokernel of $\Phi$ for $n\equiv2$ mod 4. So $bP_{n+1}$ with $n=4k+1$ is trivial if $n+1$ is in the list (K), and else has order 2.
2. *No extension problem.* By (S) the subgroup splits off except perhaps for $n=2^j-3$. There $n+1\in\{6,14,30,62,126\}$ in our range, and $bP_{n+1}=0$ by step 1. So $\Theta_n\cong bP_{n+1}\oplus\Theta_n/bP_{n+1}$ for all $5\leq n\leq126$.
3. *The cokernel of J.* By (J) it is the stem without one cyclic summand at each prime. If $A\cong C\oplus D$ with $C$ cyclic and $A$ finite, then $D$ is determined up to isomorphism (Krull–Remak–Schmidt). So the program takes one summand $\mathbb{Z}/p^j$ away, and it stops if there is none.
   The elements $\mu_{8k+1}$ and $\eta\mu_{8k+1}$ are not in the image of J and stay.
4. *The kernel of $\Phi$* has index 2 in the dimensions of (K). The 2-primary part of the stem modulo J is $(\mathbb{Z}/2)^r$ in the dimensions 6, 14, 30 and 62, and every subgroup of index 2 of it is $(\mathbb{Z}/2)^{r-1}$. The program gives no group if the part has another shape. In dimension 126 only the order is bounded, and both ends go down by 1.
5. *Stems that are not known* ($n=95$, 98 to 100, 103, 104, 106, 107 and 111 to 126). $\Theta_n/bP_{n+1}$ is the sum of its $p$-parts, and steps 3 and 4 hold for each. At 2 the order lies in the range of `data/ext/stem-ranges-lwx-2.json` (`stem-bounds.md` §6), narrowed by an entry of the atlas where there is one.
   At 3 and 5 the values and bounds are those of the atlas. In stem 116 at 5, where it has none, and at the primes 7 to 23 the tables of the Adams–Novikov spectral sequence (`odd-primes.md`) leave no class outside the image of J in these stems; the program stops if one of them does and no value is there.
   For $p\geq29$ the first element outside the image of J is $\beta_1$ in stem $2p(p-1)-2\geq1622$.
   If at most one factor $p$ is left, the group is $\mathbb{Z}/p$ or 0.

A second reader, another instance of Claude (2026-12-29), computed the rows from 5 to 126 with a program of its own before reading this note: the same orders and groups. What it found wrong was in the wording and is corrected.

## 3. Compared with print

`tests/test_homotopy_spheres.py` has the tables typed in from the page images.

| Table | Range | Result |
|---|---|---|
| Isaksen–Wang–Xu 2023, Table 1, last column (pp. 5–7) | $n\leq90$, $n\neq4$ | equal, or one of the printed alternatives (82, 84, 85, 86, 90), except in 70 and 71, where our group has half the order: erratum `iwx_2023_stems_70_71` |
| Kervaire–Milnor 1963, orders (p. 504) | $n\leq18$ | equal ($n=3$ has a question mark there) |
| Kervaire–Milnor 1963, orders of $bP_{n+1}$ (p. 512) | odd $n$ from 5 to 19 | equal but for $n=19$: erratum `kervaire_milnor_1963_order_bp_20` |
| OEIS A001676 | $n\leq83$ | equal but for 70 and 71, where it has twice our order |
| the problem `smooth_structures_on_spheres` | $\Theta_n=0$ | the same dimensions |

OEIS and our stems both use Isaksen–Wang–Xu, so these are checks of the program and not independent proofs.

## 4. What it rests on

- $n=125$ and $126$ rest on the existence of $\theta_6$. Without it $bP_{126}$ would be $\mathbb{Z}/2$, (S) would leave the splitting for $n=125$ open, and $\Theta_{126}$ would be all of the stem modulo J.
- The stems 70, 71, 84 to 86 and those from 90 on, with the ranges, use the data set of Lin, Wang and Xu.
- The rows marked * rest on stems that the atlas concluded, or on our ranges at 2. If such a stem changes, the table changes with the next build.
- The proofs of (S) were not read, only the statements.
