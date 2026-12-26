# The stems 23 to 30 over ℂ, completed at 2

**Status.** The step from the published tables to the groups, the generators and the equations is ours, and nobody has refereed it. Two Claude readings: the first wrote the argument, the second computed the groups of all weights before it opened the argument,
and agreed with all 19 cells, all generators and the four equations; it also corrected steps 3 and 6 and proposed the shorter proofs in 5, 14, 16 and 18.

Entries: `c_motivic_stems_23_to_30_high_weights` (19 cells with $w>\frac12s+1$), `c_motivic_elements_21_to_30`, and the relations `c_motivic_product_tau_times_h1h3g`, `c_motivic_product_eta_times_eta_2_bar_kappa`, `c_motivic_product_nu_times_nu_bar_sigma`,
`c_motivic_product_nu_times_nu_2_bar_kappa`. The program is `scripts/tables/ext_motivic_c_adams.py`; the page is `/ext/motivic-c/`.

$\pi_{s,w}$ is the homotopy of the 2-completed motivic sphere over $\mathbb{C}$, degrees of classes are (stem, filtration, weight), and $\{b\}$ is the set of elements that the class $b$ detects. $\tau$ has stem 0 and weight $-1$.

**Sources**, read on the rendered pages.
- IWX: Isaksen–Wang–Xu, arXiv 2001.04511v3. Tables 1, 4, 6, 7, 8, 9, 14, 15, 17, 18, 21; Theorems 5.1, 5.7, 5.37, 5.58, 5.68, 7.4, 7.14.
- I: Isaksen, *Stable stems*, arXiv 1407.8418v2. Tables 1, 8, 20, 21, 25, 27, 29, 31; Definition 4.1.2; Propositions 4.1.8, 4.1.14, 4.1.19, 4.1.24; Lemmas 4.2.16, 4.2.17, 4.2.83.
- GI: Gheorghe–Isaksen, arXiv v1, Theorem 4.5: for $s>0$, $w\leq\frac12s+1$, realization $\pi_{s,w}\to\pi_s$ is an isomorphism onto the 2-completed classical stem.

IWX and I agree in the differentials and hidden extensions to stem 30. IWX call $\Delta h_2^2$ what I calls $r$, and take $\rho_{23}$ detected by $h_0^2i+\tau Ph_1d_0$ instead of $h_0^2i$.

## The last page

1. **$d_2$.** $E_2$ is our table of Ext. The values on the generators are in Table 4 of IWX, which is complete (Theorem 5.1). On the products $h_3^2$, $c_0d_0$, $h_4c_0$, $c_0e_0$, $d_0^2$, $h_4^2$, $Pc_0d_0$, $d_0e_0$ the Leibniz rule gives them. The rest follows
   by $\tau,h_0,h_1,h_2$. The program stops if a class is left over or two values contradict each other.
2. **$d_3$.** Table 6 of IWX; $d_3=0$ on the generators not listed (Theorem 5.7). Such a zero is needed, and not forced by the degrees, for three classes only: $h_1h_4$, $h_2h_4$, $h_4c_0$. They detect $\eta_4$, $\nu_4$, $\sigma\eta_4$ (I, Lemma 4.2.83 for the last), so they are permanent.
3. **$d_4$ and later.** Table 7 of IWX with Theorem 5.37. The first $d_5$ is in stem 56 (Table 8, Theorem 5.58), the first $d_r$ with $r\geq6$ in stem 68 (Table 9, Theorem 5.68). So $E_5=E_\infty$ to stem 30. The differentials from stem 31 are included.
4. One class stays in some of its weights only: $h_1d_0^2$ in weight 17, since $d_3(\Delta h_2^2)=\tau h_1d_0^2$.

The number of classes in a degree is now known, and with it the order of the group. In each degree $w>\frac12s+1$ the table of generators names one element for each class, up to multiples by 2 in stem 23.

## The groups in the 19 degrees

5. **The 17 degrees outside stem 23.** Each generator named has order 2, so the group is a sum of $\mathbb{Z}/2$, one for each class. If there is one class, the group has order 2. Else the generators are products with $\eta$, $\nu^2$ or $\kappa$, and $2\eta=0$, $2\nu^2=0$, $2\kappa=0$
   (the last two by GI, as $(6,4)$ and $(14,8)$ are in its range). The one exception is $\{h_1h_3g\}$ in $(28,17)$, see step 13.
   No statement about hidden extensions by 2 is used here.
6. **Hidden extensions by 2.** To stem 30 they are $h_0h_2g\to h_1c_0d_0$ in $(23,14)$ and $\tau h_0h_2g\to Ph_1d_0$ in $(23,13)$, and the multiples of the second by $\tau$ (IWX, Table 15; I, Table 27). There are no others: I, Proposition 4.1.14 (possible exceptions from stem 51 on), and IWX, Theorem 7.14 with Table 17
   (the undecided ones start in stem 59). Steps 5, 7 and 8 use only that the two exist. The program uses the completeness, in all weights, with this lemma: *if $h_0b=0$ on $E_\infty$ and no extension by 2 is hidden on $b$, some $\beta\in\{b\}$ has $2\beta=0$.*
   Proof: let $2\beta\neq0$ be detected by $c$. Conditions 1 and 2 of I, Definition 4.1.2 hold for $(b,c)$, so 3 fails: there is $\beta'$ of higher filtration than $b$ with $2\beta'\in\{c\}$. Then $\beta-\beta'\in\{b\}$, and $2(\beta-\beta')$ has higher filtration than $c$. The groups are finite, so this ends.
7. **$(23,14)$.** The classes are $h_2g$, $h_0h_2g$, $h_1c_0d_0$, so the order is 8. For $x\in\{h_2g\}$, $2x\in\{h_0h_2g\}$. Some element of $\{h_0h_2g\}$ has its double in $\{h_1c_0d_0\}$; it differs from $2x$ by an element of the subgroup of order 2 at the top, which 2 kills. So $4x\neq0$ and the group is $\mathbb{Z}/8$.
8. **$(23,13)$.** The classes are $h_4c_0$, $\tau h_2g$, $\tau h_0h_2g$, $Ph_1d_0$, so the order is 16. As in step 7, $\tau x$ has order 8. $\sigma\eta_4$ is detected by $h_4c_0$ and has order 2, since $2\eta_4=0$ (GI, degree $(16,9)$). It is no multiple of $\tau x$, whose filtrations are higher. So the group is $\mathbb{Z}/8\oplus\mathbb{Z}/2$.

| Degree | Group | Generators | | Degree | Group | Generators |
|---|---|---|---|---|---|---|
| (23,14) | ℤ/8 | $\{h_2g\}$ | | (27,15) | ℤ/2 | $\eta^2\mu_{25}$ |
| (23,13) | ℤ/8 ⊕ ℤ/2 | $\nu\bar\kappa$, $\sigma\eta_4$ | | (28,17) | (ℤ/2)² | $\{h_1h_3g\}$, $\eta^5\rho_{23}$ |
| (24,14) | ℤ/2 | $\eta\sigma\eta_4$ | | (28,16) | (ℤ/2)² | $\kappa^2$, $\eta^3\mu_{25}$ |
| (25,15) | ℤ/2 | $\eta^2\sigma\eta_4$ | | (29,18) | (ℤ/2)² | $\nu^2\{h_2g\}$, $\eta^6\rho_{23}$ |
| (25,14) | ℤ/2 | $\eta^2\rho_{23}$ | | (29,17) | (ℤ/2)² | $\eta\kappa^2$, $\eta^4\mu_{25}$ |
| (26,16) | ℤ/2 | $\nu\{h_2g\}$ | | (30,18) | ℤ/2 | $\eta^5\mu_{25}$ |
| (26,15) | (ℤ/2)² | $\nu^2\bar\kappa$, $\eta^3\rho_{23}$ | | (24,15), (25,16), (27,17), (29,16), (30,17) | 0 | |
| (27,16) | ℤ/2 | $\eta^4\rho_{23}$ | | | | |

## The generators

9. The groups in the other weights $w>\frac12s+1$ contain only multiples of $1$, $\varepsilon$, $\mu_9$, $\rho_{15}$, $\mu_{17}$, $\rho_{23}$, $\mu_{25}$ by powers of $\eta$, and their multiples by $\tau$.
10. For $w\leq\frac12s+1$, $s>0$, the classical generators give the basis (GI). An element there is 0 if it realizes to 0.
11. **$x=\{h_2g\}$** is the element with $\tau x=\nu\bar\kappa$. Both are in $\{\tau h_2g\}$, and the elements of higher filtration in $(23,13)$ are the multiples of $2\tau x$; so an odd multiple of $x$ does it. It is unique, as $\tau$ is injective on $(23,14)$: $\tau x$ has order 8.
12. $\eta^k\rho_{23}$ and $\eta^k\mu_{25}$ are not 0 as far as the last page goes, stem 30 ($k\leq7$ and $k\leq5$). So if a degree has an element that is 0 or one of these, and a power of $\eta$ within the range kills it, it is 0.
13. **$y=\{h_1h_3g\}$.** The elements of $\{h_1h_3g\}$ are $y$ and $y+\eta^5\rho_{23}$, and $\eta^2y$ is 0 or $\eta^7\rho_{23}$; so exactly one of the two has $\eta^2y=0$, and this is the one meant. $2y$ is 0 or $\eta^5\rho_{23}$, and $\eta\cdot2y=0$, so $2y=0$ by step 12.
14. **$\tau y=\kappa^2$.** By the hidden extension (IWX, Table 14) $\tau$ sends some element of $\{h_1h_3g\}$ into $\{d_0^2\}$. As $\tau\eta^5\rho_{23}=\eta^2\cdot\tau\eta^3\rho_{23}=0$ (step 18), it does so with $y$. $\tau y-\kappa^2$ is 0 or $\eta^3\mu_{25}$, and $\eta^2$ kills it, since $\eta^2y=0$ and $\eta^2\kappa\in\pi_{16,10}=0$. Now step 12.
15. **$\eta y=\nu^2x$.** Both are in $\{h_1^2h_3g\}$, as $h_2^3=h_1^2h_3$. The difference is 0 or $\eta^6\rho_{23}$, and $\eta$ kills it. Now step 12.
16. **$\nu^3\bar\kappa=\eta\kappa^2$**, with no indeterminacy: $\nu^3\bar\kappa=\nu^2\cdot\tau x=\tau\eta y=\eta\kappa^2$ by steps 11, 15 and 14.
17. $\nu^2\bar\sigma=\eta^2\sigma\eta_4$: both are detected by $h_1^2h_4c_0$ (IWX, Table 21), and the group is $\mathbb{Z}/2$. $\eta^3\bar\kappa=4x$: both are detected by $h_1c_0d_0$, and nothing has higher filtration.
18. **Multiples by $\tau$ that are 0.** $\tau\eta^3=4\nu$ (GI, degree $(3,2)$). So $\tau\eta^3\rho_{23}=4\nu\rho_{23}$ and $\tau\eta^3\mu_{25}=4\nu\mu_{25}$; these are 0, as they lie in the range of step 10 and the classical stems 26 and 28 have no element of order 4. $\tau\eta^2\sigma\eta_4$ lies in $(25,14)$, so it is 0 or $\eta^2\rho_{23}$;
    $\eta$ times it is $4\nu\sigma\eta_4=0$, and $\eta^3\rho_{23}\neq0$, so it is 0. $\tau^2\nu^2x\in\pi_{29,16}=0$.
19. **Multiples by $\tau$ that are not 0 although $\tau$ kills the class.** There are four hidden extensions by $\tau$ to stem 30 (IWX, Table 14 and Theorem 7.4): $\tau\eta^2\bar\kappa$ is detected by $Pd_0$, $\tau\cdot4x=4\nu\bar\kappa$ by $Ph_1d_0$, $\tau y=\kappa^2$ by $d_0^2$, $\tau\nu^2x=\eta\kappa^2$ by $h_1d_0^2$.
    Only $\nu^2x$ realizes to 0 among the generators with such a multiple; it has `tau_torsion: 2` (SPEC §13.39).

## What a machine compares

- `tests/test_ext_motivic_c_adams.py`: the groups with every group over ℂ in the stems 1 to 30 that the atlas has from other sources; the orders with the exact sequence $\pi_{s,w+1}\to\pi_{s,w}\to\pi_{s,w}(S/\tau)\to\pi_{s-1,w+1}\to\pi_{s-1,w}$ and the table of $S/\tau$ from another program (`data/ext/mod-tau-2.json`).
  This does not see the extensions by 2.
- `tests/test_c_motivic_elements.py`: the generators with the last page in every weight, and with the classical generators.

Open: the stems from 31 on.
