# The groups $\pi_{n+k}(P_n)$ at 2, and $\pi_i(\operatorname{SO}(n))$ from them

**Claim (ours, unrefereed).** For $P_n=\mathbb{RP}^\infty/\mathbb{RP}^{n-1}$ the 2-primary groups $\pi_{n+k}(P_n)$ are

| $k$ | $n=17$ | 18 | 19 | 20 | 21 | 22 |
|---|---|---|---|---|---|---|
| $31-n$ | $64,2^2$ | $64$ | $64$ | $128,4$ | $64$ | $64,2$ |
| 15 | $2^4$ | $32,4,2^2$ | $8,2^2$ | $64,4,2^3$ | $4,2^2$ | $32,2$ |
| 16 | | $8,4$ | $8,2^2$ | $4,2^4$ | $2^4$ | |
| 17 | | | $8,2^2$ | $2^8$ | | |

($64,2^2$ is $\mathbb{Z}/64\oplus(\mathbb{Z}/2)^2$.) Entries: `so_metastable_stunted_projective`; with section 6 also `mahowald_1967_so_metastable` (the rows $k\leq14$, $18\leq n\leq37$) and `c2_stable_pi_15_12`, `_16_12`, `_17_12` ($n=-12$). Correction: `mahowald_1967_table_4_1_extensions`. The program is `scripts/tables/stunted_projective.py`; it takes half a minute.
Mahowald's Table 4.1 of 1967 has these groups too. It is used only where section 5 says so, in a second proof; the comparisons are in the sections 4 and 6.

## 1. What is taken from the literature

- **(S)** For $n\geq13$, $i<2(n-1)$, at 2: $\pi_i(\operatorname{SO}(n))\cong\pi_i(\operatorname{SO})\oplus\pi_{i+1}(P_n)$ (Barratt–Mahowald; Mahowald 1968, Theorem 2, p. 639; Mahowald 1967, p. 5). The odd parts are as in the entry `mahowald_1967_so_metastable`.
- **(V)** The top cell of $\mathbb{RP}^{m-1}/\mathbb{RP}^{m-r-1}$ splits off if and only if $r\leq\rho(m)$, the Radon–Hurwitz number (James and Adams; Ravenel 2003, Theorems 1.5.15 and 1.5.16, pp. 30–31). $\rho(32)=10$.
- **(D)** The differentials of the Adams spectral sequence of the sphere and the orders of the stable stems up to stem 22; they are listed in the program (`SPHERE`, `STEMS`).
- **(J)** The complex $e$-invariant is injective on the image of J in the stems 7 and 15, which is $\mathbb{Z}/16$ and $\mathbb{Z}/32$ at 2 (Adams, *On the groups $J(X)$. IV*, §1 and §7).

## 2. The orders

1. *Ext.* `stunted_ext.cpp` computes minimal resolutions over the Steenrod algebra $A$ and over $A(2)$ for $S$, for $P_n$ with $15\leq n\leq42$, and for all of them smashed with the Moore spectrum $S/2$. It also computes the maps of $S^n\to P_n\to P_{n+1}\to S^{n+1}$,
   of $X\to X/2\to X$, of $\operatorname{Ext}_A\to\operatorname{Ext}_{A(2)}$, and the products. Stems are counted from the bottom cell; the range is $k\leq24$, filtration $\leq17$. The long exact sequences are exact, and the resolution of
   `tests/test_stunted_projective_ext.py`, an independent program, gives the same dimensions in the range that the test computes.
2. *Rules.* The engine of the atlas (`scripts/stems/spectra_engine.py`) keeps, for each class, the pages on which it lives and the possible values of its differentials. It draws the conclusions of naturality for all maps of step 1, of the products with 17 permanent
   cycles of the sphere, and of the geometric boundary in the cofibre sequences.
3. *$A(2)$.* $\operatorname{Ext}_{A(2)}(X)$ is the $E_2$-term for $tmf\wedge X$, and $\operatorname{Ext}_A\to\operatorname{Ext}_{A(2)}$ a map of spectral sequences. Nothing about the homotopy of $tmf$ is put in.
4. *Filtration 0.* If the dual of $x^{n+k}$ is in $\operatorname{Ext}^{0}$, it survives if and only if there is a map $S^{n+k}\to P_n$ of odd degree on this cell, that is, if the top cell of $P_n^{n+k}$ splits off at 2. By (V), with $m=n+k+1$ and $r=k+1$, this holds if and only if $k+1\leq\rho(n+k+1)$.
   Of the groups above only those in degree $i=30$ ($m=32$) depend on this step.
5. *The $e$-invariant on $P_n$, $n=2t$ even.* $X=\mathbb{RP}^{2M}/\mathbb{RP}^{2t-1}$ is the Thom space of $tL_{\mathbb{C}}$ over $\mathbb{RP}^{2M-2t}$, $L$ the line bundle. So $K^1(X)=0$, and $K^0(X)=\mathbb{Z}\,\nu\oplus\mathbb{Z}/2^f\,\lambda$ with $\nu$ the Thom class,
   $\lambda=(L-1)\nu$, $f=M-t$. From $\psi^3\nu=(1+L+L^2)^t\nu=(2+L)^t\nu$ and $L^2=1$:
   $$\psi^3\nu=3^t\nu+c\,\lambda,\qquad c=\tfrac12(3^t-1),\qquad\psi^3\lambda=\lambda.$$
   A map $g\colon S^{2t+2j-1}\to X$ gives an extension of $K^0(X)$ by $\mathbb{Z}(t+j)$, where $\psi^3=3^{t+j}$. At 2 such extensions are given by numbers $A$, $s$: $\psi^3\tilde\nu=3^t\tilde\nu+c\tilde\lambda+A$, and $2^f\tilde\lambda=2^{f-w}s$, where $w=v_2(3^{t+j}-1)$.
   Other lifts of $\nu$ and $\lambda$ change $(A,s)$ by multiples of $(3^{t+j}-3^t,0)$ and of $(-c,\,\text{odd}\cdot2^w)$ (up to units). Hence:
   - The classes with $s=0$ form $\mathbb{Z}/2^{v_2(3^j-1)}$, the $e$-invariants of the bottom cell. So by (J) the image of J in the stems 7 and 15 goes injectively to $\pi_*(P_n)$, and its last class ($h_0^3h_3$, $h_0^7h_4$) is not hit by a differential.
   - For $t=10$, $j=8$ ($n=20$, $k=15$): $3^{18}-1=8\cdot\text{odd}$, $3^8-1=32\cdot\text{odd}$, $c=4\cdot\text{odd}$. The group is $\mathbb{Z}^2$ modulo $(32,0)$ and $(-4,8)$ up to units; it has order $2^8$ and exponent $64$.
6. *Exact sequences.* If $r(k)$ is the order of the image of $\pi_{n+1+k}(P_{n+1})\to\pi_k^s$, then $|\pi_{n+k}(P_n)|=|\pi^s_k|\,r(k)^{-1}\,|\pi_{n+k}(P_{n+1})|\,r(k-1)^{-1}$. This cuts down the intervals that the last pages give. If then everything that may survive must survive, or nothing more can, this goes back to step 2.

Result: no contradiction, and one possible order for each $17\leq n\leq22$, $1\leq k\leq17$ with $n+k-1<2(n-1)$.

## 3. The groups

7. *Number of summands.* $|\pi_{n+k}(P_n/2)|=|G_k/2|\cdot|G_{k-1}[2]|$ with $G_k=\pi_{n+k}(P_n)$. So the orders for $P_n/2$, from the steps 2 to 4, give the number of cyclic summands of each $G_k$, upwards from $k=0$ ($\mathbb{Z}/2$ for odd $n$, $\mathbb{Z}$ for even $n$).
8. *Filtration.* $|2^jG|$ is at least the rank of $h_0^j$ on the last page, and at most the order of the part of filtration $\geq s_0+j$, where $s_0$ is the lowest filtration that occurs.
9. *Summands of order 2.* Let $\tilde x$ be a permanent class of $P_n/2$ in stem $k+1$ whose image $x$ in $P_n$ is not hit and whose image in the last page of $P_n/2$ in stem $k$ is not 0. Then there is an element of order 2 over $x$ which is not divisible by 2. So the rank of
   $P_n/2\to P_n\to P_n/2$ on the last page is a lower bound for the number of summands $\mathbb{Z}/2$.

After these steps one group is left in each place of the table above, except in four, where one other is left as well.

10. *$n=18$, $k=15$: $\mathbb{Z}/32$ is a direct summand* (left: $64,2^3$ and $32,4,2^2$). Let $j$ be the fibre of $\psi^3-1$ on $KO$ at 2. By the Thom isomorphism for $8L$, $KO_{33}(P_{18})=KO_1(P_2)$ and $KO_{34}(P_{18})=KO_2(P_2)$. The bottom class of $S^1$ generates $KO_1(\mathbb{RP}^\infty)=\mathbb{Z}/2$, and $\eta$ times it
    $KO_2(\mathbb{RP}^\infty)=\mathbb{Z}/2$. So in the sequence of $S^1\to\mathbb{RP}^\infty\to P_2$: $KO_1(P_2)=0$, and $KO_2(P_2)$ is the kernel $2\mathbb{Z}$ of $KO_1(S^1)=\mathbb{Z}\to\mathbb{Z}/2$. The bottom cell $S^2\to P_2$ goes to $S^2$, the suspension of $S^1$, with degree $2$;
    so $KO_2(S^2)\to KO_2(P_2)$ is an isomorphism. As $KO_{33}(S^{18})=0$ too, $j_{33}(S^{18})\to j_{33}(P_{18})$ is an isomorphism of groups $\mathbb{Z}/32$. The image of J in $\pi_{15}^s$ goes isomorphically to it, through $\pi_{33}(P_{18})$. So it splits off.
11. *$n=20$, $k=15$: no element of order 128* (left: $128,2^4$ and $64,4,2^3$). Let $y$ have this order. The last page is 0 in filtrations 0 and 1, so $64y\neq0$ has filtration $\geq8$. There is only one class there, the image of $h_0^7h_4$ on the bottom cell; so $64y=i(z)$ with $z$ of order 2 in the image of J.
    By step 5 the $e$-invariant of $i(z)$ is not 0, but the group of extensions has exponent 64.
12. *$n=21$, $k=15$: no element of order 8* (left: $8,2$ and $4,2^2$). The last page has one class $u_s$ in each of the filtrations $s=1,3,5,6$, and $h_0$ is 0 on them. Let $M=S^{21}\cup_2e^{22}\subset P_{21}$. $u_1=i(h_4)$, and $h_4$ survives in $M$; so an $X\in\pi_{36}(M)$ gives an element over $u_1$, and $4X=0$, because
    $4$ is 0 on $M$. $u_5=i(h_1d_0)$, so it is the class of $i\eta\kappa$, of order 2. Elements over $u_6$ have order 2, as nothing lies above. If $Z$ is over $u_3$, $2Z$ has filtration $\geq5$, so $4Z=0$. These elements generate the group.
    That it is not elementary, one sees directly: $2$ on $M$ is $M\to S^{22}\xrightarrow{\eta}S^{21}\to M$. For $\tilde\kappa\in\pi_{36}(M)$ over $\kappa$ (which has order 2), $2\tilde\kappa=i\eta\kappa\neq0$.
13. *$n=20$, $k=16$: no element of order 8* (left: $8,2^3$ and $4,2^4$). The last page has one class $u_s$ for $s=1,2,3,5,6,7$, and $h_0$ is 0 on them. $P_{20}^{22}=S^{20}\vee M$: the 21-cell has degree 0 on $S^{20}$, and $Sq^2x^{20}=\binom{20}2x^{22}=0$. The map to $P_{21}$ takes $u_1$, $u_3$, $u_5$, $u_6$ to the classes of step 12, so $X$ and $i\eta\kappa$,
    now from this copy of $M$, are over $u_1$ and $u_5$. $u_2=i(h_1h_4)$, and $\pi_{16}^s$ has exponent 2. Elements over $u_6$ and $u_7$ have order 2: twice them has filtration $\geq8$. So everything of filtration $\geq5$ has order 2, and for $Z$ over $u_3$ again $4Z=0$.

## 4. Comparisons

14. *$C_2$-equivariant groups.* As $\pi_4^s=\pi_5^s=0$, $\pi^{C_2}_{k,k-4}=\pi_4(P_{4-k})$ at 2. The column $4-k$ modulo 16 is $n=22,21,20,19$ for $k=14,15,16,17$ (the table of 1967 depends on $n$ modulo 16 only, outside its letters). The atlas has $(\mathbb{Z}/2)^2$, $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$, $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$ and
    $\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$ there, from the charts of Guillou and Isaksen (`gi_c2_stable_stems`) and, for $k=16$, `c2_stable_pi_16_12`: the groups found here.
    For $k=16$ only the order comes from the charts; the extension there is that of section 6.
15. *Mahowald's table, $17\leq n\leq22$, $k\leq17$, in the range of (S).* Where it has a group, it is the same, but for two places. At $k=15$, $n\equiv5$ it prints $(\mathbb{Z}/2)^4$; see step 12, and step 14 for a published group in this column.
    At $k=14$, $n\equiv2$ it prints $(\mathbb{Z}/2)^2$, and we find $(\mathbb{Z}/2)^3$. The three classes are $h_1$ times the class of the 31-cell and the images of $h_3^2$ and $d_0$ on the bottom cell; step 17 is a second proof. In the same column $\pi_0(P_{-14})$ has order 8 as well:
    $\pi^{C_2}_{14,14}=\mathbb{Z}_2\oplus(\mathbb{Z}/2)^2$ (`gi_c2_stable_stems`), and $\eta$ is no fixed point of an element of $\pi^{C_2}_{15,14}$, as its root invariant is $\nu$. The atlas has our group at $\pi_{31}(\operatorname{SO}(18))$.
16. *The place with order 7 at $k=11$, $n\equiv12$.* The computation gives $\mathbb{Z}/32\oplus\mathbb{Z}/4$ for $\pi_{39}(P_{28})$, where the table prints $\mathbb{Z}/16\oplus\mathbb{Z}/8$. Araki and Iriye's $\pi^{C_2}_{11,4}$ says the same for $\pi_7(P_{-4})$ (erratum).

## 5. A second way (from the second reading, also by Claude)

Ext of $P_n$ and $P_n/2$ was computed again for $17\leq n\leq23$, $k\leq18$, filtration $\leq10$ by another program: all dimensions agree. The steps 17 and 18 use those charts, no result of the program of section 2, and of Mahowald's table only the rows $k\leq14$ without the place $(14,2)$. For $18\leq n\leq37$ and degrees up to 36 the program finds the same groups there (step 22), so this proof is a check of the computation and not needed for the entries.

17. *$\pi_{32}(P_{18})=(\mathbb{Z}/2)^3$.*
    - Order. As $\pi_{13}^s=0$ at 2, $\pi^s_{14}\to\pi_{32}(P_{18})\to\pi_{32}(P_{19})\to0$ is exact, and $\pi_{32}(P_{19})=\mathbb{Z}/2$ (row 13 of the table). In stem 32 the images of $h_3^2$ and $d_0$ are the classes in filtration 2 and 4. Stem 33 has nothing in filtration 0, so $i(h_3^2)$ is not hit. In filtration 1 there is only $i(h_4)$, with $d_2=i(h_0h_3^2)\neq0$; the three classes in filtration 2 are products by $h_0$, $h_1$, $h_3$, and
      $i(d_0)$ is not in the image of these products, so no $d_2$ hits it. Hence $\pi_{14}^s=(\mathbb{Z}/2)^2$ goes injectively, and the order is $4\cdot2$.
    - Group. For $y$ over the generator of $\pi_{32}(P_{19})$, which has filtration 1, $h_0$ is 0, so $2y\in\{0,i\kappa\}$. In $P_{18}/2$ the class $j(i\kappa)$ is in filtration 4 of stem 32. In stem 33 filtration 2 consists of products by $h_1$ and $h_3$ again, and $j(i\kappa)$ is no such product. Filtration 1 has two classes: $j i(h_4)$, which is permanent, as $2\sigma^2=0$; and the image of the one class $x$ of $P_{15}/2$ in stem 33.
      There $d_2(x)=0$, because $h_2x=0$ and $h_2$ is not 0 on the only possible value; and $d_3(x)=0$, because $P_{15}/2$ has nothing in stem 32, filtration 4. So $j(i\kappa)\neq0$, $i\kappa$ is not divisible by 2, and $2y=0$.
18. *Degree 30: $\pi_{31}(P_n)$, $17\leq n\leq22$.* The exact sequences of $S^n\to P_n\to P_{n+1}$ and the groups of $\operatorname{SO}(n)$ that the atlas has from Yang et al. (to degree 29) and from the rows $k\leq14$ give the orders $2^6,2^6,2^9,2^6,2^7$ for $n=18,\dots,22$, without Ext (`test_degree_30_by_exact_sequences`). Stem 31 has the $h_0$-tower of the 31-cell, from filtration 0.
    - $n=18$, 19, 21: nothing else, so the group is cyclic: $\mathbb{Z}/64$. $n=22$: one more class, in filtration 2; all 7 survive, the tower of length 6 gives $\mathbb{Z}/64$, with a generator $a$. For $b$ over the other class $2b$ has filtration $\geq4$, so $2b=16ma$, and $b-8ma$ has order 2: $\mathbb{Z}/64\oplus\mathbb{Z}/2$.
    - $n=20$: 10 classes, of which 9 survive. By (V) the class of the 31-cell does not, so it is the one that is lost. The seven other steps of the tower give an element $a$ of order $128$, the two other classes an element $b$ with $4b=64a$, so $\mathbb{Z}/128\oplus\mathbb{Z}/4$.
    - $n=17$: $\pi_{31}(P_{17})\to\pi_{31}(P_{18})=\mathbb{Z}/64$ is onto with kernel the image of $\pi_{14}^s$. This is injective as in step 17: $i(h_4)$ is now permanent. The tower has 8 steps, and its top is not hit: it is detected in $ko_{31}(P_{18})=ko_{15}(P_2)=\mathbb{Z}/2^8$. So for $n=18$ the steps in filtration 0 and 1 are lost, for $n=17$ too, and a lift $x$ of a generator has filtration $\geq2$, so $64x$ has filtration $\geq8$, where there is nothing: $\mathbb{Z}/64\oplus(\mathbb{Z}/2)^2$.
    - Mahowald's table has the letter $\overline B$ in these six places. With Proposition 4.1 (p. 5) and $n+k+1=32$ it is $\mathbb{Z}/64$. That gives the same groups, but for $n=20$, where it gives $\mathbb{Z}/64\oplus\mathbb{Z}/8$, of the same order; compare step 16.
19. *The steps 12 and 13 again.* Besides $2X$ and $2\tilde\kappa$, only $2Z$ could add to $2G$. For $n=21$, $u_6=h_1v$ and $h_1u_6\neq0$ on the last page (every class in these stems survives, by the orders). So $2Z$ does not involve the class $\eta v$ of $u_6$: $\eta\cdot2Z=0$, and $\eta\cdot i\eta\kappa=2\eta\tilde\kappa=0$. For $n=20$ the same holds for $u_7$ with the last pages of section 2, and $u_6$ goes to the case $n=21$. So $2G$ is generated by $i\eta\kappa\neq0$ in both, which gives $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^2$ and $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$ from the orders $2^4$ and $2^6$.

## 6. The rows $k\leq14$ for $18\leq n\leq37$, and $n=-12$

The program of section 2, for $15\leq n\leq42$. In the 92 places $n+k-1=i$, $30\leq i\leq36$, $1\leq k\leq14$ where the table has a group, one group is left, but for two places; there both $\mathbb{Z}/16\oplus\mathbb{Z}/4$ and $(\mathbb{Z}/8)^2$ are left. These steps are ours, by hand:

20. *$n=24$, $k=11$: no element of order 16.* Let $j$ be the fibre of $\psi^3-1$ on $KO$ at 2, $X=\mathbb{RP}^\infty_+$, $Q=\mathbb{Z}/2^\infty$.
    - (a) $24L$ is a spin bundle, so $KO_{36}(P_{24};Q)\cong KO_{12}(X;Q)$, dual to $KO^{16}(X)\cong KO^0(X)$, which is the completed real representation ring of $C_2$, $\mathbb{Z}_2^2$ with the basis $1,L$. In the same way $K_{36}(P_{24};Q)$ is dual to $K^{12}(X)\cong\mathbb{Z}_2^2$. The complexification $A=KO_{36}(P_{24};Q)\to B=K_{36}(P_{24};Q)$ is dual to $1\mapsto2$, $L\mapsto2L$,
      so it is $2\varphi$ with an isomorphism $\varphi$. It commutes with $\psi^3$, and $A$ is divisible; so $\varphi$ commutes with $\psi^3$ too.
    - (b) $KO_{37}(P_{24};Q)$ is dual to $KO^{17}(X)=0$, and $\psi^3-1$ is invertible on $KO_{36}(P_{24};\mathbb{Q})$. So $j_{35}(P_{24})\cong\ker(\psi^3-1\mid A)\cong\ker(\psi^3-1\mid B)$. The last group is the dual of the group of extensions of step 5 for $t=12$, $j=6$: $\mathbb{Z}_2^2$ modulo $(3^{12}(3^6-1),0)$ and $(-c,3^{18}-1)$, $c=\frac12(3^{12}-1)$ (up to units).
      At 2 the three numbers $3^6-1$, $3^{18}-1$ and $c$ are $8$ times odd numbers. So $j_{35}(P_{24})\cong(\mathbb{Z}/8)^2$.
    - (c) $j_{35}(S^{24})\to j_{35}(P_{24})$ is injective, because $KO_{12}(S^0;Q)\to KO_{12}(X;Q)$ is. $\pi_{11}^s\to j_{11}$ is injective at 2: $\pi_{11}^s$ is the image of J, with a generator of real $e$-invariant $1/504$ (Adams, *On the groups $J(X)$. IV*, Example 7.17, p. 45).
    - (d) Let $y\in\pi_{35}(P_{24})$ have order 16. $\pi_{35}(P_{25})=\mathbb{Z}/8$ by the program, so $8y\neq0$ comes from $\pi_{11}^s$. By (c) its image in $j_{35}(P_{24})$ is not 0; by (b) it is $8$ times something in $(\mathbb{Z}/8)^2$, so 0. Hence the group is $(\mathbb{Z}/8)^2$.
21. *$n=32$, $k=3$: $\mathbb{Z}/8$ is a direct summand.* $32L$ is stably trivial over $\mathbb{RP}^4$, as $\widetilde{KO}(\mathbb{RP}^4)=\mathbb{Z}/8$. So $P_{32}^{36}=S^{32}\wedge\mathbb{RP}^4_+$, and $\pi_3^s=\mathbb{Z}/8$ splits off $\pi_{35}(P_{32})$. Hence the group is $(\mathbb{Z}/8)^2$.
    Without the program: the other summand is $\pi_3^s(\mathbb{RP}^4)=\pi_3^s(\mathbb{RP}^\infty)$, and this is $\mathbb{Z}/8$ too.
22. *Comparison.* With $k=0$, where $\pi_n(P_n)=H_n(P_n)$ is $\mathbb{Z}$ or $\mathbb{Z}/2$, these are the 99 cells of `mahowald_1967_so_metastable`. The table has the same group in 98 of them. The other one is $\pi_{32}(P_{18})$ (steps 15 and 17).
23. *Negative $n$.* $P_{-12}$ is up to suspension $P_{M-12}$, $M=2^{20}$, in the range used here (James periodicity; for 19 cells the period is $2^{10}$). Ext, its products and the maps, for stems up to 24, depend on $n$ modulo 32 only, because $\binom{n+32}{i}\equiv\binom ni$ mod 2 for $i<32$. So the file for $n=20$ serves for $n=-12$. The rules of section 2 are the same.
    Two steps depend on $n$ itself. Step 4 is taken with $m=M-12+k+1$, and step 5 holds for every even $n>0$. The program leaves one order in each stem $k\leq17$, and the groups as for $n=20$: for $k=15$ and $16$ those of the steps 11 and 13 with one other each, for $k=17$ only $(\mathbb{Z}/2)^8$.
24. *Steps 11 and 13 for $n=M-12$.* The last pages in the stems 15 and 16 are the same. Step 11: $t=\frac M2-6$, $j=8$. $3^{t+8}-1$ and $3^t-1$ are $8$ times odd numbers, $3^8-1$ is $32$ times an odd number and $c$ is $4$ times one, as for $t=10$; so the group of extensions has exponent 64 again. Step 13 uses $n$ only through $\binom n2$ being even and through step 12, where $n$ is only odd.
    Step 11 also follows as step 20 does. $-12L$ is spin, so $KO_4(P_{-12};Q)$ is dual to $KO^{20}(X)$, where realification from $K^{20}(X)$ is an isomorphism, and $KO_5(P_{-12};Q)$ is dual to $KO^{21}(X)=0$. So $j_3(P_{-12})$ is the group of step 5 for $t=-6$, $j=8$, which is $\mathbb{Z}/64\oplus\mathbb{Z}/4$, and the image of J in $\pi_{15}^s$ goes injectively to it.
    So $\pi_3(P_{-12})=\mathbb{Z}/64\oplus\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$, $\pi_4(P_{-12})=\mathbb{Z}/4\oplus(\mathbb{Z}/2)^4$, $\pi_5(P_{-12})=(\mathbb{Z}/2)^8$, as the table prints for $n\equiv4$.
25. *The $C_2$-equivariant stems.* $\pi^s_{k-11}\to\pi_{k-12}(P_{-12})\to\pi^{C_2}_{k,12}\to\pi^s_{k-12}$ is exact.
    - $k=16$: $\pi^s_4=\pi^s_5=0$, so $\pi^{C_2}_{16,12}=\pi_4(P_{-12})$. The chart (p. 96) has 6 classes, in the filtrations of step 13.
    - $k=15$: $\pi^s_4=0$, so $\pi_3(P_{-12})$, of order $2^{11}$, is a subgroup. The chart of Guillou and Isaksen (Figure 14.5, p. 95) has 11 classes in this stem, in the filtrations of step 11, so it is everything.
      Without the chart: the root invariants of $\nu$, $2\nu$, $4\nu$ are $\sigma$, $\eta\sigma$, $\nu^3$, in the stems 7, 8, 9 (Behrens, *Some root invariants at the prime 2*, Theorem 11.1, p. 30). So these elements are not 0 in $\pi_2(P_{-N})$ from $N=5$, 6, 7 on, and $\pi_3^s\to\pi_2(P_{-12})$ is injective.
    - $k=17$: $\pi^s_5=0$, so $\pi^{C_2}_{17,12}$ is the quotient of $(\mathbb{Z}/2)^8$ by the image of $\pi_6^s=\mathbb{Z}/2$. The chart (p. 97) has 7 classes, so the image is not 0, and the quotient is $(\mathbb{Z}/2)^7$.
    - The three groups also come out of the $C_2$-equivariant Adams spectral sequence with Guillou and Isaksen's tables of hidden extensions ([`ext-c2-groups.md`](ext-c2-groups.md), §5), without the groups of $P_{-12}$.
26. *A second reading (by Claude) of the steps 20 to 25.* Ext of $P_n$ for $27\leq n\leq42$, stems to 15, filtrations to 8, comes out the same from the Lambda algebra (`tests/test_stunted_projective_lambda.py`), which shares nothing with the resolutions; so does Ext of $P_n/2$ for $23\leq n\leq38$ (one run, not a test).
    The differentials were tested on the $C_2$-equivariant stems of the atlas, most of them published (Araki and Iriye, Iriye, Guillou and Isaksen): where $\pi^{C_2}_{s,w}$ is $\pi_{s-w}(P_{-w})$, or this and $\pi^s_{s-w}$, the program for $P_{-w}$ leaves the group that the atlas has, alone or as one of a few (`test_other_equivariant_stems`).
27. *$n=25$ and $n=33$, $k=16$: no element of order 4* (left: $(\mathbb{Z}/2)^5$ and $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$; for $n=33$ one $\mathbb{Z}/2$ more). Let $n=8a+1$, $L=L_{K(1)}S^0$ the fibre of $\psi^3-1$ on $KO$ at 2, and $\lambda$ the generator of $KO^0(P_1)=\mathbb{Z}_2$, on which $\psi^3$ is 1.
    - *A map $f:P_n\to L$.* $\widetilde{KO}{}^0(\mathbb{RP}^{8a})=\mathbb{Z}/2^{4a}$, so $2^{4a}\lambda$ comes from some $\lambda'\in KO^0(P_n)$. $KO^0(P_n)\to KO^0(P_1)$ is injective: in the Atiyah–Hirzebruch spectral sequence of $\widetilde{KO}{}^{-1}(\mathbb{RP}^{8a})$ the places in the cells $8b$ and $8b+1$, $b\geq1$, are hit by $Sq^2$ from the cells $8b-2$ and $8b-1$ ($\binom{8b-2}2$ and $\binom{8b-1}2$ are odd). The cells $8b+3$ and $8b+7$ give 0, as $H^{odd}(\mathbb{RP}^{8a};\mathbb{Z})=0$. What remains is the cell 1, and there $\eta\lambda$ is not 0. So $\psi^3\lambda'=\lambda'$, and $\lambda'$ lifts to $f$.
    - *On the bottom cell.* $\widetilde{KO}{}^0(\mathbb{RP}^{8a+1})=\mathbb{Z}/2^{4a+1}$, so $\lambda'$ does not come from $P_{n+1}$, and $f\circ i\in\pi_n(L)$ is not 0 in $KO_n=\mathbb{Z}/2$. For $\partial:KO_{8b}\to\pi_{8b-1}(L)$ and $\rho_{15}=\partial(\beta^2)$ up to a unit, $f(i(\eta\rho_{15}))=(f\circ i)\,\eta\rho_{15}=\partial(\eta^2\beta^{a+2})$. This is not 0, as $\psi^3-1$ is 0 on $KO_{8a+18}$. It is 0 in $KO_{n+16}$.
    - *The two classes.* $\pi_{n+16}(L)=(\mathbb{Z}/2)^2$: it is an extension of $KO_{n+16}=\mathbb{Z}/2$ by $\partial(\eta^2\beta^{a+2})$, and it splits, because for every $a$ the element $f\circ i$ has order 2 (as $\pi_n(P_n)=\mathbb{Z}/2$) and is not 0 in $KO_n$. On the last page of $P_n$, stem 16, filtration $\geq7$, there are $i(Pc_0)$ in filtration 7, which detects $y=i(\eta\rho_{15})$, and one class in filtration 8. An element $z$ over the second goes to $i(w_1^2)$ over $A(2)$, so to $\beta^2u$ with $u$ the bottom class of $KO_n(P_n)$; higher filtration adds nothing, as $KO_{n+16}(P_n)=\mathbb{Z}/2$. As $\lambda'(u)$ is not 0 in $KO_n$, $f(z)$ is not 0 in $KO_{n+16}$, where $f(y)$ is 0. So $f(y)$ and $f(y+z)$ are not 0, and neither $y$ nor $y+z$ is divisible by 2.
    - *The end.* Left was one differential, from stem 17, filtration 2, of $P_n/2$ to $j(Pc_0)$ in filtration 7. If it were not 0, the image of $y$ in $P_n/2$ would be 0 or that of $z$, so $y$ or $y+z$ would be divisible by 2 (up to a multiple of 2). So it is 0, the order of $\pi_{n+16}(P_n/2)$ is the larger one, and by step 7 every summand has order 2.
    - *Check.* The atlas has $\pi_{81}(S^{33})$ by another way, and it needs $(\mathbb{Z}/2)^6$. A second reader (Claude) went through the step, with the numbers of the program run again, and found no error; two sentences were added. The Ext groups and the differentials were not derived again.

28. *Larger $n$: $n+32m$.* Ext of $P_n$, its products and maps to stem 24 depend on $n$ modulo 32 only, and of the other inputs only the vector-field bound of step 4 looks at $n$ itself. So `Computation(…, far)` with `far` a multiple of 32 computes $P_{n+\mathrm{far}}$. This is not James periodicity: the spectra $P_n$ and $P_{n+32}$ are not identified, their spectral sequences have the same data.
    - *$k=15$, $n\equiv8$ mod 16, $n\geq24$:* the program leaves one group, $\mathbb{Z}/64\oplus\mathbb{Z}/8\oplus(\mathbb{Z}/2)^2$.
    - *$k=16$, $n=41$, 57, 73:* the program leaves $(\mathbb{Z}/2)^5$ and $\mathbb{Z}/4\oplus(\mathbb{Z}/2)^3$, and step 27 applies word for word. Its K-theory holds for every $n=8a+1$, and the last pages of $P_{41}$, $P_{57}$, $P_{73}$ in the stems 16 and 17 are those of $P_{25}$. So the group is $(\mathbb{Z}/2)^5$.
    - A second reader (Claude) went through both, built Ext for $n=47$ to 74 again, which is that of $n=15$ to 42 line for line, and found no error.

## 7. What it rests on

The program and the engine (steps 1 to 9; the engine is the one of the atlas's stable stems), the literature of section 1, and the steps 10 to 13, 20, 21, 24, 27 and 28, which are by hand. The proofs of the cited theorems were not read. `tests/test_stunted_projective.py` runs the program and tests the comparisons and what the steps 10 to 13 use of the last pages, for $n=-12$ too.
