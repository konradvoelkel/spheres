# Generators without a bracket: what Ext says

For the note `two_primary_generators_without_a_bracket`. At the prime 2. Ours, written by Claude, refereed by nobody.

**The classes.** The classes of $\mathrm{Ext}$, by stem and filtration: $h_3^2h_5$ (45, 3), $R$ (62, 10), $B_5+D_2'$ (66, 10), $Q_3$ (67, 5), $x_{76,9}$ (76, 9), $h_1h_4D_3$ (77, 6), $h_0^6h_4h_6$ (78, 8), $h_2h_4h_6$ (81, 3), $x_{87,7}$ (87, 7).

## The computation

`scripts/tables/massey_unexplained.py` resolves $\mathbb{F}_2$ over the Steenrod algebra to internal degree 95 (`massey_classical.cpp`), takes every pair of classes $a,b$ of positive filtration with $ab=0$ (all sums within a degree), and for each class above every triple $\langle a,b,c\rangle$ of its degree.
It prints those that are nonzero modulo their indeterminacy. Which classes survive is read from `S0_AdamsE2_ss.csv` of Lin, Wang and Xu (Zenodo 14875701); for $Q_3$ and $x_{87,7}$, whose $d_7$ that table leaves undetermined, from Isaksen–Wang–Xu, Lemmas 5.69 and 5.77 (in stem 67 they write $Q_3+n_1$ for the class that survives). Classes of the program's basis are identified by their products.

## What comes out

A Massey product gives a Toda bracket by Moss's theorem (Isaksen–Wang–Xu, Theorem 2.16) only if $a$, $b$, $c$ are permanent cycles, the bracket of homotopy classes they detect is defined, and there are no crossing differentials.

| Class | A threefold product that gives it | Why no bracket follows |
|---|---|---|
| $h_3^2h_5$ | $\langle h_2,h_3h_5,h_2\rangle$, $\langle h_2,h_3,h_2h_5\rangle$ | $d_4(h_3h_5)\neq0$, $d_3(h_2h_5)\neq0$ |
| $h_2h_4h_6$ | $\langle h_5,h_2h_4,h_5\rangle$, $\langle h_3,h_2,h_3h_6\rangle$, $\langle h_3,h_2h_6,h_3\rangle$, $\langle h_5,h_4,h_2h_5\rangle$ | each has an entry that supports a differential |
| $x_{87,7}$ | $\langle h_4,Ph_1,h_5^2\rangle$ and others with $h_4$ | $d_2(h_4)\neq0$ |
| $h_1h_4D_3$ | $\langle c_0,h_2^2,h_5^2\rangle$, $\langle c_0,h_2,h_2h_5^2\rangle$ | the entries survive, but the brackets are not defined, see below |
| $B_5+D_2'$ | $\langle h_2,h_0^8,h_5^2\rangle$, indeterminacy 0 | the entries survive, but a differential crosses, see below |
| $R$, $Q_3$, $x_{76,9}$, $h_0^6h_4h_6$ | none with surviving entries, modulo the indeterminacy of the product | |

**$h_1h_4D_3$.** The program finds $h_1h_4D_3$ itself, without a multiple of $h_0d_0h_6=d_3(h_0h_4h_6)$, and so does the second reader's. The first suggests $\langle\varepsilon,\nu^2,\theta_5\rangle$. It needs $\nu^2\alpha=0$ for some $\alpha$ detected by $h_5^2$. But $\nu^2\theta_5$ is detected by $h_1Q_3$, in filtration 6 (Isaksen–Wang–Xu, Table 21).
Another $\alpha$ differs from $\theta_5$ by an element of filtration at least 6, whose product with $\nu^2$ has filtration at least 8. So $\nu^2\alpha\neq0$ for every $\alpha$. The second product suggests $\langle\varepsilon,\nu,\alpha\rangle$ with $\alpha$ detected by $h_2h_5^2$, the class of $\nu\theta_5$, and $\nu\alpha$ is detected by $h_1Q_3$ for the same reason.

**$Q_3$.** $\langle h_3,h_4,g_2\rangle$ has the same degree; it is $n_1$, as $h_2$ times it is 0.

**$B_5+D_2'$.** The bracket suggested is $\langle\nu,2^8,\theta_5\rangle$. But $d_3(h_0^7h_6)=h_0R$ (stem 63, filtration 8, to stem 62, filtration 11) crosses the product $h_0^8\cdot h_5^2$ in the sense of Isaksen–Wang–Xu, Figure 2, so condition (3) of their Theorem 2.16 fails.
The same differential crosses the product in $\langle h_2,h_0^4,h_5n+h_0^4h_5^2\rangle$, whose last entry survives as the class of $h_5n$. The other products for this class have an entry that supports a differential or an entry $h_0^kh_5^2$, $1\leq k\leq7$, which is hit by $d_2$.

**Factors of degree (70, 4).** Products with an entry there give $h_1h_4D_3$ or $h_0^6h_4h_6$. No class of this degree survives: $p_1$ and $h_0^2h_3h_6$ support differentials, and so does their sum (Isaksen–Wang–Xu, Lemma 5.61).

## Cofibre sequences

An element of $\pi^s_*$ that dies in a complex $C$ with bottom cell $S^0$ is the boundary of an element on the other cells, and that is how a bracket through a small complex shows. In the 26 tables `cofseq_S0__*` and `cofseq_S1__*` of Lin, Wang and Xu (Zenodo 14875701), no row with `iC = 0` and `level` below 5000 names one of the nine classes. So the tables record no hit from the rest of one of these complexes, but only for $h_3^2h_5$, $R$ and $B_5+D_2'$ is that decided in all 26: they have no such row for $Q_3$ and $x_{87,7}$, and leave some cases open for the other four.

## Not searched

Massey products on the pages $E_r$, $r\geq3$, which Moss's theorem covers too, fourfold and longer products, matric products, other complexes, power operations, and brackets of homotopy classes that no Massey product sees.

**Second reading.** A second instance of Claude computed the four identities of the note with its own resolution and homotopies, and confirmed that $R$ and $Q_3$ lie in no threefold product with surviving entries and that for $x_{76,9}$ and $h_0^6h_4h_6$ each one has an entry that is not there on the last page. It found $B_5+D_2'$, which we had overlooked. The statements on differentials it checked against the tables, not by computing them.

**A third reading** (2026-12-31, of the corrected text) ran six of the products again and confirmed the stems, filtrations and conclusions; four sentences of this file were corrected after it.

**Tests.** `tests/test_massey_classical.py`: $\langle h_1,h_0,h_1\rangle=h_0h_2$, $\langle h_0,h_1,h_0\rangle=h_1^2$, and the product for $h_3^2h_5$.
