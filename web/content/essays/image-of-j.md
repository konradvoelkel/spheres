Most of the large numbers in the table of stable stems come from one homomorphism. In the stems 3, 7, 11, 15, … it contributes cyclic groups of orders 24, 240, 504, 480, …, and these orders are
denominators of Bernoulli numbers.

## The map

A loop, or more generally a map $S^i\to O(n)$, is a family of rotations of $\mathbb{R}^n$. One can use it to twist the standard framing of a sphere, and the Pontryagin–Thom construction turns the twisted
framing into an element of $\pi_{n+i}(S^n)$. For large $n$ this is the J-homomorphism

$$
J\colon\pi_i(O)\to\pi^s_i.
$$

The source is known by [Bott periodicity](/notes/bott-periodicity/). It is $\mathbb{Z}$ for $i=4n-1$, $\mathbb{Z}/2$ for $i\equiv0,1\pmod8$ and zero otherwise.

## The orders

In stem $4n-1$ the image is cyclic. Call its order $a_n$.

{{orders}}

In the stems 3, 7 and 11 the image is the whole group. In the stems 15 and 19 the group is twice as large. From stem 23 on the image is one summand among several.

Two rules give $a_n$ ([Hatcher, Vector Bundles and K-Theory](/refs/#ref-HatcherVBKT), Chapter 4, p. 107):

- The power of 2 in $a_n$ is 8 times the power of 2 in $n$.
- An odd prime $p$ divides $a_n$ exactly when $(p-1)/2$ divides $n$. Its power in $a_n$ is then $p$ times its power in $n$.

For $n=5$ they give $8\cdot3\cdot11=264$. The prime 11 divides because $(11-1)/2=5$, and 5 and 7 do not divide because neither 2 nor 3 divides 5.

{{ruler}}

## Why Bernoulli numbers

Write $x/(e^x-1)=\sum B_kx^k/k!$, so that $B_2=1/6$, $B_4=-1/30$ and $B_{10}=5/66$. The e-invariant is built from the Chern character. On the J-image of a generator of $\pi_{4n-1}(U)$ it takes the value
$\pm B_{2n}/2n$ in $\mathbb{Q}/\mathbb{Z}$, so the order is at least the denominator of that fraction ([Hatcher](/refs/#ref-HatcherVBKT), Theorems 4.7 and 4.9). Real K-theory doubles the bound, in two ways. In the stems 3, 11, 19, … the complex invariant is
twice the real one, so it loses a factor 2. In the stems 7, 15, 23, … the two invariants agree ([Adams 1966](/refs/#ref-Adams1966), Proposition 7.14, p. 44), but there a generator of $\pi_{4n-1}(U)$ goes to twice a generator of $\pi_{4n-1}(O)$. The result is

$$
a_n=2\cdot\text{denominator of }\frac{B_{2n}}{2n}.
$$

For $n=5$ one has $B_{10}/10=1/132$ and $a_5=264$. The same number has a description without Bernoulli numbers: $a_n$ is the largest $m$ such that $a^{2n}\equiv1$ modulo $m$ for all $a$ prime to $m$. The essay
on the number 24 has [the short proof](/notes/why-24/#the-largest-number-whose-units-square-to-1).

This argument bounds the order from below. The bound from above is harder. Adams proved that $a_n$ is right for odd $n$, and right up to a factor 2 for even $n$
([Adams 1966](/refs/#ref-Adams1966), Theorems 1.5 and 1.6). The factor was settled by the Adams conjecture, which [Quillen](/refs/#ref-Quillen1971) (Theorem 1.1) proved in 1971.

## Brackets inside the image

When two products vanish, a [Toda bracket](/notes/toda-brackets/) gives a new element. For the image of J Adams turned brackets into arithmetic. Let $j_r$ be the image of a generator in stem $r$, with the signs for which the real e-invariant is
$$
e(j_3)=\tfrac1{24},\quad e(j_7)=-\tfrac1{240},\quad e(j_{11})=\tfrac1{504},\quad e(j_{15})=-\tfrac1{480}
$$
([Adams 1966](/refs/#ref-Adams1966), Example 7.17, p. 45). If a whole number $q$ stands in the middle of the bracket, then
$$
e\langle\alpha,q,\beta\rangle=-q\,e(\alpha)\,e(\beta)\quad\text{modulo }1
$$
(Theorem 11.1, p. 53). Here all three $e$ may be complex invariants. These are $\frac1{12}$ on $j_3$ and $-\frac1{240}$ on $j_7$. So $\langle j_3,24,j_3\rangle$ has the invariant $-24\cdot\frac1{12}\cdot\frac1{12}=-\frac16$, and this is the invariant of $40j_7$. As $e$ is injective on
stem 7 and the indeterminacy is zero, the bracket is $40j_7$. The same formula with 8 in place of 24 gives at the prime 2 that $\langle\nu,8,\nu\rangle=8\sigma$, the element of order 2 in $\mathbb{Z}/16$.

If the number stands at the end, one more factor enters. For $\alpha$ and $\beta$ in the stems $r$ and $s$ it is $\frac{r+1}{r+s+2}$ at an odd prime, with a correction at 2 (Theorem 11.5 and Corollaries 11.6 and 11.7, pp. 55–56). Adams's examples (pp. 53 and 55):

| Bracket | Value | Modulo |
|---|---|---|
| $\langle j_3,24,j_3\rangle$ | $40j_7$ | |
| $\langle j_3,24,10j_7\rangle$ | $21j_{11}$ | |
| $\langle j_3,24,21j_{11}\rangle$ | $80j_{15}$ | $\eta\kappa$ |
| $\langle j_7,240,j_7\rangle$ | $2j_{15}$ | $\eta\kappa$ |
| $\langle j_3,2j_3,12\rangle$ | $8j_7$ | $12j_7$ |
| $\langle j_7,j_3,24\rangle$ | $-j_{11}$ | $24j_{11}$ |
| $\langle j_3,j_7,240\rangle$ | $7j_{11}$ | $24j_{11}$ |
| $\langle j_{11},j_3,24\rangle$ | $-4j_{15}$ | $24j_{15}$, $\eta\kappa$ |
| $\langle j_7,2j_7,120\rangle$ | $j_{15}$ | $120j_{15}$, $\eta\kappa$ |
| $\langle j_3,j_{11},504\rangle$ | $-4j_{15}$ | $24j_{15}$, $\eta\kappa$ |

The fifth line is printed with the value 0, which contradicts the formula at the prime 3; [we corrected it](/corrections/adams_1966_bracket_j3_2j3_12/). A program of ours finds the other nine as printed. The element $\eta\kappa$ of stem 15 has e-invariant zero, so the formula cannot see it.

## Zeta and $E_8$

By Euler's formula $\zeta(1-2n)=-B_{2n}/2n$, the order $a_n$ is the denominator of $\zeta(1-2n)/2$. The numerators of the same values count exotic spheres, as told in
[the essay on them](/notes/exotic-spheres/). The values at $3,5,7,\dots$ appear elsewhere, in the motivic stems over $\mathbb{Z}$: see [the two halves of zeta](/notes/two-halves-of-zeta/).

The number 240 also counts the roots of the lattice $E_8$. The Eisenstein series of weight 4 has constant term $-B_4/8=1/240$. Scaled to constant term 1 it is $1+240q+\cdots$, and this is the theta series of
$E_8$, whose coefficient at $q$ counts the vectors of norm 2 ([Hopkins 2002](/refs/#ref-Hopkins2002ICM), §5.3 and §6). So both numbers come from $B_4=-1/30$. The atlas knows of no map from one to the other.

## The groups of order 2

In the stems $8k$ and $8k+1$, $k\ge1$, J is injective and its image is a summand $\mathbb{Z}/2$, generated by $\eta$ and $\eta^2$ times the generator of the image in stem $8k-1$. Adams found further elements $\mu$ in
the stems $8k+1$ and $8k+2$. They are not in the image of J, but real K-theory detects them
([Adams 1966](/refs/#ref-Adams1966), Theorems 1.1–1.4; [Ravenel 2003](/refs/#ref-Ravenel2003), Theorems 1.1.13 and 1.1.14). In stem 9 these two account for two of the three summands $\mathbb{Z}/2$.

## What comes from the circle

A framed manifold with a complex line bundle on it gives a new framed manifold, one dimension higher: the circle bundle. This is the *circle transfer*, a map $\pi_*^s(\Sigma\mathbb{CP}^\infty_+)\to\pi^s_*$. The Hopf fibration $S^3\to S^2$ gives $\nu$ in this way. Which other elements are circle bundles?

Becker and Schultz showed that everything in the image of the *complex* J-homomorphism $\pi_i(U)\to\pi^s_i$ is one [@Miller1982Bernoulli, Theorem 2.5, p. 441], but neither the generator of the image of J in stem $8k-1$ nor $\mu$ in stem $8k+1$, for $k\geq1$ [@Miller1982Bernoulli, Theorem 4.7 and Remark 4.8, p. 448].

| Stem | 1 | 3 | 7 | 9 | 11 | 15 | 17 | 19 |
|---|---|---|---|---|---|---|---|---|
| Class | $\eta$ | $\nu$ | $\sigma$ | $\mu$ | $\zeta$ | $\rho$ | $\bar\mu$ | $\bar\zeta$ |
| a circle bundle | yes | yes | only $2\sigma$ | no | yes | only $2\rho$ | no | yes |

The class stands for a generator of the image of J at the prime 2, except in the stems 9 and 17. That the stems $8k+3$ say yes is our step: there a generator of $\pi_{8k+3}(U)$ goes to a generator of $\pi_{8k+3}(O)$.

Miller found the reason in one line of numbers. On the first line of the Adams–Novikov spectral sequence the transfer hits a subgroup of index 2, except in the stems 1 and 3, where it hits everything [@Miller1982Bernoulli, Theorem 4.6, p. 448]. It is given by Bernoulli numbers, once more. They can be formed for every formal group in place of the exponential function, and the denominators of $B_n/n$ are never worse than the classical ones [@Miller1982Bernoulli, Theorem 1.3, p. 438]. How formal groups govern the stems is told in [the chromatic picture](/notes/the-chromatic-picture/).

## What the K-theory of the integers keeps

A finite set spans a free abelian group. As the stems are built from [finite sets and their permutations](/notes/permutations/), this gives a map $\pi^s_n\to K_n(\mathbb{Z})$ to the algebraic K-theory of the integers. What survives? Most of the answer is in a letter that Quillen wrote to Milnor in 1972 [@Quillen1976LetterMilnor, p. 5]. The whole answer is known today [@Mitchell1994LQ, Theorem 3.1, p. 182; @Weibel2013KBook, Ch. VI, Remark 2.1.3, p. 7, and Table 10.1.1, p. 60]:

| Stem | Classes | In $K_*(\mathbb{Z})$ | First groups $K_n(\mathbb{Z})$ |
|---|---|---|---|
| $8k+3$ | image of J, order $a$ | $\mathbb{Z}/a$, of index 2 in $\mathbb{Z}/2a$ | $\mathbb{Z}/48$, $\mathbb{Z}/1008$, $\mathbb{Z}/528$ |
| $8k+7$ | image of J, order $a$ | the whole group | $\mathbb{Z}/240$, $\mathbb{Z}/480$, $\mathbb{Z}/65520$ |
| $8k+1$, $8k+2$ | $\mu$, $\eta\mu$ | a summand $\mathbb{Z}/2$ | $\mathbb{Z}/2$ in degrees 1 and 2 |
| $8k$, $8k+1$, $k\geq1$ | image of J, order 2 | zero | |

Here $\mu=\eta$ for $k=0$. All other classes go to zero, because the map factors through the image of J taken together with the $\mu$ [@Mitchell1994LQ, p. 183]. So $K_*(\mathbb{Z})$ sees the regular part of the stems and nothing else.

Two of these lines Quillen could not decide. The letter leaves open if the image of J is a summand in the stems $8k+3$, and suspects that it dies in the stems $8k$ and $8k+1$. Lee and Szczarba (stem 3) and Browder showed the first to be false, and Waldhausen showed in 1982 that the suspicion was right [@Waldhausen1982Manifold, Corollary 3.6, p. 23; @Mitchell1994LQ, Theorem 3.1]. The proof goes through [matrices over the sphere](/notes/matrices-over-the-sphere/).

**Finite fields** already see most of it. Quillen had found their K-groups two years before, $K_{2i-1}(\mathbb{F}_q)=\mathbb{Z}/(q^i-1)$ and zero in even degrees $2i>0$ [@Quillen1971Cohomology, Theorem 1, p. 51]. On the stem $4n-1$ the map to $K_{4n-1}(\mathbb{F}_p)=\mathbb{Z}/(p^{2n}-1)$ is, up to sign, the complex e-invariant without its $p$-part [@Quillen1976LetterMilnor, pp. 5–7]. So we can compute how large the image of J remains over each field:

| Stem | image of J | $\mathbb{F}_2$ | $\mathbb{F}_3$ | $\mathbb{F}_5$ | $\mathbb{F}_7$ | $\mathbb{F}_{11}$ |
|---|---|---|---|---|---|---|
| 3 | 24 | 3 | 4 | 12 | 12 | 12 |
| 7 | 240 | 15 | 80 | 48 | 240 | 240 |
| 11 | 504 | 63 | 28 | 252 | 36 | 252 |
| 15 | 480 | 15 | 160 | 96 | 480 | 480 |
| 19 | 264 | 33 | 44 | 132 | 132 | 12 |

In the stems 7 and 15 one field is enough: $7^4-1=2400$ is divisible by 240, and $7^8-1$ by 480. In the stems $8k+3$ no finite field sees the element of order 2, for example $12\nu=\eta^3$ in stem 3. The integers do see it, through their embedding into the real numbers.

For the rings $\mathbb{Z}/p^n$ with $n\geq2$ the groups in even degrees need not vanish, unlike those of a finite field. Krause and Senger found where they do: for $i>0$ the group $K_{2i}(\mathbb{Z}/p^n)$ is not zero exactly if $p-1$ divides $i$ and $i\leq(p-1)p^{n-2}$ [@KrauseSenger2024, Theorem 1.2, p. 1]. For $\mathbb{Z}/4$ only $K_2$ is left, for $\mathbb{Z}/8$ only $K_2$ and $K_4$.

## Real, complex and other numbers

What do larger fields see? For $\mathbb{R}$ and $\mathbb{C}$ Suslin showed that K-theory agrees with that of the topological groups if one counts modulo a whole number [@Suslin1987Fields, Theorem 2.9, p. 230]. So $K_n(\mathbb{R})$ and $K_n(\mathbb{C})$ are the following groups, up to a huge rational vector space that comes in addition [@Suslin1987Fields, Corollary 2.9.2, p. 230]:

| $n$ modulo 8, $n\geq1$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| $K_n(\mathbb{R})$ | $0$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\mathbb{Q}/\mathbb{Z}$ | $0$ | $0$ | $0$ | $\mathbb{Q}/\mathbb{Z}$ |
| from $\mathbb{R}$ to $\mathbb{C}$ | | injective | $0$ | times 2 | | | | bijective |
| $K_n(\mathbb{C})$ | $0$ | $\mathbb{Q}/\mathbb{Z}$ | $0$ | $\mathbb{Q}/\mathbb{Z}$ | $0$ | $\mathbb{Q}/\mathbb{Z}$ | $0$ | $\mathbb{Q}/\mathbb{Z}$ |

These are the groups of Bott periodicity, shifted: each $\mathbb{Z}$ in the homotopy of $BO$ or $BU$ appears as $\mathbb{Q}/\mathbb{Z}$ one degree lower, and the two groups $\mathbb{Z}/2$ stay in the degrees 1 and 2. In the stems $4k-1$ the image of J goes to the fractions $\mathbb{Q}/\mathbb{Z}$, and "times 2" is the factor that the complex e-invariant loses in the stems $8k+3$ and the real one keeps. In stem 3, $\nu$ goes to an element of order 24 in $K_3(\mathbb{R})$ and of order 12 in $K_3(\mathbb{C})$ (from the table and the real e-invariant).

**Number fields.** Merkurjev and Suslin found $K_3$ of all of them [@MerkurjevSuslin1990K3, pp. 523 and 544]. Let $F$ have $r_1$ real and $r_2$ pairs of complex embeddings. Let $w$ be the largest $n$ for which every symmetry of $F(\zeta_n)$ over $F$ is its own inverse. Then

$$
K_3(F)\cong\begin{cases}\mathbb{Z}^{r_2}\oplus\mathbb{Z}/w&\text{if }r_1=0,\\ \mathbb{Z}^{r_2}\oplus(\mathbb{Z}/2)^{r_1-1}\oplus\mathbb{Z}/2w&\text{if }r_1>0.\end{cases}
$$

For $F=\mathbb{Q}$ the symmetries are the units modulo $n$, and the largest $n$ whose units all square to 1 is [24, as one can check by hand](/notes/why-24/#the-largest-number-whose-units-square-to-1). So $K_3(\mathbb{Q})=\mathbb{Z}/48$. A larger field has fewer symmetries, and $w$ can grow. For quadratic fields we computed:

| $F$ | $\mathbb{Q}$ | $\mathbb{Q}(\sqrt2)$ | $\mathbb{Q}(\sqrt3)$ | $\mathbb{Q}(\sqrt5)$ | $\mathbb{Q}(\sqrt{-1})$ | $\mathbb{Q}(\sqrt{-3})$ |
|---|---|---|---|---|---|---|
| $w$ | 24 | 48 | 24 | 120 | 24 | 24 |
| $K_3(F)$ | $\mathbb{Z}/48$ | $\mathbb{Z}/2\oplus\mathbb{Z}/96$ | $\mathbb{Z}/2\oplus\mathbb{Z}/48$ | $\mathbb{Z}/2\oplus\mathbb{Z}/240$ | $\mathbb{Z}\oplus\mathbb{Z}/24$ | $\mathbb{Z}\oplus\mathbb{Z}/24$ |

Only $\sqrt2$ and $\sqrt5$ enlarge $w$, because the field must lie in $\mathbb{Q}(\zeta_{16})$ or $\mathbb{Q}(\zeta_5)$. The groups double when there is a real embedding, because $\{-1,-1,-1\}$ is then not zero and can be halved. In the stems this is the relation $\eta^3=12\nu$.

## Where the classes are born

At an odd prime $p$, an element of order $p^t$ in the image of J exists already on $S^{2t+1}$ and not on $S^{2t}$ ([Gray 1969](/refs/#ref-Gray1969), Main Theorem 6.2; the second half is Hoffman's). Large order needs a large
sphere. This makes the bounds in the essay on [exponents](/notes/exponents/) sharp.

## What it leaves out

The first element outside the image of J is $\eta^2$ in stem 2. At the prime 3 it is $\beta_1$ in stem 10, at 5 the class $\beta_1$ in stem 38 and at 7 the one in stem 82
([Ravenel 2003](/refs/#ref-Ravenel2003), Theorem 1.1.14). The image of J is the regular part of the stems. What remains has no comparable formula.
