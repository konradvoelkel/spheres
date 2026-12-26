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

## Where the classes are born

At an odd prime $p$, an element of order $p^t$ in the image of J exists already on $S^{2t+1}$ and not on $S^{2t}$ ([Gray 1969](/refs/#ref-Gray1969), Main Theorem 6.2; the second half is Hoffman's). Large order needs a large
sphere. This makes the bounds in the essay on [exponents](/notes/exponents/) sharp.

## What it leaves out

The first element outside the image of J is $\eta^2$ in stem 2. At the prime 3 it is $\beta_1$ in stem 10, at 5 the class $\beta_1$ in stem 38 and at 7 the one in stem 82
([Ravenel 2003](/refs/#ref-Ravenel2003), Theorem 1.1.14). The image of J is the regular part of the stems. What remains has no comparable formula.
