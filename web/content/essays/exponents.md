A sphere has infinitely many homotopy groups, but at a given prime $p$ the orders of their elements do not grow without bound. On a fixed sphere some power of $p$ kills all $p$-primary torsion, and
at odd primes the smallest such power is known.

## Finite groups

Serre proved in 1951 that $\pi_i(S^n)$ is finite for $i>n$, except for $\pi_{4m-1}(S^{2m})$, which is $\mathbb{Z}$ plus a finite group ([Serre 1951](/refs/#ref-Serre1951), Ch. V, Proposition 5). So one can take the groups one prime at a
time.

A prime $p$ appears late. For $n\ge3$ the $p$-primary part of $\pi_{n+k}(S^n)$ is zero for $k<2p-3$, and it is cyclic and nonzero for $k=2p-3$. The first 3-torsion is in stem 3, the first 5-torsion in stem 7, the first 7-torsion in stem 11.

## Odd primes

The $p$-exponent of $S^{2n+1}$ is the largest order of a $p$-primary element in any of its homotopy groups. For odd $p$ it is

$$
p^n.
$$

On $S^3$ no element has order 9 or 25, however far one goes. On $S^5$ there is order 9 but not 27.

The upper bound is due to Cohen, Moore and Neisendorfer for $p>3$ ([1979](/refs/#ref-CohenMooreNeisendorfer1979DoubleSuspension), Corollary 1.3) and to Neisendorfer for $p=3$
([1981](/refs/#ref-Neisendorfer1981), Corollary 4-3). The case of $S^3$ is [Selick's](/refs/#ref-Selick1978). The idea fits in a few lines. The double suspension goes $E^2\colon S^{2n-1}\to\Omega^2S^{2n+1}$. After localizing at $p$ they construct a
map back, $\pi\colon\Omega^2S^{2n+1}\to S^{2n-1}$, such that $E^2\circ\pi$ is multiplication by $p$. So $p$ times any element of $\pi_i(S^{2n+1})$ is a double suspension from $S^{2n-1}$, where by induction $p^{n-1}$ kills everything. Hence $p^n$ kills
$\pi_i(S^{2n+1})$.

The bound is attained. The [image of J](/notes/image-of-j/) contains an element of order $p^n$ that exists already on $S^{2n+1}$ ([Gray 1969](/refs/#ref-Gray1969), Main Theorem 6.2). In the tables of the atlas:

| Sphere | $p=3$ | $p=5$ |
|---|---|---|
| $S^3$ | 3 in $\pi_6(S^3)$ | 5 in $\pi_{10}(S^3)$ |
| $S^5$ | 9 in $\pi_{16}(S^5)$ | 25 in $\pi_{44}(S^5)$ |
| $S^7$ | 27 in $\pi_{42}(S^7)$ | |

Even spheres need no separate treatment, since at odd primes the groups of $S^{2n}$ are those of $S^{2n-1}$, one degree lower, and of $S^{4n-1}$.

## The prime 2

At 2 the answer is not known in general. James proved that passing from $S^{2n-1}$ to $S^{2n+1}$ multiplies the exponent by at most 4 ([James 1957](/refs/#ref-James1957), Corollary 1.22). Selick improved the factor to 2 for even $n$
([Selick 1984](/refs/#ref-Selick1984), Theorem 1). Barratt and Mahowald conjectured the factors 4, 2, 1, 2 for $n\equiv1,2,3,0\pmod4$, and Mahowald showed that elements of these orders exist.

| | $S^3$ | $S^5$ | $S^7$ | $S^9$ |
|---|---|---|---|---|
| James's bound | 4 | 16 | 64 | 256 |
| with Selick's factor | 4 | 8 | 32 | 64 |
| conjectured, and attained | 4 | 8 | 8 | 16 |

By these results the exponent is known on $S^3$ and $S^5$ and lies between the last two rows on $S^7$ and $S^9$. The table uses only the papers cited here, and the atlas has not searched for later improvements.

## The groups $\operatorname{Sp}(n)$

The same question can be asked for the groups that act on spheres. For $\operatorname{Sp}(n)$ at the prime 2 there is a formula. Bendersky, Davis and Mahowald computed the *periodic* part of the homotopy groups, the part that $v_1$, the class behind Bott periodicity, acts on invertibly
[@BenderskyDavisMahowald1995, Theorem 1.5, p. 321]. In degree $4k-2$ it is

$$
\mathbb{Z}/2^{e(k,n)}\quad\text{for odd }k,\qquad \mathbb{Z}/2^{e(k,n)}\oplus(\mathbb{Z}/2)^{\lfloor\log_2(4n/3)\rfloor}\quad\text{for even }k .
$$

The number $e(k,n)$ comes from an elementary formula, for $k>n$ [@BenderskyDavisMahowald1995, (1.3) and (1.4), p. 320]. Let $\nu$ be the exponent of 2 in a rational number, and $\varepsilon_m$ the remainder of $m$ modulo 2. Then

$$
e(k,n)=\varepsilon_{k-1}+\min_{n<j\leq k}\bigl(\nu(c_{k,j})-\varepsilon_{k-j}\bigr),\qquad
c_{k,j}=\frac1j\sum_{i=0}^{j-1}(-1)^i\binom{2j}{i}(j-i)^{2k}.
$$

The periodic group is a direct summand of some homotopy group, not of the one in its own degree [@BenderskyDavisMahowald1995, p. 320]. Yet in the [table of $\operatorname{Sp}(n)$](/sp/) the cyclic group of exactly this order is a summand in all 20 places that we could compare (our comparison):

| $2^{e(k,n)}$ in degree | 10 | 14 | 18 | 22 | 26 | 30 | 34 |
|---|---|---|---|---|---|---|---|
| $\operatorname{Sp}(2)$ | 8 | 16 | 8 | 32 | 8 | | |
| $\operatorname{Sp}(3)$ | | 32 | 16 | 32 | 128 | | |
| $\operatorname{Sp}(4)$ | | | 128 | 128 | 128 | 256 | |
| $\operatorname{Sp}(5)$ | | | | 512 | 128 | 1024 | 256 |
| $\operatorname{Sp}(6)$ | | | | | 1024 | 4096 | 2048 |

The first number of each row is known from Bott periodicity: it is the 2-part of $(2n+1)!$ for even $n$ and of $2\,(2n+1)!$ for odd $n$. The summands $\mathbb{Z}/2$ are often missing in low degrees: $\pi_{14}(\operatorname{Sp}(2))$ has none at 2, and the formula has one.

So the 2-exponent of $\operatorname{Sp}(n)$ is at least the largest $e(k,n)$. For $n=1,\dots,7$ this gives elements of order $2^2,2^5,2^7,2^{12},2^{13},2^{16},2^{20}$, and for every $n$ an element of order at least $2^{2n-1}$ [@BenderskyDavisMahowald1995, Corollary 5.4 and Theorem 5.5, p. 369].

## The stable stems have no exponent

All this is for a fixed sphere. In the stable stems the orders are unbounded, because the image of J contains cyclic groups of order $p^{t}$ for every $t$. An element of large order only needs a large sphere to live on.
