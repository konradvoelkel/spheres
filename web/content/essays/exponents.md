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

## The stable stems have no exponent

All this is for a fixed sphere. In the stable stems the orders are unbounded, because the image of J contains cyclic groups of order $p^{t}$ for every $t$. An element of large order only needs a large sphere to live on.
