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
([Selick 1984](/refs/#ref-Selick1984), Theorem 1). Barratt and Mahowald conjectured the exact value: on $S^{2n+1}$ with $n\geq3$ it is $2^n$ for $n\equiv0,3\pmod4$ and $2^{n-1}$ for $n\equiv1,2\pmod4$ [@DavisMahowald1989, p. 49]. Elements of these orders exist: they come from the [image of J](/notes/image-of-j/).

A sharper statement is behind James's factor. Four times any element of 2-power order in $\pi_i(S^{2n+1})$ is a double suspension from $S^{2n-1}$, just as $p$ times any element is for odd $p$. There is even a map $\Omega^2S^{2n+1}\to S^{2n-1}$ that does this for all $i$ at once [@Theriault2008, Theorem 1.4, p. 3].

| | $S^3$ | $S^5$ | $S^7$ | $S^9$ | $S^{11}$ | $S^{13}$ | $S^{15}$ |
|---|---|---|---|---|---|---|---|
| James's bound | 4 | 16 | 64 | 256 | 1024 | 4096 | 16384 |
| with Selick's factor | 4 | 8 | 32 | 64 | 256 | 512 | 2048 |
| conjectured, and attained | 4 | 8 | 8 | 16 | 16 | 32 | 128 |

By these results the exponent is known on $S^3$ and $S^5$ and lies between the last two rows on the other spheres. (Selick states the conjecture with factors that give 64 and 128 on $S^{11}$ and $S^{13}$, and this page followed that until December 2026. See [the correction](/corrections/selick_1984_barratt_mahowald_scheme/).) The [periodic part](/notes/the-part-that-repeats/#the-prime-2) of the groups has the orders of the last row as well, from $S^7$ on. The table uses only the papers cited here, and the atlas has not searched for later improvements.

## Two cells instead of one

Glue a cell to a sphere by a map of degree $q$. The result is a *Moore space*, $P^{m}(q)=S^{m-1}\cup_q e^{m}$. Its homology is killed by $q$, so one might expect the same of its homotopy groups. That is wrong:

- For a prime $p>3$ the group $\pi_{2p^kn-1}(P^{2n+1}(p^r))$ contains $\mathbb{Z}/p^{r+1}$ as a direct summand, for all $n>1$, $k>0$ [@CohenMooreNeisendorfer1979Torsion, Theorem 1.4, p. 123]. The first case is $\mathbb{Z}/25$ in $\pi_{19}(P^5(5))$.
- At the prime 2 there is $\mathbb{Z}/8$ in $\pi_{11}(P^5(4))$ and then in every eighth group [@AmelotteCohenLuo2023, Theorem 6.6, p. 20].

At 2 an example can be done by hand (our own computation). The group $\pi_7(S^4)$ is $\mathbb{Z}\nu_4\oplus\mathbb{Z}/4\,E\nu'$ at 2, and the Whitehead square is $[\iota_4,\iota_4]=\pm(2\nu_4-E\nu')$ [@Toda1962, (5.8), p. 43]. In $P^5(d)=S^4\cup_de^5$ the map $d\iota_4$ becomes trivial. So everything of the form $(d\iota_4)\circ x$ dies, and also $[d\iota_4,\iota_4]=d[\iota_4,\iota_4]$.
[A map of degree $d$](/notes/from-unstable-to-stable/) sends $\nu_4$ to $d^2\nu_4-\binom d2E\nu'$ and $E\nu'$ to $dE\nu'$. These are all the relations: by the theorem of Blakers and Massey, $\pi_8(P^5(d),S^4)$ is generated by the image of $\pi_7(S^4)$ on the cell and the relative Whitehead product of the cell with $\iota_4$. What is left of $\pi_7(S^4)$, at the prime 2:

| $d$ | in $\pi_7(P^5(d))$ | order of $\nu_4$ |
|---|---|---|
| 2 | $\mathbb{Z}/4$ | 4 |
| 4 | $\mathbb{Z}/8\oplus\mathbb{Z}/2$ | 8 |
| 8 | $\mathbb{Z}/16\oplus\mathbb{Z}/4$ | 16 |

So the Hopf map $\nu_4$ has order $2d$ in a space made from a sphere by killing $d$. The reason is the square in $d^2\nu_4$ together with the 2 in the Whitehead product.

For $p>3$ the exponent of $P^m(p^r)$ is exactly $p^{r+1}$ [@AmelotteCohenLuo2023, p. 1]. Does every finite simply connected complex have an exponent, if only finitely many of its homotopy groups are infinite? [Moore's conjecture](/open/#problem-moore_conjecture) said yes. By two preprints of December 2026 the answer is no. For $r\ge11$ the space
$P^4(3^r)\wedge\mathbb{HP}^2$, with only four cells beside the base point, has finite homotopy groups with elements of order $3^a$ for every $a$ [@HuangLiWuYang2026, Theorem 1.1 and Example 1.3; @IoninKuzminskiyMikhailovSemidetnov2026, Theorem 1.1, with six cells]. We have not checked the proofs. So the exponents of spheres and of Moore spaces are not a matter of course.

**How far can suspensions be trusted?** Suppose that a space $X=\Sigma^2Z$ is "killed by $q=p^r$" in the strongest sense: $q$ times the identity map $X\to X$ is trivial. Then every element of $\pi_i(X)$ that is a suspension is killed by $q$. For the other elements Barratt conjectured a loss of one factor only: $p\,q$ kills all homotopy groups. Moore spaces $P^m(p^r)$ with $p>3$ behave like this, and the table above shows why one factor is needed at 2. In December 2026 three preprints refuted the conjecture (the third is [@HuangWuYang2026, Theorem 1.3, p. 2]). For $X=P^{21}(4)\wedge\mathbb{HP}^2$ four times the identity is trivial, but $\pi_{102}(X)$ has elements of order 16 [@IoninKuzminskiyMikhailovSemidetnov2026Barratt, Theorem, p. 1]. For every prime $p$ there is an $X$ with four cells and no bound at all [@HuangLiWuYang2026Barratt, Theorem 1.1, p. 2]. The authors of the first say that their proof has been verified in Lean. We have checked neither the proofs nor the Lean code.

## Points in space, and bundles

The exponent of a sphere also counts copies of a vector bundle. Take $k$ distinct points in $\mathbb{R}^n$, without an order. As they move and change places, the $k$ coordinate lines of $\mathbb{R}^k$ are permuted, and this is a bundle of dimension $k$ over the space of all such configurations. How many copies must one add up until the sum is stably trivial? For $n$ not divisible by 4 the smallest number is [@CohenCohenKuhnNeisendorfer1983, Theorem 1.1, p. 48]

$$
\phi_{n,k}=2^{\rho(n-1)}\prod_{3\le p\le k}p^{\lfloor (n-1)/2\rfloor},
$$

where $p$ runs over the odd primes and $\rho(m)$ counts the numbers from 1 to $m$ that are 0, 1, 2 or 4 modulo 8. If 4 divides $n$, it is this number or twice it.

| $\phi_{n,k}$ | $k=2$ | $k=3,4$ | $k=5,6$ |
|---|---|---|---|
| $n=2$ | 2 | 2 | 2 |
| $n=3$ | 4 | 12 | 60 |
| $n=5$ | 8 | 72 | 1800 |
| $n=6$ | 8 | 72 | 1800 |
| $n=7$ | 8 | 216 | 27000 |

Two theorems about spheres meet in this formula. For $k=2$ the space is $\mathbb{RP}^{n-1}$ up to homotopy, and the number is the one from Adams's theorem on vector fields. For odd $n$ the odd factor $p^{(n-1)/2}$ is the exponent of $S^n$ from the section above: what bounds the order of an element bounds the number of copies.

(For $\operatorname{SU}(n)$ at odd primes see [The part that repeats](/notes/the-part-that-repeats/#the-groups-operatorname-su-n).)

## Lie groups at odd primes

Away from a few small primes a compact Lie group is, prime by prime, put together from odd spheres. For a prime $p$ that is large for the group it is simply their product, and the exponent is that of the largest sphere. For the exceptional groups Davis and Theriault collected what is known at odd primes [@DavisTheriault2008, Table 1, p. 198]. An entry $e$ means that $p^e$ is the largest order of a $p$-primary element in the homotopy groups. Several numbers mean that the paper leaves these possibilities.

| group | largest sphere | $p=3$ | $p=5$ | $p=7$ | $p=11$ | $p=13$ | $p=17$ | $p=19,23$ | $p=29$ | $p\geq31$ |
|---|---|---|---|---|---|---|---|---|---|---|
| $G_2$ | $S^{11}$ | 6 | 6 | 5 | 5 | 5 | 5 | 5 | 5 | 5 |
| $F_4$, $E_6$ | $S^{23}$ | 12 | 11, 12 | 11, 12 | 12 | 11 | 11 | 11 | 11 | 11 |
| $E_7$ | $S^{35}$ | – | 18–20 | 17–19 | 17, 18 | 17, 18 | 18 | 17 | 17 | 17 |
| $E_8$ | $S^{59}$ | – | 30, 31 | 29–32 | 29, 30 | 29, 30 | 29, 30 | 29, 30 | 30 | 29 |

On the right stands the exponent $n$ of the largest sphere $S^{2n+1}$. It goes up by one at the last prime where the group is not a product of spheres. This is the prime for which the largest sphere is attached to $S^3$ by the first element of order $p$, in the stem $2p-3$ (our remark): the sphere $S^{59}$ is tied to $S^3$ in the stem 55, and $55=2\cdot29-3$.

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

The periodic group is a direct summand of some homotopy group, not of the one in its own degree [@BenderskyDavisMahowald1995, p. 320]. Yet in the [table of $\operatorname{Sp}(n)$](/classical-sp/) the cyclic group of exactly this order is a summand in all 20 places that we could compare (our comparison):

| $2^{e(k,n)}$ in degree | 10 | 14 | 18 | 22 | 26 | 30 | 34 |
|---|---|---|---|---|---|---|---|
| $\operatorname{Sp}(2)$ | 8 | 16 | 8 | 32 | 8 | | |
| $\operatorname{Sp}(3)$ | | 32 | 16 | 32 | 128 | | |
| $\operatorname{Sp}(4)$ | | | 128 | 128 | 128 | 256 | |
| $\operatorname{Sp}(5)$ | | | | 512 | 128 | 1024 | 256 |
| $\operatorname{Sp}(6)$ | | | | | 1024 | 4096 | 2048 |

The first number of each row is known from Bott periodicity: it is the 2-part of $(2n+1)!$ for even $n$ and of $2\,(2n+1)!$ for odd $n$. The summands $\mathbb{Z}/2$ are often missing in low degrees: $\pi_{14}(\operatorname{Sp}(2))$ has none at 2, and the formula has one.

So the 2-exponent of $\operatorname{Sp}(n)$ is at least the largest $e(k,n)$. For $n=1,\dots,7$ this gives elements of order $2^2,2^5,2^7,2^{12},2^{13},2^{16},2^{20}$, and for every $n$ an element of order at least $2^{2n-1}$ [@BenderskyDavisMahowald1995, Corollary 5.4 and Theorem 5.5, p. 369].

For $\operatorname{SU}(n)$ there is a formula of the same kind [@BenderskyDavis1992, Theorem 1.1, p. 466]. In the [table of $\operatorname{SU}(n)$](/classical-su/) its cyclic group is a summand in all 74 places that we could compare. So $\operatorname{SU}(n)$ has an element of order $2^m$ in some degree, with $m=2,4,6,7,8,11,12$ for $n=3,\dots,9$. The paper prints 8 for $n=6$; see the [correction](/corrections/bendersky_davis_1992_exponents/).

## The stable stems have no exponent

All this is for a fixed sphere. In the stable stems the orders are unbounded, because the image of J contains cyclic groups of order $p^{t}$ for every $t$. An element of large order only needs a large sphere to live on. How fast can the orders grow? Mathew shows that every element of 2-power order in the stems $1$ to $n$ is killed by $2^{\lceil n/2\rceil+3}$, and for odd $p$ by $p^{\lceil(n+3)/(2p-2)\rceil+1}$ [@Mathew2016, Theorem 2.8, p. 4]. In our tables the orders stay far below these bounds. But they are the right size for another question. If one asks for the power of $p$ that kills all these stems *at once*, as one spectrum, then at least $2^{\lfloor(n-1)/2\rfloor}$ is needed, and $p^{\lfloor(n-1)/(2p-2)\rfloor}$ for odd $p$.
