At an odd prime $p$ the stable stems are thin. The first $p$-torsion waits until stem $2p-3$, the first that is not in the [image of J](/notes/image-of-j/) until stem $2p(p-1)-2$, and the
Adams–Novikov spectral sequence has no differential before stem $2p^2(p-1)-2$. We read off the answer for $p=3$ up to stem 40.

Throughout, $p$ is odd and $q=2p-2$, so $q=4$ at 3.

## Why nothing happens before stem $2p-3$

Let $F$ be the fibre of the map $S^3\to K(\mathbb{Z},3)$ that is an isomorphism on $\pi_3$. It has the homotopy groups of $S^3$ from $\pi_4$ on. A short computation with the cohomology of
$K(\mathbb{Z},2)=\mathbb{CP}^\infty$ gives $H_{2m}(F)=\mathbb{Z}/m$ for $m>1$, first divisible by $p$ at $m=p$, and zero in the other positive degrees [@Ravenel2003, Lemma 1.2.3]. By the Hurewicz theorem at $p$, the first
$p$-torsion of $S^3$ is a $\mathbb{Z}/p$ in $\pi_{2p}(S^3)$ [@Ravenel2003, Corollary 1.2.4], and $2p=3+(2p-3)$.

Serre proved that the stem is the same on every sphere from $S^3$ on: for $n\ge3$ the $p$-primary torsion of $\pi_{n+k}(S^n)$ is zero for $0<k<2p-3$ and cyclic, not zero, for $k=2p-3$ [@Serre1951, Ch. V, Proposition 5]. [A note](/notes/serre_odd_primes_even_and_odd_spheres/)
compares the odd torsion of other spheres with that of $S^3$. From here on all stems are stable.

## Odd spheres that are loop spaces

At the prime 2 only $S^1$, $S^3$ and $S^7$ have a multiplication, and of these only $S^1$ and $S^3$ are loop spaces. This is where [Hopf invariant one](/notes/hopf-fibrations/) stops. At an odd prime the list never ends. Complete the spheres at $p$; then [@Sullivan2005Geometric, p. 103]

$$
S^{2n-1}\text{ is a loop space}\iff n\text{ divides }p-1 .
$$

| Sphere | is a loop space at the odd primes | the first ones |
|---|---|---|
| $S^3$ | all | 3, 5, 7, 11 |
| $S^5$ | $p\equiv1$ modulo 3 | 7, 13, 19, 31 |
| $S^7$ | $p\equiv1$ modulo 4 | 5, 13, 17, 29 |
| $S^9$ | $p\equiv1$ modulo 5 | 11, 31, 41, 61 |
| $S^{11}$ | $p\equiv1$ modulo 6 | 7, 13, 19, 31 |
| $S^{13}$ | $p\equiv1$ modulo 7 | 29, 43, 71, 113 |

The construction is short [@Sullivan2005Geometric, pp. 104–105]. If $n$ divides $p-1$, the $p$-adic integers contain the $n$-th roots of unity. These act on the space $K(\mathbb{Z}_p,2)$, the completion of $\mathbb{CP}^\infty$, whose cohomology modulo $p$ is a polynomial ring on a class $x$ of degree 2. The invariants are the polynomials in $x^n$. Since $n$ is prime to $p$, the completed quotient $B$ has
exactly these as its cohomology: a polynomial ring on one class of degree $2n$. So its loop space has the homology of $S^{2n-1}$, and is this sphere. For $n=2$, $B$ is the completion of $\mathbb{HP}^\infty$.

The homotopy groups move by one: the $p$-parts of $\pi_i(S^{2n-1})$ are those of $\pi_{i+1}(B)$, a space made from $\mathbb{CP}^\infty$ and a finite cyclic group. That no other $n$ works needs operations in cohomology, and for the last step the ones that Adams used for Hopf invariant one, at an odd prime.

## The page for $p=3$

The [Adams–Novikov spectral sequence](/techniques/adams_novikov_spectral_sequence/) starts from groups $E_2^{s,t}$ that algebra can compute. A class in $E_2^{s,t}$ lies in stem $t-s$, and $s$ is its line. They vanish unless $q$ divides $t$.
A differential $d_r$ lowers the stem by 1 and raises the line by $r$, so $r\equiv1$ modulo $q$, and the first possible one is $d_{2p-1}$ [@Ravenel2003, Proposition 4.4.2].

At $p=3$ this is the whole page in the stems 1 to 40, with the stems in brackets [@Ravenel2003, Theorem 4.4.20 and Figure 1.2.19]. [Our own computation](/ext/odd/3/), which covers the lines from 2 on, agrees.
The class $\beta_{m/j}$ on line 2 is made from the power $v_2^m$ modulo $p$ and $v_1^j$, where $v_1$ and $v_2$ are polynomial generators of degrees $q$ and $(p+1)q$. Its stem is $(m(p+1)-j)q-2$, and $\beta_m$ means $\beta_{m/1}$ [@Ravenel2003, Definitions 1.3.14 and 1.3.19].

| Line | Classes |
|---|---|
| 1 | one cyclic group in each stem $4t-1$: 3, 7, 11, …, 39 |
| 2 | $\beta_1$ (10), $\beta_2$ (26), $\beta_{3/3}$ (34), $\beta_{3/2}$ (38) |
| 3 | $\alpha_1\beta_1$ (13), $\alpha_1\beta_2$ (29), $\alpha_1\beta_{3/3}$ (37) |
| 4 | $\beta_1^2$ (20), $\beta_1\beta_2$ (36) |
| 5 | $\alpha_1\beta_1^2$ (23), $\alpha_1\beta_1\beta_2$ (39) |
| 6 | $\beta_1^3$ (30) |
| 7 | $\alpha_1\beta_1^3$ (33) |
| 8 | $\beta_1^4$ (40) |

Line 1 is the image of J. Its group in stem $qt-1$ has order $p$ times the power of $p$ in $t$, and all of it survives [@Ravenel2003, Theorems 5.2.6 and 5.3.7]. Every class on the
other lines generates a $\mathbb{Z}/3$.

## From the page to the groups

We follow Ravenel, who treats every odd $p$ up to stem $(p^2+p)q$ [@Ravenel2003, pp. 134–137]. Every differential starts on line 2 or higher. It climbs at least 5 lines, to line 7 or higher, where the table has only two classes. For $\beta_1^4$ the source would be
in stem 41, where lines 2 and higher are empty. For $\alpha_1\beta_1^3$ it would be in stem 34, where the only class is $\beta_{3/3}$.

Toda showed that $\alpha_1x^p=0$ for every stable element $x$ of order $p$. Hence $\alpha_1\beta_1^3=0$, so the class is hit [@Ravenel2003, Theorem 4.4.22 and p. 137]:

$$
d_5(\beta_{3/3})=\pm\alpha_1\beta_1^3.
$$

Everything else survives. Only the stems 23 and 39 hold two groups, and there the image of J is a direct summand [@Ravenel2003, p. 5]. So the 3-primary parts are:

| Stem | 3-primary part |
|---|---|
| 3, 7, 15, 19, 27, 31 | $\mathbb{Z}/3$, image of J |
| [11](/classical-stable/stem/11/) ($t=3$) | $\mathbb{Z}/9$, image of J |
| [35](/classical-stable/stem/35/) ($t=9$) | $\mathbb{Z}/27$, image of J |
| [10](/classical-stable/stem/10/), 13, 20, 26, 29, 30, 36, 37, 38, 40 | $\mathbb{Z}/3$, not in the image of J |
| [23](/classical-stable/stem/23/) | $\mathbb{Z}/9\oplus\mathbb{Z}/3$ |
| [39](/classical-stable/stem/39/) | $\mathbb{Z}/3\oplus\mathbb{Z}/3$ |
| all others from 1 to 40 | 0 |

They agree with [the atlas's table](/classical-stable/). Up to stem 45 the classical Adams spectral sequence has 31 differentials [@Ravenel2003, p. 10], against two here: the one above and its product with $\beta_1$, from stem 44.

The product with $\beta_1^2$ follows from stem 54, new differentials from stem 57 on [@Ravenel2003, pp. 278–280]. [A note](/notes/three_primary_classes_stems_31_80/) lists what survives to stem 80.

## The families, and their conditions on $p$

The families $\alpha$, $\beta$, $\gamma$ lie on the lines 1, 2 and 3. Whether a class survives to give a stable element depends on $p$.

| Class, for $t\ge1$ | Stem | Survives |
|---|---|---|
| $\alpha_t$ | $tq-1$ | for all odd $p$ and all $t$ [@Ravenel2003, Theorem 1.3.11] |
| $\beta_t$ | $t(p+1)q-q-2$ | for $p\ge5$ and all $t$ [@Ravenel2003, Theorem 1.3.15] |
| $\beta_t$ at $p=3$ | $16t-6$ | exactly for $t\equiv0,1,2,3,5,6$ modulo 9 [@BelmontShimomura2022, pp. 1–2] |
| $\gamma_t$ | $t(p^2+p+1)q-(p+2)q-3$ | for $p\ge7$ and all $t$; at $p=5$ not for $t=3$ [@Ravenel2003, Theorems 1.3.18 and 7.6.1] |

All have order $p$.

At $p=3$ the $\beta_t$ should come every 16 stems: 10, 26, 42, 58, 74, 90. All but 58 are in Ravenel's list [@Ravenel2003, Table A3.4]: $\beta_4$ supports a $d_5$
[@Ravenel2003, p. 280], and [stem 58](/classical-stable/stem/58/) has no 3-torsion.

The condition comes from a finite complex with four cells, $V(1)$. Its homotopy contains a class $v_2$. For $p\ge5$ it has a multiplication, so multiplying by $v_2$ is a self-map, whose $t$-th power gives $\beta_t$. At 3 there is no such multiplication
[@Ravenel2003, pp. 178–180]. But a self-map plays the part of the ninth power [@Ravenel2003, Theorem 5.5.3]. It gives $t\equiv0,1,2,5,6$ modulo 9. The case $t\equiv3$, and that $t\equiv4,7,8$ fail, are separate results
[@BelmontShimomura2022, p. 2]. More on periods is in [the chromatic picture](/notes/the-chromatic-picture/).

## Easier for longer

For every odd $p$, a differential ends on line $2p+1$ or higher, and the first class there is $\alpha_1\beta_1^p$, in stem $p^2q-3$. We read this off Theorem 4.4.20 and checked it in [our tables](/ext/odd/) for the primes 3 to 23. It is
hit by $\beta_{p/p}$, one stem higher.

| $p$ | First torsion, $\alpha_1$ | First outside J, $\beta_1$ | First differential, from $\beta_{p/p}$ |
|---|---|---|---|
| 3 | 3 | 10 | 34 |
| 5 | 7 | 38 | 198 |
| 7 | 11 | 82 | 586 |

In the positive stems below $p^2q-3$ no differential is possible, and each stem holds at most one class off line 1 (our check, same primes). So the answer is the image of J, and a $\mathbb{Z}/p$ for each class $\beta_1^j\beta_i$ and $\alpha_1\beta_1^j\beta_i$ with $i\le p-1$. [A note](/notes/odd_torsion_outside_image_of_j/) lists the first of them.

Ravenel's tables end at stem 108 for $p=3$ and 999 for $p=5$ [@Ravenel2003, Tables A3.4 and A3.5]. At 3 [from stem 109 on](/ext/odd/3/#stem-109) the atlas has mostly upper bounds.
