The [table of the exceptional groups](/classical-exceptional/) has long gaps at the start and irregular finite groups after them. Up to finite groups, $G$ is a product of odd spheres, and this places
the copies of $\mathbb{Z}$. The gaps come from the cohomology of the loop space $\Omega G$. The finite groups come from fibrations over spheres, and at large primes from the spheres alone. We work out
$\pi_5$ to $\pi_9$ of $G_2$ and then look at its split motivic form.

Here $G$ is the compact, simply connected group of type $G_2$, $F_4$, $E_6$, $E_7$ or $E_8$.

## Where the copies of $\mathbb{Z}$ are

The rational cohomology of $G$ is an exterior algebra on classes of odd degrees $d_1<d_2<\dots$, as many as the rank [@MimuraToda1991, Ch. VI, Theorem 5.10, p. 347]. By Serre's theory modulo finite groups, the rank of $\pi_i(G)$ is the
number of $d_j$ equal to $i$ [@KachiNagoya1968, §1, p. 109].

| $G$ | Degrees $d_j$ | Regular primes |
|---|---|---|
| $G_2$ | 3, 11 | $p\geq7$ |
| $F_4$ | 3, 11, 15, 23 | $p\geq13$ |
| $E_6$ | 3, 9, 11, 15, 17, 23 | $p\geq13$ |
| $E_7$ | 3, 11, 15, 19, 23, 27, 35 | $p\geq19$ |
| $E_8$ | 3, 15, 23, 27, 35, 39, 47, 59 | $p\geq31$ |

A prime $p$ is regular for $G$ if $G$ is $p$-equivalent to the product of the spheres $S^{d_j}$ (a map between them is an isomorphism on mod $p$ homology); the last column is in [@MimuraToda1970, §4, p. 334]. At such primes the $p$-torsion of $G$ is that of these spheres. For
example, $\pi_{14}(G_2)=\mathbb{Z}/168\oplus\mathbb{Z}/2$ contains a $\mathbb{Z}/7$, and this is the first 7-torsion of $S^3$, in stem $2\cdot7-3=11$.

## Why the first groups vanish

For all five groups $\pi_1=\pi_2=0$ and $\pi_3=\mathbb{Z}$. Then nothing follows until degree 6, 8, 9, 11 and 15 respectively [@MimuraToda1991, Ch. VI, Theorems 7.12, 7.15 and 7.19 with Remark 7.12′, pp. 360–363].

By a theorem of Bott, $\Omega G$ has cohomology only in even degrees, without torsion [@MimuraToda1991, Ch. VI, Theorem 4.16, p. 334]. A generator $y\in H^2(\Omega G)$ is a map
$\Omega G\to\mathbb{CP}^\infty$. As long as each $y^k$ generates $H^{2k}(\Omega G)$, this map is an isomorphism on cohomology, and $\Omega G$ has no homotopy there except $\pi_2=\mathbb{Z}$. Since $\pi_{i+1}(G)=\pi_i(\Omega G)$, this is the gap.

For our groups the gap ends in one of two ways. We read this off the relative Hurewicz theorem for $y$ (our own step); the cohomology is in [@MimuraToda1991, Ch. VI, Theorems 7.11, 7.14 and 7.18, pp. 360–363].

- **A new class appears** while $y^k$ is still part of a basis. For $E_6$, $E_7$, $E_8$ this happens in degree 8, 10 and 14 of $\Omega G$. It gives the second $\mathbb{Z}$, in $\pi_9$, $\pi_{11}$ and $\pi_{15}$.
- **A power of $y$ becomes divisible.** If $H^{2k}(\Omega G)$ is still $\mathbb{Z}$, but $y^k$ is $d>1$ times a generator for the first time, then $\pi_{2k}(G)=\mathbb{Z}/d$. We read the divisibility off the known groups: $\pi_6(G_2)=\mathbb{Z}/3$ means that $y^3$ is 3 times a generator, $\pi_8(F_4)=\mathbb{Z}/2$ that $y^4$ is
  twice one. For $S^3$ in place of $G$, $y^2$ is twice a generator, and $\pi_4(S^3)=\mathbb{Z}/2$.

## $G_2$ from a fibration

$G_2$ is the automorphism group of the [octonions](/notes/hopf-fibrations/). It acts transitively on the unit sphere $S^6$ of the imaginary ones, and the stabilizer of a point is $\operatorname{SU}(3)$. So there is a [long exact sequence](/maps/#sequence-g2_fibration)

$$
\cdots\to\pi_{i+1}(S^6)\xrightarrow{\Delta}\pi_i(\operatorname{SU}(3))\to\pi_i(G_2)\to\pi_i(S^6)\xrightarrow{\Delta}\pi_{i-1}(\operatorname{SU}(3))\to\cdots
$$

[@Mimura1967, (6.1), p. 159]. The groups of [$\operatorname{SU}(3)$](/classical-su/) and [$S^6$](/classical-unstable/s/6/) are in the atlas. $\pi_i(G_2)$ is an extension of the kernel of $\Delta$ in row $i$ by the cokernel of $\Delta$ in row $i+1$. We put the table together by hand; Mimura works one prime at a time.

| $i$ | $\pi_i(\operatorname{SU}(3))$ | $\pi_i(S^6)$ | $\Delta\colon\pi_i(S^6)\to\pi_{i-1}(\operatorname{SU}(3))$ | $\pi_i(G_2)$ |
|---|---|---|---|---|
| 5 | $\mathbb{Z}$ | $0$ | | $0$ |
| 6 | $\mathbb{Z}/6$ | $\mathbb{Z}$ | isomorphism onto $\mathbb{Z}$ | $\mathbb{Z}/3$ |
| 7 | $0$ | $\mathbb{Z}/2$ | injective into $\mathbb{Z}/6$ | $0$ |
| 8 | $\mathbb{Z}/12$ | $\mathbb{Z}/2$ | zero | $\mathbb{Z}/2$ |
| 9 | $\mathbb{Z}/3$ | $\mathbb{Z}/24$ | onto $\mathbb{Z}/12$ | $\mathbb{Z}/6$ |

What has to be known about $\Delta$:

- **Row 6.** $\pi_5(G_2)=0$ by the last section, so $\Delta\colon\mathbb{Z}\to\mathbb{Z}$ is onto, hence an isomorphism. It sends the identity of $S^6$ to a generator $[2\iota_5]$, which lies over twice the identity under $\operatorname{SU}(3)\to S^5$
  [@Mimura1967, §4, p. 152].
- **Row 7.** The Hopf map $\eta$ on $S^6$ goes to $[2\iota_5]\circ\eta$. This is the element of order 2 in $\pi_6(\operatorname{SU}(3))$, the image of a generator $\nu'$ of the 2-primary part of $\pi_6(S^3)=\mathbb{Z}/12$
  [@Mimura1967, Proposition 6.3, p. 161]. This leaves $\mathbb{Z}/3$.
- **Row 9.** $\pi_{10}(S^6)=0$, so all of $\pi_9(\operatorname{SU}(3))$ survives. At 2, $\nu$ goes to a generator [@Mimura1967, Proposition 6.3, p. 161; @MimuraToda1964, Theorem 4.1, p. 232]. At 3, $\Delta$ is onto because $\pi_8(G_2)$ has no 3-torsion: up to degree 9 the odd torsion of $G_2$ is that of $S^3$ [@Mimura1967, (3.1), p. 142].

In this way Mimura found the 2-primary groups [up to degree 22](/classical-exceptional/t/mimura_1967_exceptional/); for $F_4$ he uses the fibration over $F_4/G_2$ [@Mimura1967, §1, p. 132]. For the
$E$ groups Kachi [kills $\pi_3$](/techniques/serre_method/) at the prime 2 [@KachiNagoya1968, §1, p. 109]. Kachi and Mimura add the prime 3 [@KachiMimura1999, Theorem 1, pp. 47–48].

## The split forms

The [motivic table](/motivic-exceptional/) of the split groups is almost empty. Its first nonzero sheaf is the same for all five types, over every field:

$$
\pi_1^{\mathbb{A}^1}(G)\cong\mathbf{K}^M_2
$$

[@MorelSawant2023Cellular, Theorem 1, p. 2]. In [weight](/notes/what-a-weight-is/) 2 this is $\mathbf{K}^M_0=\mathbb{Z}$, so $\pi_{3,2}(G)=\mathbb{Z}$ over a perfect field. For $G_2$ over $\mathbb{C}$, taking complex points maps this group isomorphically to $\pi_3(G_2)$ [@AsokHoyoisWendt2019Octonions, Theorem 3.4.9, v1, p. 29].

The next sheaf is known to us for $G_2$ only, over a perfect field of characteristic $\neq2$:

$$
0\to\mathbf{S}_4/3\to\pi_2^{\mathbb{A}^1}(G_2)\to\mathbf{K}^{\mathrm{ind}}_3\to0
$$

[@AsokHoyoisWendt2019Octonions, Theorem 3.4.6, v1, p. 28] (stated there for $\pi_3$ of the classifying space, and over an infinite field; that finite fields are included is [our step](/motivic-exceptional/e/mexc_g2_pi2/)). Here $\mathbf{K}^{\mathrm{ind}}_3$ is Quillen's $\mathbf{K}_3$ modulo Milnor's, and $\mathbf{S}_4/3$ is a quotient of $\mathbf{K}^M_4/3$, equal to it in weights $\geq2$. $\mathbf{K}^{\mathrm{ind}}_3$ vanishes in positive weights
[@AsokHoyoisWendt2019Octonions, Lemma 3.2.1, v1, p. 20], so in weight 4 only $\mathbb{Z}/3$ is left. Over $\mathbb{C}$ this [cell $\pi_{6,4}$](/motivic-exceptional/e/mexc_g2_pi2_weight_4/) maps
isomorphically to $\pi_6(G_2)$ [@AsokHoyoisWendt2019Octonions, Theorem 3.4.9, v1, p. 29].

$G_2/\operatorname{SL}_3$ is a split quadric, the motivic counterpart of $S^6$ [@AsokHoyoisWendt2019Octonions, Theorem 2.3.5, v1, pp. 13–15]. For $\operatorname{SL}_3$ the group in weight 4 is $\mathbb{Z}/6$, and $\eta$ removes the 2. For subfields of $\mathbb{C}$ the authors deduce this from the classical fact in row 7
[@AsokHoyoisWendt2019Octonions, Lemma 3.3.8, v1, p. 24].

Real points give another space: the split real form of $G_2$ is homotopy equivalent to a quotient of $S^3\times S^3$ by a group of order 2, so its $\pi_6$ is $(\mathbb{Z}/12)^2$.
The [page of real forms](/real-forms/#type-2) lists the other real forms too. In weight 0 the [$C_2$-equivariant table](/c2-exceptional/) has the same groups for $i\geq2$, as those of the fixed points of an involution on the compact $G_2$.
