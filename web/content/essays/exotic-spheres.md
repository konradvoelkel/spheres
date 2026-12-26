An exotic sphere is a smooth manifold that is homeomorphic to $S^n$ but not diffeomorphic to it. In dimension 5 and above, counting them is a problem about the stable stems. Kervaire and Milnor made the
translation in 1963.

## The group

Homotopy $n$-spheres up to h-cobordism form an abelian group $\Theta_n$ under connected sum. For $n\ge5$ its elements are the oriented smooth structures on $S^n$, by Smale's work
([Kervaire–Milnor 1963](/refs/#ref-KervaireMilnor1963), Theorem 1.1 and the remark on p. 505). A homotopy sphere can be framed. Its framings differ by the image of J, so it has a well-defined class in the quotient $\pi^s_n/\operatorname{im}J$.

Two questions are left. Which homotopy spheres go to zero, and which classes are hit? The answer depends on $n$ modulo 4
([Isaksen–Wang–Xu 2023](/refs/#ref-IsaksenWangXu2023), Theorem 1.5, after Kervaire and Milnor). Let $bP_{n+1}\subset\Theta_n$ be the subgroup of spheres that bound a manifold with trivial tangent bundle. For $n\ge5$ and
$n\not\equiv2\pmod4$ there is an exact sequence

$$
0\to bP_{n+1}\to\Theta_n\to\pi^s_n/\operatorname{im}J\to0.
$$

For $n\equiv2\pmod4$ the last map need not be onto. Its image is the kernel of the Kervaire invariant $\pi^s_n/\operatorname{im}J\to\mathbb{Z}/2$.

## Spheres that bound: the numerators

The group $bP_{n+1}$ is cyclic. It is trivial for even $n$ and has order 1 or 2 for $n=4k+1$. For $n=4k-1$ its order is $2^{2k-2}(2^{2k-1}-1)$ times the numerator of $8\zeta(1-2k)$.

| $n$ | $8\zeta(1-2k)$ | order of $bP_{n+1}$ |
|---|---|---|
| 7 | $1/15$ | $2^2\cdot7\cdot1=28$ |
| 11 | $-2/63$ | $2^4\cdot31\cdot2=992$ |
| 15 | $1/30$ | $2^6\cdot127\cdot1=8128$ |

The denominators of the same zeta values are the orders of the [image of J](/notes/image-of-j/). So $\zeta(1-2k)$ enters twice, once through each end of the sequence.

## Dimension 7

In stem 7 the J-homomorphism is onto, so the quotient is zero and $\Theta_7=bP_8$ is cyclic of order 28. Reversing the orientation is the inverse in this group. It fixes the elements 0 and 14 and pairs the other 26, so there are 15 smooth 7-spheres
if one forgets the orientation.

## Dimension 8 and the cokernel of J

In even dimensions nothing bounds, and every exotic sphere comes from a stable stem. For small $n$ the quotient is ([Kervaire–Milnor 1963](/refs/#ref-KervaireMilnor1963), p. 512)

| $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| $\pi^s_n/\operatorname{im}J$ | 0 | $\mathbb{Z}/2$ | 0 | 0 | 0 | $\mathbb{Z}/2$ | 0 | $\mathbb{Z}/2$ |

In dimension 6 the class is $\nu^2$. It has Kervaire invariant one, so no homotopy sphere represents it, and $S^6$ has only its usual smooth structure. In dimension 8 there is one exotic sphere, and it is the first that the stems
detect.

## The Kervaire invariant

The Kervaire invariant is the Arf invariant of a quadratic form on the middle homology of a framed manifold. On the torus with the framing that represents $\eta^2$ it is 1. Pontryagin's work on stem 2 already
turns on this example.

Browder showed that the invariant can be nonzero only in the dimensions $2^{j+1}-2$, and there exactly when the class $h_j^2$ of the Adams spectral sequence survives
([Browder 1969](/refs/#ref-Browder1969), Theorem 7.1). Hill, Hopkins and Ravenel excluded all dimensions from 254 on ([2016](/refs/#ref-HillHopkinsRavenel2016), Theorem 1.1). Lin, Wang and Xu settled the last case, 126
([2024](/refs/#ref-LinWangXu2024), Corollary 1.2, a recent preprint whose proofs were not checked here). The dimensions are 2, 6, 14, 30, 62 and 126. The essay on [the Kervaire invariant](/notes/kervaire-invariant-one/) says more.

## Spheres with one smooth structure

Isaksen, Wang and Xu restate the conjecture that in dimensions above 4 only $S^5$, $S^6$, $S^{12}$, $S^{56}$ and $S^{61}$ have a unique smooth structure
([2023](/refs/#ref-IsaksenWangXu2023), Conjecture 1.7). It is known in all odd dimensions and in more than half of the even ones, as they report. Dimension 4 is not reached by any of this, and the methods here say nothing about
smooth structures on $S^4$.
