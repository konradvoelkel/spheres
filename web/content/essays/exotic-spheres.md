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

**The first examples.** Milnor found exotic spheres in 1956 in a familiar place [@Milnor1956, §3, pp. 402–403]. Glue two copies of $\mathbb{R}^4\times S^3$ along $(\mathbb{R}^4\setminus0)\times S^3$ by

$$
(u,v)\mapsto\Bigl(\frac{u}{|u|^2},\ \frac{u^hvu^j}{|u|}\Bigr),\qquad h+j=1,
$$

with the multiplication of quaternions. The result is a bundle of 3-spheres over $S^4$, a cousin of the [Hopf map](/notes/hopf-fibrations/) $S^7\to S^4$, which is the case $h=1$, $j=0$. Write $k=h-j$, an odd number. A function with only two critical points shows that the total space $M_k$ is homeomorphic to $S^7$. And $M_k$ bounds a bundle of 4-discs, whose signature is 1 and whose first Pontrjagin class is $\pm2k$ times a generator. If $M_k$ were the usual sphere, one could close it with an 8-disc to a smooth manifold with $p_1^2=4k^2$ and signature 1. Hirzebruch's formula $45\sigma=7p_2-p_1^2$ then says that $45+4k^2$ is divisible by 7, that is $k^2\equiv1$ modulo 7. So $M_3$ is exotic.

Milnor did not know whether $M_k$ is the usual sphere for any $k$ other than $\pm1$. The count above answers this. For a closed 8-manifold with a spin structure the number $(p_1^2-4\sigma)/896$ is an integer, as it is the $\hat A$-genus. So for a spin manifold whose boundary is a homotopy sphere it gives an invariant modulo 1 of the boundary. The generator of $bP_8$ bounds a manifold with $p_1=0$ and signature 8, and has $-\frac1{28}$. So the 28 classes have 28 different values. For $M_k$ one gets, with a suitable orientation,

$$
\frac{4k^2-4}{896}=\frac{k^2-1}{8}\cdot\frac1{28}.
$$

With $k=2m+1$ the number $(k^2-1)/8$ is $m(m+1)/2$. **Milnor's spheres are the triangular numbers modulo 28**:

| $k$ | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| class of $M_k$ in $\Theta_7\cong\mathbb{Z}/28$ | 0 | 1 | 3 | 6 | 10 | 15 | 21 | 0 | 8 | 17 | 27 | 10 |

So $M_3$ generates the group, and $M_{15}$ is the usual sphere again. The triangular numbers take 16 of the 28 values. Without orientations this gives 11 of the 15 smooth structures. The other four, with the classes $\pm2,\pm5,\pm9,\pm12$, are not of this kind, though they are sums of such spheres. (This passage from 7 to 28 goes back to Eells and Kuiper. We have not read their paper and give our own computation. Crowley and Escher report their result as 15 of the 27 exotic spheres [@CrowleyEscher2000, p. 1], which agrees.)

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

## Smooth, piecewise linear, and up to homotopy

The two questions of the first section can be put into one long exact sequence of homotopy groups. Let $O$ be the stable orthogonal group and $G$ the space of self-maps of degree $\pm1$ of a large sphere, so that $\pi_i(G)=\pi^s_i$ for $i\ge1$. Between them stands $PL$, the piecewise linear version of $O$. The quotient $G/O$ compares smooth
manifolds with homotopy types, and $G/PL$ does so for piecewise linear ones. For $i\ge5$ the sequence is ([Sullivan 1996](/refs/#ref-Sullivan1996Triangulating), p. 70)

$$
\cdots\to\pi_{i+1}(G/PL)\to\Theta_i\to\pi_i(G/O)\to\pi_i(G/PL)\to\Theta_{i-1}\to\cdots
$$

The groups $\pi_i(G/PL)$ are $0,\mathbb{Z}/2,0,\mathbb{Z}$, repeated with period 4. The groups $\pi_i(G/O)$ come from the stable stems: $J$ is injective on the finite groups $\pi_{i-1}(O)$, and its kernel on each $\mathbb{Z}$ is a $\mathbb{Z}$, so

$$
\pi_i(G/O)\cong\begin{cases}\pi^s_i/\operatorname{im}J\,\oplus\,\mathbb{Z}&\text{if }4\mid i,\\\pi^s_i/\operatorname{im}J&\text{otherwise.}\end{cases}
$$

| $i$ | $\pi_i(G/PL)$ | $\pi_i(G/O)$ | order of $bP_{i+1}$ | order of $\Theta_i$ |
|---|---|---|---|---|
| 5 | $0$ | $0$ | 1 | 1 |
| 6 | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | 1 | 1 |
| 7 | $0$ | $0$ | 28 | 28 |
| 8 | $\mathbb{Z}$ | $\mathbb{Z}\oplus\mathbb{Z}/2$ | 1 | 2 |
| 9 | $0$ | $(\mathbb{Z}/2)^2$ | 2 | 8 |
| 10 | $\mathbb{Z}/2$ | $\mathbb{Z}/6$ | 1 | 6 |
| 11 | $0$ | $0$ | 992 | 992 |
| 12 | $\mathbb{Z}$ | $\mathbb{Z}$ | 1 | 1 |
| 13 | $0$ | $\mathbb{Z}/3$ | 1 | 3 |
| 14 | $\mathbb{Z}/2$ | $(\mathbb{Z}/2)^2$ | 1 | 2 |
| 15 | $0$ | $\mathbb{Z}/2$ | 8128 | 16256 |
| 16 | $\mathbb{Z}$ | $\mathbb{Z}\oplus\mathbb{Z}/2$ | 1 | 2 |
| 17 | $0$ | $(\mathbb{Z}/2)^3$ | 2 | 16 |
| 18 | $\mathbb{Z}/2$ | $\mathbb{Z}/8\oplus\mathbb{Z}/2$ | 1 | 16 |
| 19 | $0$ | $\mathbb{Z}/2$ | 261632 | 523264 |

Sullivan printed the column $\pi_i(G/O)$ in 1967 for $i\le19$. We computed it again from [our table of the stems](/classical-stable/), and it agrees. The last column is the product of the orders of $bP_{i+1}$ and of the kernel of $\pi_i(G/O)\to\pi_i(G/PL)$, without the $\mathbb{Z}$. That map is the Kervaire invariant for $i\equiv2$ modulo 4. It is onto for $i=6$ and $14$ and
zero for $i=10$ and $18$. [The table of the groups $\Theta_n$](/groups-of-homotopy-spheres/) goes on to dimension 126.

The space $G/PL$ itself is understood at each prime ([Sullivan 1974](/refs/#ref-Sullivan1974Genetics), p. 24). Away from 2 it is $BO$, the space of real K-theory. At 2 it is a product of spaces with one homotopy group each, except for one link between the groups in degrees 2 and 4.

## The primes of the spheres that bound

In dimension 7 the prime 7 appears, in dimension 11 the prime 31, in dimension 15 the prime 127. Which primes $p$ divide the order of $bP_{4k}$ for some $k$ with $2\le k\le(p-1)/2$? The order is $2^{2k-2}(2^{2k-1}-1)$ times a numerator, so there are two ways:

- $p$ divides $2^{2k-1}-1$. Such a $k$ exists exactly if 2 has odd order modulo $p$. These are all primes $p\equiv7$ modulo 8, and some with $p\equiv1$, like 73 and 89.
- $p$ divides the numerator of $\zeta(1-2k)$. Such a $k$ exists exactly if $p$ is an *irregular* prime in Kummer's sense: 37, 59, 67, 101, …

Together these are 7, 23, 31, 37, 47, 59, 67, 71, 73, 79, 89, 101, 103, … Sullivan found the same primes in another place: for these odd primes, and no others, the smooth theory of vector bundles is not a direct summand of the topological one ([Sullivan 2005](/refs/#ref-Sullivan2005Geometric), p. 232). That the two lists describe the same primes is our observation, from the two
conditions; we also compared them by computer up to 107.

## Exotic spheres with a symmetry

The round sphere has many symmetries. Does an exotic sphere have any? For an odd prime $p$ ask for a smooth action of the cyclic group $C_p$ that fixes some points and moves others. The fixed points then form a manifold of even codimension, and near a fixed point the group acts by a representation $V$ of dimension $n$.

An equivariant stem answers the question. A stable map from the sphere of $V$ to $S^0$ that respects the group is, if one forgets the group, an element of $\pi^s_n$. Kuhn, Quigley and Wang proved in December 2026 [@KuhnQuigleyWang2026, Theorems A and B, p. 3]: if $\Sigma$ has such an action and the fixed points do not have dimension 2, then the $p$-part of its class in $\pi_n^s/\operatorname{im}J$ comes from an element that respects the group. If the fixed points have dimension less than about half of $n$, but more than 2, the converse holds. (This is a preprint, and we did not check the proofs.)

Up to dimension 20 one can then read off the case $p=3$ from a table of $C_3$-equivariant stems [@KuhnQuigleyWang2026, Theorem 8.1, pp. 30–31]:

| dimension of $\Sigma$ | 3-part of the class | possible dimensions of the fixed points |
|---|---|---|
| 10 | $\beta_1$ | 4 |
| 13 | $\alpha_1\beta_1$ | 1, 5, 7, 11 |
| 20 | $\beta_1^2$ | 2, 8, 14 |

(Some of these dimensions lie outside the range of the converse above. We report the theorem as it is stated.)

In dimension 10 there are six smooth spheres. For the two of them whose class has no 3-part, 0 and the element of order 2, every representation is possible: such a sphere is a sum $\Sigma'+\Sigma'+\Sigma'$, and one lets the group permute the three summands around a round sphere [@KuhnQuigleyWang2026, Proposition 1.1, p. 2]. For the other four there is a symmetry of order 3 too, but its fixed points always have dimension 4.

For primes $p\ge5$ every exotic sphere of dimension less than $2p^3-2p^2+2p-5$ has a non-trivial action of $C_p$ [@KuhnQuigleyWang2026, Theorem F, p. 6]. For $p=5$ this is 205, for $p=7$ it is 597. Below this bound the only classes of $p$-power order outside the image of J are products with members of the $\beta$-family [@KuhnQuigleyWang2026, Remark 7.4, p. 30]. Whether every exotic sphere has a symmetry of order $p$ is an open problem.

How an exotic sphere is glued from discs, and what it does to other manifolds, is the subject of [another essay](/notes/spheres-from-discs/).

## Complex projective spaces

A manifold can be exotic without being a sphere. Take the complex projective space $\mathbb{CP}^n$, of dimension $2n$. $\mathbb{CP}^3$ has only one smooth structure, and for $4\leq n\leq8$ there are others, by theorems of Kasilingam. Hou, Kong and Xu conjecture that [there are others for every $n\geq4$](/open/#problem-exotic_complex_projective_spaces) [@HouKongXu2026, Conjecture A and the text after it, p. 2].

In November 2026 they proved two approximations. The $n$ with an exotic $\mathbb{CP}^n$ have density 1. And there is one for every $n\geq4$ whose remainder modulo 288 is not one of these 22 (the complement of their list, computed by us from [@HouKongXu2026, p. 2 and Theorem C, p. 3]):

$$
\begin{gathered}16,\ 18,\ 26,\ 30,\ 74,\ 79,\ 80,\ 84,\\ 112,\ 146,\ 159,\ 160,\ 170,\ 174,\ 175,\\ 176,\ 180,\ 218,\ 234,\ 242,\ 255,\ 256.\end{gathered}
$$

So the first dimension not covered is $n=16$. The method is that of this essay, with $\mathbb{CP}^n$ in place of a sphere. A smooth structure gives a map from $\mathbb{CP}^n$ to $S^0$, stably. In the simplest case it is the projection to the top cell followed by the stem of an exotic sphere, $\mathbb{CP}^n\to S^{2n}\to S^0$, and the manifold is $\mathbb{CP}^n$ with an exotic sphere glued in. But a class of $\pi^s_{2n}$ can become zero on $\mathbb{CP}^n$, because the lower cells are attached to the top cell. Then the exotic sphere disappears when it is glued in. (This is a preprint, and we did not check the proofs.)

## Spheres with one smooth structure

Isaksen, Wang and Xu restate the conjecture that in dimensions above 4 only $S^5$, $S^6$, $S^{12}$, $S^{56}$ and $S^{61}$ have a unique smooth structure
([2023](/refs/#ref-IsaksenWangXu2023), Conjecture 1.7). It is known in all odd dimensions and in more than half of the even ones, as they report. Dimension 4 is not reached by any of this. There $\Theta_4=0$ [@KervaireMilnor1963, p. 504], but the group knows homotopy spheres only up to h-cobordism, and in dimension 4 this is weaker than diffeomorphism.

In December 2026 the smooth Poincaré conjecture in dimension 4 was refuted: there is a smooth manifold homeomorphic to $S^4$ and not diffeomorphic to it. The proofs were found and written by machines. A language model of OpenAI wrote one in Lean [@OpenAI2026SmoothPoincareLean]. A second one, which shares no code with the first, was made by Levent Alpöge at Anthropic with Claude; it is stated for homotopy equivalence, which by Freedman's theorem is the same. Both count solutions of equations of the Seiberg–Witten kind, with nonabelian groups. Andrew Sutherland built both, and they pass several independent checkers [@Sutherland2026FourSphere].

On 12 December OpenAI added two more Lean proofs: one of the same statement by Khovanov homology [@OpenAI2026KhovanovFourSphereLean], and one that $S^4$ has infinitely many smooth structures, none with a metric of positive scalar curvature [@OpenAI2026InfinitelyManyLean]. We found no check of these two by others.

We built none of these proofs. As of 27 December 2026 we know of no person who claims to have understood one of them in full.
