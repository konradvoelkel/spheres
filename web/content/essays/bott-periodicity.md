In the tables of the groups [$\operatorname{SU}(n)$](/classical-su/), [$\operatorname{SO}(n)$](/classical-so/) and [$\operatorname{Sp}(n)$](/classical-sp/) a large part repeats: with period 2 for $\operatorname{SU}$, with period 8 for $\operatorname{SO}$ and $\operatorname{Sp}$. This is Bott periodicity, and it holds as
long as the degree is small compared with $n$. In algebraic geometry the periods become bidegrees: $(2,1)$ for algebraic K-theory $\mathrm{KGL}$ and $(8,4)$ for hermitian K-theory $\mathrm{KQ}$. The first number is the
period of topology, the second is the [weight](/notes/what-a-weight-is/).

The [exceptional groups](/notes/exceptional-groups/) belong to no such family, and there is nothing for them to stabilize to.

## The stable ranges

Bott's theorem is about the unions $\operatorname{SU}$, $\operatorname{SO}$ and $\operatorname{Sp}$ over all $n$, the rows $n=\infty$ [@Bott1959, Corollary to Theorem II, (1.5), pp. 314–315]. For $i\geq1$:

| $i$ modulo 8 | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| $\pi_i(\operatorname{SU})$, $i\geq2$ | $0$ | $\mathbb{Z}$ | $0$ | $\mathbb{Z}$ | $0$ | $\mathbb{Z}$ | $0$ | $\mathbb{Z}$ |
| $\pi_i(\operatorname{SO})$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $0$ | $\mathbb{Z}$ | $0$ | $0$ | $0$ | $\mathbb{Z}$ |
| $\pi_i(\operatorname{Sp})$ | $0$ | $0$ | $0$ | $\mathbb{Z}$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $0$ | $\mathbb{Z}$ |

The last two rows are the same up to a shift by 4.

How far does the row of a finite $n$ agree with $n=\infty$? The step from $n$ to $n+1$ has a sphere as quotient, for example $\operatorname{SU}(n+1)/\operatorname{SU}(n)=S^{2n+1}$. It changes no homotopy group in degrees $i<2n$. This gives the ranges
[@MimuraToda1991, Ch. IV, (6.11), p. 216], and the next group shows that they end there, with two exceptions for $\operatorname{SO}$:

| Group | Quotient | Stable for | Next group | Its stable value |
|---|---|---|---|---|
| $\operatorname{SU}(n)$, $n\geq2$ | $S^{2n+1}$ | $i\leq2n-1$ | [$\pi_{2n}=\mathbb{Z}/n!$](/classical-su/f/su_2n/) | $0$ |
| $\operatorname{SO}(n)$ | $S^n$ | $i\leq n-2$ | $\pi_{n-1}$, for example $\mathbb{Z}\oplus\mathbb{Z}$ if $4\mid n$ | $\mathbb{Z}$ |
| $\operatorname{Sp}(n)$ | $S^{4n+3}$ | $i\leq4n+1$ | $\pi_{4n+2}=\mathbb{Z}/(2n+1)!$ [for even $n$](/classical-sp/f/sp_4n_plus_2_even/), $\mathbb{Z}/2(2n+1)!$ [for odd $n$](/classical-sp/f/sp_4n_plus_2_odd/) | $0$ |

For $\operatorname{SO}(n)$ with $n\geq3$, $\pi_{n-1}$ differs from the stable group except for $n=3$ and $7$, where both are $0$ [@MimuraToda1991, Ch. IV, Corollary 6.14 (1), p. 217].

For the factorial, look at the exact sequence

$$
\pi_{2n+1}(\operatorname{SU}(n+1))\to\pi_{2n+1}(S^{2n+1})\to\pi_{2n}(\operatorname{SU}(n))\to\pi_{2n}(\operatorname{SU}(n+1))=0.
$$

The first two groups are $\mathbb{Z}$. An element of $\pi_{2n+1}(\operatorname{SU}(n+1))$ is a vector bundle on $S^{2n+2}$; its image in $\mathbb{Z}$ is, up to sign, the Chern class $c_{n+1}$, and these classes are exactly the multiples of $n!$, as Bott showed [@Bott1958, p. 56; @MimuraToda1991, Ch. IV, proof of Theorem 6.13 (2), p. 217]. So $\pi_6(\operatorname{SU}(3))=\mathbb{Z}/6$, although $\pi_6(\operatorname{SU})=0$.

## Commutators

Bott used the factorial for a second question: how far are two unitary groups from commuting? Put $\operatorname{U}(m)$ and $\operatorname{U}(n)$ into $\operatorname{U}(m+n)$ as blocks that do not meet, and they commute. In $\operatorname{U}(m+n-1)$ the blocks must overlap in one place. Take generators of $\pi_{2m-1}(\operatorname{U}(m))\cong\mathbb{Z}$ and $\pi_{2n-1}(\operatorname{U}(n))\cong\mathbb{Z}$. The commutator of the two maps gives an element of $\pi_{2(m+n-1)}(\operatorname{U}(m+n-1))=\mathbb{Z}/(m+n-1)!$, the first group that is not stable. It is $(m-1)!\,(n-1)!$ times a generator [@James1976Stiefel, (19.1), p. 123]. So its order is

$$
\frac{(m+n-1)!}{(m-1)!\,(n-1)!},
$$

and even up to homotopy the two groups commute only for $m=n=1$. For $m=n=2$ the order is 6. On $S^3=\operatorname{SU}(2)$ itself the commutator [has order 12](/notes/hopf-fibrations/#how-many-multiplications); in $\pi_6(\operatorname{SU}(3))=\mathbb{Z}/6$ half of it is lost.

## An index that gives a group

The same exact sequence gives groups further out. Look at $\pi_{2n+4}(\operatorname{SU}(n))$. Instead of $S^{2n+1}$ take the quotient $W=\operatorname{SU}(n+3)/\operatorname{SU}(n)$, the space of three orthonormal vectors in $\mathbb{C}^{n+3}$. The first of them is a point of $S^{2n+5}$. Let $U$ be the index of the image of $\pi_{2n+5}(W)$ in $\pi_{2n+5}(S^{2n+5})=\mathbb{Z}$, a *James number*. For $n\geq3$

$$
\pi_{2n+4}(\operatorname{SU}(n))\cong\mathbb{Z}\Big/\frac{(n+2)!}{U}.
$$

This is our own short proof. The group is the cokernel of $\pi_{2n+5}(\operatorname{SU}(n+3))\to\pi_{2n+5}(W)$, since $\pi_{2n+4}(\operatorname{SU}(n+3))=0$. On $S^{2n+5}$ the first group becomes the multiples of $(n+2)!$, by Bott, and the second the multiples of $U$. It remains to see that $\pi_{2n+5}(W)\to\mathbb{Z}$ is injective. Its kernel could only come from the stem 4 on $S^{2n+1}$, which is zero for $n\geq3$, and from $\eta^2$ on $S^{2n+3}$. The three spheres are glued by $(n+2)\eta$ and $(n+3)\eta$ [@James1976Stiefel, (5.8), p. 38]. One of the two numbers is odd. If it is the first, $\eta^2$ does not lift, because $\eta^3\neq0$. If it is the second, $\eta^2$ is a boundary.

James prints these numbers, after Sigrist, as $U(n+3,3)$; they depend only on $n$ modulo 24 [@James1976Stiefel, Problem 12, p. 153]:

| $n$ | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| $U$ | 4 | 12 | 3 | 8 | 12 | 6 |
| $\pi_{2n+4}(\operatorname{SU}(n))$ | $\mathbb{Z}/30$ | $\mathbb{Z}/60$ | $\mathbb{Z}/1680$ | $\mathbb{Z}/5040$ | $\mathbb{Z}/30240$ | $\mathbb{Z}/604800$ |

The groups are those of our [table](/classical-su/), whose rules [for even](/classical-su/f/su_2n_plus_4_even/) and [for odd $n$](/classical-su/f/su_2n_plus_4_odd/) come from other sources. All 24 numbers agree with them. For $n=2$ the formula fails, because $\pi_9(S^5)=\mathbb{Z}/2$ is not yet stable: it would give $0$ for $\pi_8(S^3)=\mathbb{Z}/2$.

## Loops with even cells

Bott's theorem says among other things that the loops in $\operatorname{SU}$ form the space $BU$. For a finite $n$ one can say how the loops in $\operatorname{SU}(n)$ are built. The loops that are given by Laurent polynomials are enough: up to homotopy they are all loops, and they form a complex with cells in even dimensions only, one for each element of a basis of the homology. This holds for every compact connected Lie group. Quillen stated it in 1975 in unpublished notes [@QuillenNotebooks, 1975-1, p. 28]. In today's words the polynomial loops are the affine Grassmannian [@Zhu2016Grassmannians, Theorem 1.6.1, p. 21], and the cells are its Schubert cells.

For $\operatorname{SU}(n)$ there is one cell for each row $\lambda=(\lambda_1,\dots,\lambda_n)$ of whole numbers with sum 0. Its dimension is

$$
2\Bigl(\sum_{i<j}|\lambda_i-\lambda_j|-\#\{i<j:\lambda_i>\lambda_j\}\Bigr).
$$

We wrote this formula down from the general theory and compared it with the homology, a polynomial ring on generators of degree $2,4,\dots,2n-2$ [@Lam2011AffineSchubert, p. 3], for $n\leq5$ in low degrees. The numbers of cells:

| Dimension | 0 | 2 | 4 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|---|---|---|
| $\Omega\operatorname{SU}(2)$ | 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| $\Omega\operatorname{SU}(3)$ | 1 | 1 | 2 | 2 | 3 | 3 | 4 |
| $\Omega\operatorname{SU}(4)$ | 1 | 1 | 2 | 3 | 4 | 5 | 7 |
| $\Omega\operatorname{SU}(5)$ | 1 | 1 | 2 | 3 | 5 | 6 | 9 |
| $\Omega\operatorname{SU}=BU$ | 1 | 1 | 2 | 3 | 5 | 7 | 11 |

The last row counts partitions, as the cells of a Grassmannian do. The first is $\Omega S^3$. No cell can cancel another one, since all dimensions are even; the homotopy groups of $S^3$ are hidden in the way the cells are attached.

## The same groups in physics

On 15 December 1983 Quillen copied a table of Edward Witten's [@QuillenNotebooks, 1983-14, p. 16]. It is about the strong nuclear force with a large number $F$ of kinds of quarks. The possible states of lowest energy form a space, which depends on the colour group, and its homotopy groups have a meaning.

| Colour group | Space | $\pi_2$ | $\pi_3$ | $\pi_4$ | $\pi_5$ |
|---|---|---|---|---|---|
| $\operatorname{SU}(N)$ | $\operatorname{SU}(F)$ | $0$ | $\mathbb{Z}$ | $0$ | $\mathbb{Z}$ |
| $\operatorname{O}(N)$ | $\operatorname{SU}(F)/\operatorname{O}(F)$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $0$ | $\mathbb{Z}$ |
| $\operatorname{Sp}(N)$ | $\operatorname{SU}(2F)/\operatorname{Sp}(F)$ | $0$ | $0$ | $0$ | $\mathbb{Z}$ |
| | Meaning | some colour charges are confined | there is a baryon number | an ambiguity in the quantum theory | the number of colours is a whole number |

The spaces are among those of Bott's theorem. In the stable range the second and third row are the groups $\pi_{i-2}$ of $\operatorname{O}$ and of $\operatorname{Sp}$ [@Bott1959, Corollary to Theorem II, (1.5), pp. 314–315]. The physics is Witten's as Quillen noted it; we did not read Witten's papers.

## KGL: the period (2,1)

Topological K-theory turns Bott's theorem into periodic spectra $\mathrm{KU}$ and $\mathrm{KO}$, with $\pi_{i+1}(\mathrm{KU})=\pi_i(\operatorname{SU})$ for $i\geq2$ and $\pi_{i+1}(\mathrm{KO})=\pi_i(\operatorname{SO})$ for $i\geq1$. Over a field $k$ the counterpart of $\mathrm{KU}$ is the motivic spectrum $\mathrm{KGL}$ of algebraic
K-theory. A Bott element in $\pi_{2,1}(\mathrm{KGL})$ gives an equivalence

$$
S^{2,1}\wedge\mathrm{KGL}\simeq\mathrm{KGL}
$$

[@AnanyevskiyRondigsOstvaer2017, (1.1)]. Here $S^{2,1}=\mathbb{P}^1$, and $\pi_{s,w}(\mathrm{KGL})=K_{s-2w}(k)$ [@AnanyevskiyRondigsOstvaer2017, Remark 2.5]. Along a fixed weight there is no such period: $K_0(k)=\mathbb{Z}$,
$K_1(k)=k^\times$, and all groups in negative degrees are $0$.

The [table of the stable group $\operatorname{SL}$](/motivic-sl/s/inf/) shows this. Its row of weight 0 contains the sheaves of K-groups $\mathbf{K}_2,\mathbf{K}_3,\ldots$, no two of them equal: $\mathbf{K}_n$ becomes $\mathbb{Z}$ after $n$ [contractions](/techniques/contractions/), and $0$ after one more. On the line $\pi_{2i+1,i+1}$, $i\geq1$, every cell is $\mathbb{Z}$, as in the odd degrees of $\operatorname{SU}$.

## K-theory out of the projective space

Periodicity can also be used the other way round, to build K-theory from a single space. A line bundle on $X$ is a map from $X$ to $\mathbb{CP}^\infty$, and the tensor product of line bundles makes $\Sigma^\infty_+\mathbb{CP}^\infty$ a ring spectrum. Let $\beta$ be the generator of $\pi_2(\mathbb{CP}^\infty)$, the class of the line
$\mathbb{CP}^1$. Snaith's theorem says that inverting this one class gives all of K-theory:

$$
\Sigma^\infty_+\mathbb{CP}^\infty[\beta^{-1}]\simeq\mathrm{KU}
$$

[@Snaith1979, Theorem 9.1.1, p. 79; @GepnerSnaith2009, §1.1]. So complex K-theory is what is left of the stable homotopy of $\mathbb{CP}^\infty$ once $\beta$ has an inverse. A great deal is lost on the way: $\pi^s_*(\mathbb{CP}^\infty)$ has much torsion, and $\pi_*(\mathrm{KU})$ has none. Every torsion class is killed by a power
of $\beta$ [@Snaith1979, Theorem 9.1.2, p. 79]. The first ones, at the prime 2, are in the following table [@Snaith1979, Table 6.2, p. 26].

| Degree $j$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|
| $\pi^s_j(\mathbb{CP}^\infty)$, odd torsion left out | $\mathbb{Z}$ | $0$ | $\mathbb{Z}$ | $\mathbb{Z}/2$ | $\mathbb{Z}$ | $\mathbb{Z}/2$ | $\mathbb{Z}\oplus\mathbb{Z}/2$ | $\mathbb{Z}/8$ | $\mathbb{Z}$ |
| $\pi_j(\mathrm{KU})$ | $\mathbb{Z}$ | $0$ | $\mathbb{Z}$ | $0$ | $\mathbb{Z}$ | $0$ | $\mathbb{Z}$ | $0$ | $\mathbb{Z}$ |

The same construction works in algebraic geometry. Gepner and Snaith prove it over every noetherian base scheme of finite Krull dimension, with $\beta$ the class of $\mathbb{P}^1$ in bidegree $(2,1)$:

$$
\Sigma^\infty_+\mathbb{P}^\infty[\beta^{-1}]\simeq\mathrm{KGL}
$$

[@GepnerSnaith2009, Theorem 4.17, and p. 2 for the base]. If the base is not regular, $\mathrm{KGL}$ stands for the homotopy invariant version of K-theory. Over $\mathbb{C}$, complex points turn this equivalence into the one above. With the spaces $BU$ and $BGL$ in place of $\mathbb{CP}^\infty$ and $\mathbb{P}^\infty$ one gets the periodic
versions of cobordism, $\mathrm{MU}$ and $\mathrm{MGL}$ [@GepnerSnaith2009, §1.1 and Corollary 3.10].

We know of no such description of $\mathrm{KO}$ or $\mathrm{KQ}$. In 1979 Snaith asked whether $\mathrm{KO}$ comes from $\mathbb{HP}^\infty$ in a similar way [@Snaith1979, Problem 3, p. 142].

## KQ: the period (8,4), read off a table

The counterpart of $\mathrm{KO}$ is $\mathrm{KQ}$, the K-theory of [quadratic forms](/notes/why-quadratic-forms/). For it

$$
S^{8,4}\wedge\mathrm{KQ}\simeq\mathrm{KQ}
$$

[@Hornbostel2005, Introduction and the construction before Theorem 5.5, pp. 678–679; @AnanyevskiyRondigsOstvaer2017, (1.1)]. Why four copies of $\mathbb{P}^1$? Each smash product with $\mathbb{P}^1$ shifts the kind of form by one, and there are four kinds: $\pi_{s,w}(\mathrm{KQ})=\mathrm{GW}^{-w}_{s-2w}(k)$, where the upper index of the
Grothendieck–Witt groups counts modulo 4 (this is [@CalmesHarpazNardin2024, Proposition 1.0.4], rewritten by us in our indexing). Index 0 stands for symmetric and index 2 for symplectic forms [@AsokFasel2014Duke, §4.1]. So half a period, $(4,2)$, leads from $\operatorname{SO}$ to $\operatorname{Sp}$, as the shift by 4 does above.

A whole period is visible in the [table of the stable group $\operatorname{Spin}$](/motivic-spin/s/inf/), over a perfect field $k$ of characteristic $\neq2$. For each degree $a$ we take one weight, $w=\lfloor a/2\rfloor+1$. In terms of $\mathrm{KQ}$ these are the groups $\mathrm{GW}^{-w}_0(k)$ for odd $a$ and $\mathrm{GW}^{-w}_{-1}(k)=W^{1-w}(k)$ for even $a$ [@Wendt2018WittCancellation, Remark A.2]. The table compares them with topology:

| Cell of $\operatorname{Spin}$ | Value | Over $\mathbb{C}$ | In topology |
|---|---|---|---|
| $\pi_{7,4}$ | [$\mathrm{GW}(k)$](/motivic-spin/f/mspin_stable_weight_gw/) | $\mathbb{Z}$ | $\pi_7(\operatorname{SO})=\mathbb{Z}$ |
| $\pi_{8,5}$ | [$W(k)$](/motivic-spin/f/mspin_stable_witt/) | $\mathbb{Z}/2$ | $\pi_8(\operatorname{SO})=\mathbb{Z}/2$ |
| $\pi_{9,5}$ | [$\mathbb{Z}/2$](/motivic-spin/f/mspin_stable_weight_z2/) | $\mathbb{Z}/2$ | $\pi_9(\operatorname{SO})=\mathbb{Z}/2$ |
| $\pi_{10,6}$ | [$0$](/motivic-spin/f/mspin_stable_witt_zero/) | $0$ | $\pi_{10}(\operatorname{SO})=0$ |
| $\pi_{11,6}$ | [$\mathbb{Z}$](/motivic-spin/f/mspin_stable_weight_z/) | $\mathbb{Z}$ | $\pi_{11}(\operatorname{SO})=\mathbb{Z}$ |
| $\pi_{12,7}$, $\pi_{13,7}$, $\pi_{14,8}$ | $0$ | $0$ | $0$ |
| $\pi_{15,8}$ | $\mathrm{GW}(k)$ | $\mathbb{Z}$ | $\pi_{15}(\operatorname{SO})=\mathbb{Z}$ |

That these groups reproduce the classical ones over an algebraically closed field is a remark of Wendt [@Wendt2018WittCancellation, Remark A.2]. We do not claim that complex realization is an isomorphism on each cell.

The table contains more than topology. For $k=\mathbb{R}$, $W(\mathbb{R})=\mathbb{Z}$ stands where topology has $\mathbb{Z}/2$. And over every $k$ the Witt groups do not stop: $\pi_{3+b,b}=W(k)$ for all $b\geq5$. So already over $\mathbb{C}$, $\pi_{10,7}=\mathbb{Z}/2$, while $\pi_{10}(\operatorname{SO})=0$. We read these Witt groups as the trace in $\mathrm{KQ}$ of the fact that [$\eta$ is not nilpotent](/notes/eta-is-not-nilpotent/).

## The motivic stable ranges

Here $\pi_i$ is the sheaf in weight 0, and contracting it gives $\pi_{i+b,b}$ for all $b$. So a range for $i=a-b$ covers whole columns. All three hold over perfect fields of characteristic $\neq2$:

- [$\operatorname{SL}_n$](/motivic-sl/f/msl_stable/): $1\leq i\leq n-2$ [@AsokFasel2014Spheres, Theorem 3.2].
- [$\operatorname{Sp}_n$](/motivic-sp/f/msp_stable/), with $n$ the size of the matrices, even, so that $\operatorname{Sp}_{2m}(\mathbb{C})$ corresponds to the classical $\operatorname{Sp}(m)$: $1\leq i\leq n-1$ [@AsokFasel2014Duke, Theorem 2.6].
- [$\operatorname{Spin}_n$](/motivic-spin/f/mspin_stable/): $2\leq i\leq\lfloor n/2\rfloor-2$ [@Wendt2018WittCancellation, Proposition A.1], stated there for $\operatorname{SO}$. The passage to the double covering is a step of the atlas.

The factorial returns just outside: $\pi_{6,4}(\operatorname{SL}_3)=\mathbb{Z}/6$, over the same fields. Over $\mathbb{C}$, complex realization is an isomorphism [$\pi_{2n,n+1}(\operatorname{SL}_n)(\mathbb{C})\cong\pi_{2n}(\operatorname{SU}(n))=\mathbb{Z}/n!$](/motivic-sl/f/msl_unitary_factorial/) for $n\geq3$ [@AsokFasel2014Spheres, Theorem 5.5].

## The condition on 2

$\mathrm{KGL}$ and its period need no condition on 2 [@CalmesHarpazNardin2024, Remark 8.1.3]. For $\mathrm{KQ}$ the classical construction assumes that 2 is invertible on the base [@Hornbostel2005, Introduction; @AnanyevskiyRondigsOstvaer2017, §1]. If it is, symmetric and quadratic forms are the same. If not, they differ, and no Grothendieck–Witt theory
of the classical kinds of forms is $\mathbb{A}^1$-invariant, even over fields [@CalmesHarpazNardin2024, §1, p. 3], as a motivic spectrum requires.

Calmès, Harpaz and Nardin use a homotopical version of symmetric forms and obtain a spectrum $\mathrm{KQ}$ over $\operatorname{Spec}\mathbb{Z}$, hence by pullback over every base (quasi-compact and quasi-separated), with the same period of four copies of $\mathbb{P}^1$ [@CalmesHarpazNardin2024, Proposition 1.0.7 and Remark 8.1.3]. This is a preprint; we did not read the proofs. The values above assume characteristic $\neq2$, and we do not extend them.

For the homotopy of spheres, $\operatorname{SO}$ matters through the [image of $J$](/notes/image-of-j/) and $\mathrm{KQ}$ through the [first motivic stem](/techniques/hermitian_k_theory/).
