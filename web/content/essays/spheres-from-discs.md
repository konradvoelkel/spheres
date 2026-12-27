Every exotic sphere of dimension at least 6 is two discs glued along their boundary. So all of its secret is in one diffeomorphism of a disc. This essay looks at that diffeomorphism more closely: how it can be taken apart into a family of diffeomorphisms of a smaller disc, how a Toda bracket makes one, and what a sphere does to other manifolds. The essay on [exotic spheres](/notes/exotic-spheres/) has the groups $\Theta_n$ themselves.

## One diffeomorphism, or a family

Take a diffeomorphism of the disc $D^n$ that is the identity near the boundary. Extended by the identity it is a diffeomorphism of the sphere $S^n$, and one can use it to glue two discs $D^{n+1}$ to a sphere $\Sigma^{n+1}$. For $n\geq5$ this gives an isomorphism [@KrannichKupersMezher2025, (3), p. 4]

$$
\pi_0\operatorname{Diff}(D^{n},\partial)\cong\Theta_{n+1}.
$$

Now think of $D^n$ as $D^{n-k}\times D^k$. A family of diffeomorphisms of the small disc $D^k$, with parameters in $D^{n-k}$, is one diffeomorphism of $D^n$: one that moves each point only in the last $k$ directions. This gives a map

$$
\pi_{n-k}\operatorname{Diff}(D^k,\partial)\to\pi_0\operatorname{Diff}(D^n,\partial)\cong\Theta_{n+1},
$$

and its image $\Gamma_{(k)}$ consists of the spheres that come from the disc $D^k$. The smaller $k$ can be, the more special the sphere. This is the *Gromoll filtration*, here with the numbering of Crowley, Schick and Steimle [@CrowleySchickSteimle2018, p. 2].

In dimension 7 it shows something at once. All 28 spheres come from $D^5$. At most 14 of them come from $D^4$, by a theorem of Weiss, and only the usual one comes from $D^3$ [@CrowleySchickSteimle2018, table on p. 24]. So Milnor's generator needs five of the six directions.

## A bracket makes a sphere that does not bound

Some very deep spheres are of another kind. A sphere $\Sigma$ of dimension $8j+1$ or $8j+2$ has an invariant $\alpha(\Sigma)\in\mathbb{Z}/2$: the index of the Dirac operator, or in the stems the part that belongs to Adams's elements $\mu$ and $\eta\mu$. If it is 1, the sphere bounds no spin manifold at all. The first such spheres have dimensions 9 and 10.

**All these dimensions have such a sphere that comes from $D^6$**, and it can be chosen of order 2 [@CrowleySchickSteimle2018, Theorem 1.1 and its proof, pp. 2 and 8]. The proof writes it down as a [Toda bracket](/notes/toda-brackets/). Let $a$ be the element of order 2 in $\Theta_7\cong\mathbb{Z}/28$, the sum of 14 Milnor spheres. Then every element of

$$
\langle\eta,2,a\rangle\subset\Theta_9,\qquad\langle\eta^2,2,a\rangle\subset\Theta_{10}
$$

has $\alpha=1$, and in the higher dimensions $\mu_{8j-7}$ and $\eta\mu_{8j-7}$ take the place of $\eta$ and $\eta^2$ [@CrowleySchickSteimle2018, Theorem 1.11, p. 8, and Theorem 3.1]. (The paper works with the space $PL_6/O_6$ for the disc $D^6$; we have written the image in $\Theta_*=\pi_*(PL/O)$.)

This is odd at first sight. The sphere $a$ bounds a manifold with trivial tangent bundle, and no stable stem sees it. The bracket turns it into spheres that the stems see and that bound nothing with a spin structure. It has a consequence for the whole system of spheres. At an odd prime the spheres that bound a parallelizable manifold are a direct factor, and even the space $PL/O$ is a product of two spaces, one for each kind. At the prime 2 there is no such factor [@CrowleySchickSteimle2018, Theorem 1.12, p. 8]. The reason fits in two lines: in a factor made of the first kind only, the bracket $\langle\eta,2,a\rangle$ would again be of the first kind. But those spheres have $\alpha=0$.

## What two points of a sphere can see

Can one tell an exotic sphere from the round one by looking at a few points at a time? For one point the answer is no. For two it is yes, as far as the stems go. Take all configurations of at most $k$ points in $\Sigma$, with a frame at each point, together with the maps that forget a point or split one into two nearby points. Krannich, Kupers and Mezher show: for $1<k<\infty$ and dimension $d\not\equiv1$ modulo 4, two homotopy spheres have the same system of this kind exactly if their difference bounds a parallelizable manifold [@KrannichKupersMezher2025, Theorem A, p. 2] (a preprint, we did not check the proof). So two points see the class of the sphere in $\pi^s_d/\operatorname{im}J$ and nothing else, and a hundred points see no more.

| dimension | 7 | 8 | 10 | 11 | 14 | 15 | 16 | 18 | 19 |
|---|---|---|---|---|---|---|---|---|---|
| spheres | 28 | 2 | 6 | 992 | 2 | 16256 | 2 | 16 | 523264 |
| kinds that two points distinguish | 1 | 2 | 6 | 1 | 2 | 2 | 2 | 16 | 2 |

(The second row is the order of $\Theta_d/bP_{d+1}$, from the table in the essay on [exotic spheres](/notes/exotic-spheres/).) What is seen lies in the maps between the configuration spaces. No single one of these spaces, taken alone, distinguishes two spheres (p. 3).

**Physics does not see Milnor's sphere.** A topological quantum field theory assigns to each closed manifold of dimension $d-1$ a vector space, and to each $d$-dimensional manifold between two of them a linear map, so that gluing becomes composition. Gripaios and Randal-Williams show that no such theory in dimension $4k-1$ notices if one glues in a homotopy sphere that bounds a parallelizable manifold [@GripaiosRandalWilliams2026, Theorem 1, p. 1] (a preprint). So all 28 smooth structures on $S^7$ look the same to it. The proof rests on a property of the mapping class groups of $\#^g(S^{2k-1}\times S^{2k-1})$ for large $g$: these spheres lie in every subgroup of finite index, and a group of matrices cannot see such elements. The spheres of the bracket construction, which bound no spin manifold, can be detected by theories with super vector spaces (p. 1 there, after Reutter and Schommer-Pries).

## A sphere acts on other manifolds

Let $W_g$ be the connected sum of $g$ copies of $S^n\times S^n$, a manifold of dimension $2n$ with $n\geq3$. Its diffeomorphisms, up to isotopy and preserving the orientation, form a group, and Galatius and Randal-Williams computed the largest abelian quotient of (almost) this group. For $g\geq5$ it is the sum of a bordism group and a small group that depends on $n$ only: $(\mathbb{Z}/2)^2$ for even $n$, $0$ for $n=3,7$, and $\mathbb{Z}/4$ for the other odd $n$ [@GalatiusRandalWilliams2016, Theorem 1.3, p. 2] (for diffeomorphisms that fix a disc). The bordism group is in many cases $\pi^s_{2n+1}/\operatorname{im}J$. So the stems can be read off from the symmetries of the simplest manifolds:

| $n$ | 3 | 4 | 5 | 6 | 7 | 9 |
|---|---|---|---|---|---|---|
| $\pi^s_{2n+1}/\operatorname{im}J$ | $0$ | $(\mathbb{Z}/2)^2$ | $0$ | $\mathbb{Z}/3$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ |
| the small group | $0$ | $(\mathbb{Z}/2)^2$ | $\mathbb{Z}/4$ | $(\mathbb{Z}/2)^2$ | $0$ | $\mathbb{Z}/4$ |
| abelian quotient | $0$ | $(\mathbb{Z}/2)^4$ | $\mathbb{Z}/4$ | $(\mathbb{Z}/2)^2\oplus\mathbb{Z}/3$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2\oplus\mathbb{Z}/4$ |

The last row is printed for $n\leq7$ by Galatius and Randal-Williams [@GalatiusRandalWilliams2016, Table 1, p. 2] and for $n=9$ by Krannich [@Krannich2020Mapping, Table 3, p. 4]. The first row is from our stems, and the sums agree. The $\mathbb{Z}/3$ for $n=6$ is $\alpha_1\beta_1$ in the 13-stem.

Now add an exotic sphere $\Sigma$ of dimension $2n$ to $W_g$. The new manifold is homeomorphic to the old one. Its symmetries can be different, and the reason is a product in the stems. If $\eta\cdot[\Sigma]$ is not zero, in the same bordism group as before, then the abelian quotient of $W_g\#\Sigma$ is smaller than that of $W_g$ by a factor 2. For $g\geq2$ this is the only way for the two abelian quotients to differ [@Krannich2021Characteristic, Theorem B, p. 2]. It happens in the first possible dimension: the exotic 8-sphere is the class $\varepsilon$, and $\eta\varepsilon\neq0$ [@Krannich2021Characteristic, Proposition 2.11, p. 11]. At the prime 3 there is a similar effect in the third homology, for the 10-spheres of order divisible by 3 (Theorem D and Corollary E, p. 2). The product behind it is $\nu\beta_1$, that is $\alpha_1\beta_1$ again.

## One exception, in dimension 23

Take two copies of a disc bundle of rank $n+1$ over $S^{n+1}$, for odd $n$, that generates the bundles with a section, and plumb them together, so that they cross in one point. The boundary is a homotopy sphere $\Sigma_Q$ of dimension $2n+1$. Galatius and Randal-Williams expected that $\Sigma_Q$ always bounds a parallelizable manifold as well, as in all cases that had been computed. Burklund, Hahn and Senger and Burklund and Senger settled the question, with one exception: **it holds for all odd $n\geq3$ except $n=11$** [@Krannich2020Mapping, Conjecture 3.7 and Remark 3.8, p. 14]. So in dimension 23 there is a sphere that bounds a very simple manifold, a union of two disc bundles, and that the 23-stem sees modulo the image of J. Its class is $\eta^3\bar\kappa$.

One can allow more general manifolds. A sphere of dimension $2n-1$ that bounds an $(n-1)$-connected manifold also bounds a parallelizable one, for every $n>2$ except 9 and 12 [@BurklundSenger2020, Theorem 1.4, p. 3]. The exception $n=12$ is the one above. For $n=9$ the spheres of dimension 17 with the class $\eta\eta_4$ bound an 8-connected manifold.

## Manifolds that swallow spheres

Gluing in an exotic sphere need not change a manifold at all. The exotic 8-sphere disappears in the quaternionic plane: $\mathbb{HP}^2\#\Sigma\cong\mathbb{HP}^2$. More generally let $M$ be a simply connected manifold of dimension $2m\neq4$ whose homology is that of a projective plane, one $\mathbb{Z}$ in each of the degrees $0,m,2m$. Kramer and Stolz showed that then $M\#\Sigma\cong M$ for every homotopy sphere $\Sigma$ [@KramerStolz2007, Theorem A, p. 2].

Such planes are easy to find, and they return to where the exotic spheres began. Take the bundle of 4-discs over $S^4$ with Euler class 1 and Pontryagin class $2(1+2t)$. Its boundary is [Milnor's sphere](/notes/exotic-spheres/#dimension-7) $M_k$ with $k=1+2t$. If that is the usual 7-sphere, one can close it with an 8-disc and gets a smooth plane. By the theorem of Eells and Kuiper this happens exactly if $t(t+1)/56$ is an integer [@KramerStolz2007, Proposition 1.2, p. 4], so for

$$
t\equiv0,7,48,55\pmod{56}.
$$

This agrees with the count of the triangular numbers modulo 28 in the other essay. The case $t=0$ is $\mathbb{HP}^2$. The next one is $t=7$, with $k=15$: a smooth manifold with the homology of $\mathbb{HP}^2$ and with $p_1^2=4\cdot15^2=900$ instead of 4. In dimension 16 the same works with $S^8$, with $16256$ in place of $56$, and the first new plane has $t=127$.

For which manifolds does this happen? For those of dimension $2n$ that are $(n-1)$-connected, with $n\geq3$, there is a complete answer. They never swallow an exotic sphere, except in the dimensions 8, 16 and 18 [@SengerZhang2025, Theorem 1.3, p. 2]:

| dimension | what can be swallowed | when |
|---|---|---|
| 8 | $\Theta_8\cong\mathbb{Z}/2$ | if 8 does not divide $p_1$ |
| 16 | $\Theta_{16}\cong\mathbb{Z}/2$ | if 24 does not divide $p_2$ |
| 18 | $\mathbb{Z}/8\subset\Theta_{18}\cong\mathbb{Z}/8\oplus\mathbb{Z}/2$ | if the stable normal bundle is not trivial on some 9-sphere |

In the stems these are the classes $\varepsilon$, $\eta_4$ and $[h_2h_4]$ (Theorem 1.7, p. 3). An example in dimension 18 is the non-trivial bundle of 9-spheres over $S^9$ (Remark 1.4, p. 2). A theorem of Wall from 1967 would give another answer. It is not correct, as Frank noticed in 1974 (Remark 1.8, p. 3).

## Which spheres can be curved?

A round sphere has positive curvature everywhere. The weakest sense of this is positive *scalar* curvature, an average over all directions. For a simply connected closed spin manifold of dimension at least 5 Stolz found the exact condition: a metric of positive scalar curvature exists if and only if $\alpha=0$ [@RosenbergStolz2022, Theorem 1.6, p. 4]. So the same invariant that the bracket above makes non-zero forbids such a metric. As $\alpha$ is a homomorphism, it cuts the group in two equal halves in every dimension where it is not zero. In dimension 9, 4 of the 8 spheres have no metric of positive scalar curvature, in dimension 10 it is 3 of 6, in dimension 17 it is 8 of 16, and in dimension 18 again 8 of 16. In the dimensions that are not 1 or 2 modulo 8 every exotic sphere has one.

## A bundle that only smooth eyes can see

Families of discs also know something about vector bundles. Let $f\colon S^{17}\to S^{11}$ be the non-zero class, which is $\nu^2$ in the 6-stem, and pull the tangent bundle of $S^{11}$ back along $f$. Crowley, Schick and Steimle show that the result is not trivial as a vector bundle of rank 11 over $S^{17}$. If one allows homeomorphisms of the fibres $\mathbb{R}^{11}$, it becomes trivial [@CrowleySchickSteimle2020, Corollary 1.2, p. 2]. They know of no earlier example over a sphere. The bundle comes from a family of diffeomorphisms of $D^{11}$ with five parameters. The homotopy sphere that this family makes has dimension 17 and the class $\eta\eta_4$ in $\pi^s_{17}/\operatorname{im}J$, with Mahowald's $\eta_4$ in the 16-stem (Lemma 2.2, p. 3).
