Dimension 4 is the place where the smooth world is strangest, and one would not look there for the stable stems. They live in high dimensions, and [the classification of manifolds by homotopy theory](/notes/exotic-spheres/) begins with dimension 5. But the equations of physics that are used to study four-manifolds are, in the end, maps between spheres. The most famous four-manifold, the K3 surface, is $\eta$.

## Which forms are possible?

Two surfaces in a closed oriented four-manifold $M$ meet in finitely many points. Counting them with signs gives a symmetric bilinear form on $H^2(M)$. For a manifold that is simply connected this form says almost everything about its topology. Which forms occur?

We look at spin manifolds. There the form is even. An indefinite even form is made of two blocks: the form $E_8$ of rank 8, which is definite, and the plane $H=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. By a theorem of Rokhlin the number of blocks $E_8$ in a smooth manifold is even. A definite form other than 0 cannot occur, by a theorem of Donaldson [@HopkinsLinShiXu2022, Theorem 1.6, p. 3]. So the form is

$$
2p\,E_8\oplus q\,H,\qquad\text{with }b_2=16p+2q\text{ and signature }\pm16p.
$$

The K3 surface, which is the set of zeros of a quartic such as $x^4+y^4+z^4+w^4$ in $\mathbb{CP}^3$, has $p=1$ and $q=3$. The product $S^2\times S^2$ has $p=0$ and $q=1$. With connected sums of these two one gets all pairs with $q\geq3p$.

**The 11/8 conjecture** of Matsumoto says that there are no others. In terms of numbers: $b_2\geq\frac{11}8|\text{signature}|$ [@HopkinsLinShiXu2022, Conjectures 1.7 and 1.9, p. 4]. This is one of our [open problems](/open/).

## An equation becomes a map of spheres

The Seiberg–Witten equations on $M$ are a map between two spaces of infinite dimension. Up to a compact part the map is linear, and one can cut it down to finite dimensions. What is left is a map between spheres. It is symmetric under the group $\operatorname{Pin}(2)$, which consists of the quaternions $e^{i\theta}$ and $je^{i\theta}$. For a spin manifold with $b_1=0$ one gets, stably, an equivariant map [@HopkinsLinShiXu2022, Theorem 1.14, pp. 6–7]

$$
S^{p\mathbb{H}}\to S^{q\tilde{\mathbb{R}}},
$$

where the group multiplies the quaternions $\mathbb{H}$ from the left, and acts on the line $\tilde{\mathbb{R}}$ by a sign: $e^{i\theta}$ as $+1$ and $j$ as $-1$. The points $0$ and $\infty$ go to $0$ and $\infty$.

For $p=1$ and $q=3$ everyone can write down such a map. Send a quaternion $x$ to

$$
x\mapsto\bar x\,i\,x.
$$

The result has no real part, so it lies in a space of dimension 3. If $x$ is replaced by $e^{i\theta}x$, nothing changes, and if $x$ is replaced by $jx$, the sign changes, since $\bar j\,i\,j=-i$. On the unit sphere this is the [Hopf map](/notes/hopf-fibrations/) $S^3\to S^2$. (The formula is our example.)

So a question about manifolds has turned into one about spheres: for which $p$ and $q$ is there an equivariant map that fixes $0$ and $\infty$? Where there is none, there is no manifold. Furuta showed with K-theory that $q\geq2p+1$ is necessary for $p\geq1$. Hopkins, Lin, Shi and Xu found the full answer for $p\geq2$ [@HopkinsLinShiXu2022, Theorem 1.21, p. 9]. The map exists exactly if

| $p$ modulo 8 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| $q-2p$ is at least | 2 | 2 | 3 | 3 | 2 | 2 | 3 | 4 |

The period 8 is also that of [Bott](/notes/bott-periodicity/) (our remark). The proof goes through cell structures and uses elements of the stems, among them $\eta$, $\nu$ and the image of J.

It follows that every closed simply connected smooth spin manifold of dimension 4 that is not homeomorphic to $S^4$, $S^2\times S^2$ or K3 satisfies [@HopkinsLinShiXu2022, Corollary 1.13, p. 5]

$$
b_2\geq\tfrac{10}8|\text{signature}|+4.
$$

Compare the smallest $q$ in the three statements:

| $p$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| Furuta | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 |
| an equivariant map exists | 3 | 6 | 9 | 11 | 12 | 14 | 17 | 20 |
| conjecture | 3 | 6 | 9 | 12 | 15 | 18 | 21 | 24 |

For $p\leq3$ the last two lines agree, so there the conjecture holds. The first open case is $p=4$, $q=11$. Because the middle line is exact, the spheres alone cannot decide it: the map exists. One would have to use more of the equations than the homotopy class of a map [@HopkinsLinShiXu2022, Remark 1.23, p. 9].

## K3 is η

One can also forget the symmetry, or a part of it. Then the map of a manifold is an element of a stem, and more information is in it than in the integers that Seiberg and Witten count. If $M$ has an almost complex structure and $b_1=0$, the element lies in the first stem $\pi^s_1=\mathbb{Z}/2$. It is $\eta$ exactly if $b_2^+\equiv3$ modulo 4 and the integer invariant is odd [@Bauer2004, Proposition 4.4, p. 15]. The K3 surface has $b_2^+=3$ and the integer 1, so K3 is $\eta$.

Bauer proved that the connected sum of manifolds corresponds to the product of their maps [@Bauer2004, Theorem 1.1, p. 1]. Now one can calculate with manifolds as with the stems:

| manifold | element |
|---|---|
| $K3$ | $\eta$ |
| $K3\,\#\,K3$ | $\eta^2$ |
| $K3\,\#\,K3\,\#\,K3$ | $\eta^3=12\nu$ |
| four copies | $\eta^4=0$, but not zero if one keeps the circle |
| five and more | $0$ |

[@Bauer2004, Proposition 4.5, pp. 15–16]. The integer invariants see nothing here: they are zero for every sum of two manifolds with $b_2^+>0$. The homotopy classes still see something for two, three and four summands. From five summands on the invariant lies in a group without torsion, and so it is zero.

With this Bauer could show, for example: if a sum of two symplectic manifolds, each with $b_1=0$ and $b_2^+\equiv3$ modulo 4, is cut in two, neither part has $b_2^+\equiv1$ modulo 4 [@Bauer2004, Corollary 1.2, p. 2].

For four summands the condition in the paper needs [a correction](/corrections/bauer_2004_four_summands/). It does not concern four copies of K3.

## A twist that is 12ν

Cut $K3\,\#\,K3$ along the sphere $S^3$ in the neck, and glue it again so that the slices of the neck turn slowly around an axis, from 0 to a full rotation. This is the *Dehn twist* along $S^3$. Turning twice can be undone, because $\pi_1\operatorname{SO}(4)=\mathbb{Z}/2$. Can one undo it once?

With homeomorphisms one can. With diffeomorphisms one cannot, as Kronheimer and Mrowka showed [@KronheimerMrowka2020, Theorem 1.1, p. 1]. If the twist could be undone, a certain family of four-manifolds over a circle would be a product. The family has an element in the third stem, one degree higher than that of $K3\,\#\,K3$ because of the circle. The circle contributes one more $\eta$, and the element is

$$
\eta\cdot\eta\cdot\eta=\eta^3=12\nu\neq0
$$

[@KronheimerMrowka2020, Proposition 5.1, p. 11, and pp. 12–13]. The proof uses that $\eta^3$ is not zero in [the third stem](/notes/why-24/).

It has been known since the 1960s that many differences between smooth four-manifolds disappear after one adds copies of $S^2\times S^2$, and for a long time one copy was enough in all known cases. Lin showed that the Dehn twist on $K3\,\#\,K3$ is not undone by one copy [@Lin2023, Theorem 1.2, p. 3]. For this one needs the full symmetry $\operatorname{Pin}(2)$ again.

Another motion called a Dehn twist, on the tangent vectors of a sphere, has an order that [the Kervaire invariant](/notes/kervaire-invariant-one/) decides.
