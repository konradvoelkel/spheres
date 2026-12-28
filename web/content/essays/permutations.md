The first three stable stems are $\mathbb{Z}/2$, $\mathbb{Z}/2$ and $\mathbb{Z}/24$. All three can be read off from groups of permutations, and four things to permute are enough: a transposition gives $\eta$, two commuting permutations give $\eta^2$, and a group with 24 elements gives $\nu$.

## Stable stems from finite sets

Let $\Sigma_n$ be the group of permutations of $n$ things and $\Sigma_\infty$ the union of all of them. A theorem of around 1970, named after Barratt, Priddy and Quillen, says that $\mathbb{Z}\times B\Sigma_\infty^+$ is the space $\Omega^\infty S^\infty$, whose homotopy groups are the stable stems [@Mitchell1994LQ, p. 182]. The plus sign means a change of the classifying space $B\Sigma_\infty$ that makes the fundamental group abelian and leaves the homology as it is. In a slogan: the stable stems are the K-theory of finite sets.

Quillen's notebook has the argument, by comparing homology, on 23 March 1970 [@QuillenNotebooks, 1970-7, p. 7]. At the congress in Nice in the same year Graeme Segal called it a theorem of Barratt and Quillen [@Segal1971, p. 62], and in 1972 Quillen's own notes call it the theorem of Barratt, Priddy and Segal [@QuillenNotebooks, 1972-8, p. 9].

Why should finite sets know about spheres? The notes of 1972 have a picture [@QuillenNotebooks, 1972-8, p. 46].

{{signedpoints}}

A state is a pair of finite sets, the positive and the negative points. In one step the points may be renamed, and a positive and a negative point may appear together. The number of positive points minus the number of negative ones never changes. It is the degree, and it gives the stem 0, $\mathbb{Z}$. The higher stems are what one finds in the ways to go from a state back to itself. This is close to the oldest definition of the stems, by Pontryagin: there $\pi^s_0$ is made of points with signs, up to appearing and cancelling in pairs.

## Three covers

The space $B\Sigma_\infty^+$ has $\pi^s_1,\pi^s_2,\dots$ as its homotopy groups. Take away the lowest group, and the next one becomes visible in homology, by the [theorem of Hurewicz](/techniques/hurewicz/). Here each step is again a group [@EpaGanter2016, Theorem 5.2 and p. 17]:

$$
\pi^s_1=H_1(\Sigma_\infty),\qquad \pi^s_2=H_2(A_\infty),\qquad \pi^s_3=H_3(\tilde A_\infty).
$$

$A_n$ is the group of even permutations, and $\tilde A_n$ is its double cover. To get it, let a permutation act on $\mathbb{R}^n$ by moving the coordinates. An even permutation is then a rotation, and it has two lifts to the group $\operatorname{Spin}(n)$.

How many things must one permute? The maps from $\Sigma_n$, $A_n$ and $\tilde A_n$ to these three groups are isomorphisms in the following cases. Epa and Ganter take the lemma from Hausmann and add $n=4$ in the last line [@EpaGanter2016, Lemma 5.3, p. 17].

| Stem | Group | Homology | Isomorphism for |
|---|---|---|---|
| 1 | $\Sigma_n$ | $H_1$ | $n\geq2$ |
| 2 | $A_n$ | $H_2$ | $n=4,5$ and $n\geq8$ |
| 3 | $\tilde A_n$ | $H_3$ | $n=4,8$ and $n\geq11$ |

## Four things

**Stem 1.** $H_1$ is the largest abelian quotient. For permutations it is the sign. So $\eta$ is a transposition, and $2\eta=0$ says that exchanging two things twice does nothing.

A cycle of three things is an even permutation, so it is zero in this stem. In algebra one can watch it become trivial. Let the three points move on the three coordinate axes, so that the coordinates $x,y,z$ always add up to $t$. For $t\neq0$ they are three points, and the cycle permutes them. For $t=0$ they have run together in the origin and left a fat point with two tangent directions. There the cycle acts by the matrix

$$
\begin{pmatrix}0&-1\\1&-1\end{pmatrix},
$$

which has determinant 1 and is a product of elementary matrices, so it can be deformed into the unit matrix. This works over the integers [@HoyoisJelisiejewNardinTotaroYakerson2021, Remark 3.7, pp. 8–9]. Two points on two axes run together in the same way, and the exchange acts by $-1$ on the one direction that is left (our remark). The determinant $-1$ cannot be deformed away. It is the image of $\eta$ in the K-theory of $\mathbb{Z}$.

**Stem 2.** Take the permutations $a=(12)(34)$ and $b=(13)(24)$. They commute, so they define a map from a torus to $BA_4$. Their lifts to $\tilde A_4$ do not commute: they are the quaternions $\pm i$ and $\pm j$ (up to the choice of axes), and $ij=-ji$. This sign is $\eta^2$. For stem 2 as for [Pontryagin's framed surfaces](/notes/history/), a torus is what carries the class.

**Stem 3.** The group $\tilde A_4$ has 24 elements. As quaternions they are

$$
\pm1,\quad\pm i,\quad\pm j,\quad\pm k,\quad\tfrac12(\pm1\pm i\pm j\pm k).
$$

It acts on the sphere $S^3$ of unit quaternions by multiplication, and no element except 1 has a fixed point. The quotient $S^3/\tilde A_4$ is a closed manifold, its fundamental class generates $H_3(\tilde A_4)=\mathbb{Z}/24$, and this class goes to $\nu$ [@EpaGanter2016, Lemma 5.9, p. 21]. So here the 24 is the number of elements of a group.

The subgroups of $\tilde A_4$ give the multiples of $\nu$. For a subgroup $H$ with $h$ elements, $S^3/H$ covers $S^3/\tilde A_4$ with $24/h$ sheets, and so its fundamental class goes to $\frac{24}h\nu$ (our step).

| Subgroup | Elements | Class | |
|---|---|---|---|
| $\tilde A_4$ | 24 | $\nu$ | generates the stem |
| $\{\pm1,\pm i,\pm j,\pm k\}$ | 8 | $3\nu$ | generates the 2-primary part $\mathbb{Z}/8$ |
| cyclic | 6 | $4\nu$ | |
| cyclic | 4 | $6\nu$ | |
| cyclic | 3 | $8\nu$ | generates the 3-primary part $\mathbb{Z}/3$ |
| $\{\pm1\}$ | 2 | $12\nu=\eta^3$ | the quotient is $\mathbb{RP}^3$ |
| $\{1\}$ | 1 | $24\nu=0$ | |

With five things one gets a famous manifold. $\tilde A_5$ has 120 elements, and $S^3/\tilde A_5$ is Poincaré's homology sphere. It is covered by $S^3/\tilde A_4$ with 5 sheets, so 5 times its class is $\nu$. As $5\cdot5=25\equiv1$ modulo 24, its class is $5\nu$ (our step). It generates the stem as well, but $H_3(\tilde A_5)=\mathbb{Z}/120$ is larger than the stem. This is why $n=5$ is missing in the last line of the table above.

## Copies instead of additions

The slogan rests on adding sets: $\Sigma_m\times\Sigma_n\to\Sigma_{m+n}$. One can also multiply them, $\Sigma_m\times\Sigma_n\to\Sigma_{mn}$. McDuff and Segal asked what the same construction gives if one takes only sets with $1,p,p^2,\dots$ elements and multiplies [@McDuffSegal1976, example (iv), pp. 283–284]. From degree 1 on, the answer is the stable stems again, but with $p$ inverted: the primary part at $p$ has gone.

One can see why. Passing from $n$ to $pn$ things now means taking $p$ copies of everything, and in the stems this is multiplication by $p$. Doing it for ever makes $p$ invertible. A transposition becomes two transpositions for $p=2$, and $2\eta=0$. Of the 24 classes in stem 3 only $\mathbb{Z}/3$ remains.

## From permutations to matrices

(If the entries of the matrices are themselves stable maps, one gets [matrices over the sphere](/notes/matrices-over-the-sphere/).) A permutation is a matrix with a single 1 in each row and column. Let the 1 be any number $\neq0$ of an infinite field $F$, and one has the *monomial* matrices. How much of the K-theory of $F$ do they give? In degree 1 and 2 everything. In degree 3 what is missing is a group with a geometric origin [@Suslin1990Bloch, Theorem 5.1, p. 194]:

$$
K_3(F)/(\text{monomial matrices})\cong B(F)/2c.
$$

$B(F)$ is the *Bloch group*. Its elements are sums of symbols $[x]$, one for each number $x\neq0,1$. Think of $[x]$ as a tetrahedron in hyperbolic space whose four corners at infinity have the cross-ratio $x$. If five points are given, one can cut the solid between them in two ways into tetrahedra, and this gives a relation between five symbols. A sum belongs to $B(F)$ if $\sum x\otimes(1-x)$ vanishes in $F^*\otimes F^*$, where one sets $x\otimes y=-y\otimes x$ [@Suslin1990Bloch, §1, p. 181]. The element $c=[x]+[1-x]$ is the same for every $x$, and $6c=0$ [@Suslin1990Bloch, Lemmas 1.3 and 1.5, p. 181].

For $F=\mathbb{Q}$ the group $B(\mathbb{Q})$ is cyclic of order 6 and generated by $c$ [@Suslin1990Bloch, Corollary 5.3, p. 194]. So the quotient above has two elements: the permutations give $\mathbb{Z}/24$, the matrices $K_3(\mathbb{Q})=\mathbb{Z}/48$, and numbers in place of 1 do not help. That $c$ really has order 6 is seen by a function, the dilogarithm $\sum x^n/n^2$ with a correction, which takes the value $\pi^2/6$ at 1 [@Suslin1990Bloch, p. 183].

And the transposition $\eta$? On K-theory it acts as multiplication by the number $-1$, and in degree 3 its image is exactly what homology does not see: the sequence

$$
K_2(F)\xrightarrow{\ \cdot\{-1\}\ }K_3(F)\longrightarrow H_3(\operatorname{SL}(F))\longrightarrow0
$$

is exact [@Suslin1990Bloch, Corollary 5.2 and Lemma 5.2, pp. 192–193]. The proof uses the Hopf map $S^3\to S^2$ itself: on a simply connected H-space, a class in $\pi_3$ that dies in homology comes from $\pi_2$ through it.

## And then?

The next step leaves the groups. To take away $\pi^s_3$ one needs an object with a group in degree 1 and another one in degree 2, a *2-group*, and Epa and Ganter study it. Its fourth homology is $\pi^s_4=0$ [@EpaGanter2016, p. 21].

For every single stem finitely many things are enough, because the homology of $\Sigma_n$ in a fixed degree does not change any more for large $n$. But the homology of the symmetric groups is known completely and the stable stems are not. The difficulty is in passing from homology to homotopy, as it is for the spheres themselves.

If one replaces finite sets by finite sets with an action of a group, one gets [Segal's conjecture](/notes/segals-conjecture/). If one replaces them by the free abelian groups that they span, one gets the K-theory of the integers, and [the image of J](/notes/image-of-j/#what-the-k-theory-of-the-integers-keeps) and Adams's elements $\mu$ are all that can survive.
