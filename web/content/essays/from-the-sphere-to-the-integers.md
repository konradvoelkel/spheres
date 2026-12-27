The sphere spectrum has complicated homotopy groups, the stable stems. The integers, seen as a spectrum, have only one, $\mathbb{Z}$ in degree 0. Between them lies a sequence of steps that anyone can describe: take several points of a sphere at once and forget their order. What happens to the stems on the way? At the first step the whole 2-primary part dies, and something new is born. A theorem from the early 1980s says that this goes on for ever, and always in the same way.

## Points without an order

Let $\operatorname{Sp}^n(X)$ be the space of $n$ points of $X$, where points may coincide and the order does not count. If $X$ has a base point, one can add it to a list, so $\operatorname{Sp}^n(X)\subset\operatorname{Sp}^{n+1}(X)$.

For the sphere $S^2=\mathbb{C}\cup\{\infty\}$ this is a familiar space. An unordered list of $n$ complex numbers is the same as a polynomial of degree $n$ up to a factor, namely the one with these zeros. If the leading coefficients vanish, zeros have gone to infinity. So $\operatorname{Sp}^n(S^2)=\mathbb{CP}^n$. The first step is

$$
S^2=\mathbb{CP}^1\subset\mathbb{CP}^2,
$$

and $\mathbb{CP}^2$ is made from $S^2$ by gluing in a ball along the [Hopf map](/notes/hopf-fibrations/). So the first step kills $\eta$. At the end stands $\mathbb{CP}^\infty$, whose only homotopy group is $\pi_2=\mathbb{Z}$.

Dold and Thom proved that this is so for every sphere: $\operatorname{Sp}^\infty(S^m)$ has only the homotopy group $\pi_m=\mathbb{Z}$. The spaces for all $m$ fit together to spectra

$$
\mathbb{S}=\operatorname{Sp}^1\to\operatorname{Sp}^2\to\operatorname{Sp}^3\to\cdots\to\operatorname{Sp}^\infty=H\mathbb{Z}.
$$

From $\operatorname{Sp}^{n-1}$ to $\operatorname{Sp}^n$ something changes only if $n$ is a power of a prime $p$, and then only the $p$-part [@Schwede2017SymmetricProducts, p. 1].

## Everything dies at once

George Whitehead asked around 1970 what the steps do to homotopy groups. The answer, conjectured then and proved by Nicholas Kuhn for $p=2$ and by Kuhn and Stewart Priddy for odd $p$, is as simple as possible [@Kuhn2015Whitehead, pp. 1 and 4]:

$$
\pi_i(\operatorname{Sp}^{p^k})\to\pi_i(\operatorname{Sp}^{p^{k+1}})\quad\text{is zero on the $p$-parts, for all }i>0.
$$

So the 2-part of every stem in positive degree is gone after one step, the 3-part in $\operatorname{Sp}^3$, the 5-part in $\operatorname{Sp}^5$. In $\operatorname{Sp}^2$ not only $\eta$ dies, but also the 2-parts of $\nu$, $\sigma$ and all the rest. But $\operatorname{Sp}^2$ has new homotopy groups. These die in $\operatorname{Sp}^4$, which again has new ones, and so on.

## What the stems are made of

The new groups come from the quotient of one step by the one before. At $p=2$ let

$$
L(k)=\Sigma^{-k}\operatorname{Sp}^{2^k}/\operatorname{Sp}^{2^{k-1}},\qquad L(0)=\mathbb{S}.
$$

The first one is an old friend: $L(1)$ is the infinite projective space $\mathbb{RP}^\infty$. Whitehead's conjecture is the same as a long exact sequence of 2-primary homotopy groups [@Kuhn2015Whitehead, p. 4]:

$$
\cdots\to\pi_iL(3)\to\pi_iL(2)\to\pi_i\mathbb{RP}^\infty\to\pi^s_i\to0\qquad(i>0).
$$

The end says that every element of a stem comes from $\mathbb{RP}^\infty$, the [theorem of Kahn and Priddy](/notes/matrices-over-the-sphere/#every-stem-comes-from-a-symmetric-group). The rest says what is too much there, what is too much in that, and so on. The lowest cell of $L(k)$ has dimension $2^{k+1}-2-k$, that is 1, 4, 11, 26. So up to stem 10 only the first two count, and the sequence is short:

| $i$ | order of $\pi_iL(2)$ | order of $\pi_i\mathbb{RP}^\infty$ | order of the 2-part of $\pi^s_i$ |
|---|---|---|---|
| 1 | 1 | 2 | 2 |
| 2 | 1 | 2 | 2 |
| 3 | 1 | 8 | 8 |
| 4 | 2 | 2 | 1 |
| 5 | 1 | 1 | 1 |
| 6 | 1 | 2 | 2 |
| 7 | 2 | 32 | 16 |
| 8 | 2 | 8 | 4 |
| 9 | 2 | 16 | 8 |
| 10 | 8 | 16 | 2 |

(We computed the first two columns as the $E_2$ pages of the Adams spectral sequence, assuming that no differentials change the orders. In each line the middle number is the product of the outer ones, as it must be.) In stem 4 one sees the first correction: $\mathbb{RP}^\infty$ has an element of order 2 there, the stem is zero, and the lowest cell of $L(2)$ accounts for it. This gives the first new group: $\pi_5(\operatorname{Sp}^2)$ has 2-part $\mathbb{Z}/2$.

On the $E_2$ pages the same bookkeeping works in every filtration. If each map of the sequence raises the filtration by one, then the ranks of Ext must satisfy an alternating sum. We checked it in the stems 1 to 16. This is a necessary condition and no new proof.

## The sequence runs both ways

The same pieces come from a quite different question. How far is an unstable sphere from its stable groups? A tower of approximations, due to Goodwillie, begins with the stable groups and corrects them step by step. For odd spheres only the steps $p^k$ contribute [@Kuhn2007Towers, Theorem 6.7, p. 268]. For the circle the corrections are the $L(k)$. Now the circle has no homotopy groups above degree 1. So the stable groups and all the corrections must cancel, and they do so in the shortest way: for every $i>0$

$$
0\to\pi^s_i\to\pi_i\mathbb{RP}^\infty\to\pi_iL(2)\to\pi_iL(3)\to\cdots
$$

is exact (2-primary parts; [@Kuhn2015Whitehead, Theorem 1.10, p. 6], for $p=2$ first proved by Behrens, as the text says there). The arrows run against those of the first sequence. Together the two sequences cut every group in the table into two pieces, one that comes from the left and one that goes to the right. That a circle without homotopy knows the same as the way from the sphere to the integers was for a long time only a suspicion.

## From the heights back

A spectrum can be cut into its [chromatic heights](/notes/the-chromatic-picture/). At a prime the sphere can be put together again from them: it is the limit of its approximations by the heights up to $n$ [@Ravenel1992Orange, Theorem 7.5.7]. Is this also so for $K(\mathbb{S})$, the algebraic K-theory of the sphere, which governs the [high-dimensional manifolds](/notes/matrices-over-the-sphere/)?

Almost. Blumberg, Mandell and Yuan showed that in degrees $\geq0$ nothing is lost. But the limit has something more: groups in negative degrees, where $K(\mathbb{S})$ has none. They are made from the K-theory of the integers [@BlumbergMandellYuan2023, Theorem 1.7, p. 2]. Localized at $p$, for $q>0$,

$$
\pi_{-q}\bigl(\lim_nL_nK(\mathbb{S})\bigr)=\operatorname{Hom}(K_{q-2}(\mathbb{Z}),\mathbb{Z}/p^\infty).
$$

With $K_0,\dots,K_4$ of the integers, which are $\mathbb{Z}$, $\mathbb{Z}/2$, $\mathbb{Z}/2$, $\mathbb{Z}/48$ and $0$, this gives:

| degree | $-1$ | $-2$ | $-3$ | $-4$ | $-5$ | $-6$ |
|---|---|---|---|---|---|---|
| $p=2$ | 0 | $\mathbb{Z}/2^\infty$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/16$ | 0 |
| $p=3$ | 0 | $\mathbb{Z}/3^\infty$ | 0 | 0 | $\mathbb{Z}/3$ | 0 |
| $p\geq5$ | 0 | $\mathbb{Z}/p^\infty$ | 0 | 0 | 0 | 0 |

So the heights of $K(\mathbb{S})$ see the integers once more, upside down and below zero. (The numbers are our substitution.)

If the heights are defined by [telescopes](/notes/the-chromatic-picture/#the-telescope-conjecture) instead, one does not even know the answer for the sphere [@BlumbergMandellYuan2023, p. 4]. This is one of our [open problems](/open/).

## With a symmetry

Without a group all steps have the same $\pi_0=\mathbb{Z}$: in degree 0 one only counts points. Now let a finite group $G$ act on the spheres. Then $\pi_0$ of the sphere is the [Burnside ring $A(G)$](/notes/degrees-with-symmetry/), in which one counts sets with an action of $G$, and the way from there to $\mathbb{Z}$ takes several steps. Stefan Schwede determined them [@Schwede2017SymmetricProducts, Theorem 3.12 and Proposition 4.1, pp. 25–26]: $\pi_0^G(\operatorname{Sp}^n)$ is $A(G)$ with the relations

$$
[G/K]=[H:K]\cdot[G/H]\qquad\text{for }K\subset H\text{ with }[H:K]\le n.
$$

For $n=2$ this says: two points that are exchanged count as two points that stay. The first new relation comes from a reflection, the next from a rotation by a third, and so on, until only the number of points is left. For small groups:

| $G$ | $A(G)$ | $n=2$ | $n=3$ | $n=4$ | $n=5$ | $n=6$ |
|---|---|---|---|---|---|---|
| $\Sigma_3$ | $\mathbb{Z}^4$ | $\mathbb{Z}^2$ | $\mathbb{Z}$ | $\mathbb{Z}$ | $\mathbb{Z}$ | $\mathbb{Z}$ |
| $A_4$ | $\mathbb{Z}^5$ | $\mathbb{Z}^3$ | $\mathbb{Z}\oplus\mathbb{Z}/3$ | $\mathbb{Z}$ | $\mathbb{Z}$ | $\mathbb{Z}$ |
| $\Sigma_4$ | $\mathbb{Z}^{11}$ | $\mathbb{Z}^3$ | $\mathbb{Z}\oplus\mathbb{Z}/3$ | $\mathbb{Z}$ | $\mathbb{Z}$ | $\mathbb{Z}$ |
| $A_5$ | $\mathbb{Z}^9$ | $\mathbb{Z}^5$ | $\mathbb{Z}^3\oplus\mathbb{Z}/3$ | $\mathbb{Z}^3$ | $\mathbb{Z}\oplus\mathbb{Z}/5$ | $\mathbb{Z}$ |
| $\Sigma_5$ | $\mathbb{Z}^{19}$ | $\mathbb{Z}^5$ | $\mathbb{Z}^3\oplus\mathbb{Z}/3$ | $\mathbb{Z}^3$ | $\mathbb{Z}\oplus\mathbb{Z}/5$ | $\mathbb{Z}$ |

The rows $\Sigma_3$, $\Sigma_4$ and $A_5$ are Schwede's [@Schwede2017SymmetricProducts, Examples 4.5 to 4.10, pp. 28–30]. The rows $A_4$ and $\Sigma_5$ we computed from the relations; Schwede shows for $\Sigma_5$ only that the end comes at $n=6$ and not before. That the icosahedron needs six points is again the equation of degree 5: $A_5$ has a subgroup of index 6, and the way down to it from the whole group has no smaller steps.
