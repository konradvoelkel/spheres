Algebraic vector bundles on smooth affine varieties are classified by maps into a motivic space. So the question whether a bundle $E$ of rank $r$ splits off a trivial line bundle, $E\cong E'\oplus\mathcal{O}$, becomes a lifting problem, and the
obstructions have coefficients in the homotopy sheaves of $\mathbb{A}^r\smallsetminus0$. This is why algebraic geometers compute the first homotopy sheaves of these [motivic spheres](/motivic-unstable/).

## Bundles as homotopy classes

Let $V_r(X)$ be the set of isomorphism classes of rank $r$ vector bundles on $X$, and $\mathrm{BGL}_r$ the infinite Grassmannian of $r$-planes. As in topology, maps to it classify bundles; this is *affine
representability*: for every $r\geq0$

$$
V_r(X)\cong[X,\mathrm{BGL}_r]_{\mathbb{A}^1}\qquad\text{for } X \text{ smooth and affine over } k,
$$

where $k$ is any field, or $\mathbb{Z}$, or a Noetherian ring that is regular over a Dedekind domain with perfect residue fields [@AsokHoyoisWendt2017, Theorem 1 and Theorem 5.2.3]. Morel proved it first, for perfect fields and $r\neq2$ [@Morel2012, Theorem 29]; our locators refer to his manuscript.

"Affine" cannot be dropped. The right side does not change when $X$ is replaced by $X\times\mathbb{A}^1$, but there is a rank 2 bundle on $\mathbb{A}^1\times\mathbb{P}^1$ whose restrictions to $0$ and $1$ are not isomorphic [@Morel2012, Remark 31].

## Splitting off a line

From here on $k$ is a perfect field. Adding a trivial line bundle is a map $\mathrm{BGL}_{r-1}\to\mathrm{BGL}_r$, with homotopy fibre $\mathbb{A}^r\smallsetminus0$ [@AsokFasel2015JAMS, p. 3]. A nowhere vanishing
section of $E$ chooses a point in each fibre. For $r\geq3$, [obstruction theory](/techniques/obstruction_theory/) gives successive obstructions

$$
o_i\in H^{i+1}\bigl(X;\ \pi_i^{\mathbb{A}^1}(\mathbb{A}^r\smallsetminus0)(\det E)\bigr),\qquad i\geq r-1,
$$

each defined when the previous ones vanish, and depending on choices [@AsokFasel2015JAMS, §6.2, pp. 28–29]. This is Nisnevich cohomology, and $(\det E)$ denotes a twist of the [sheaf](/notes/homotopy-sheaves/) by the determinant line bundle. It
starts at $i=r-1$ because the lower homotopy sheaves vanish; the first one is [$\KMW_r$](/techniques/milnor_witt_k_theory/). It stops because $H^j(X;-)=0$ for $j>d=\dim X$. So for $r\leq d$ there remain, by our count, the $d-r+1$ groups with $r-1\leq i\leq d-1$ (the last row is for $r\geq3$; for $r=2$ see the worked case):

| Rank | Obstructions | $E$ splits off a trivial line bundle |
|---|---|---|
| $r>d$ | none | always (Serre) |
| $r=d$ | $H^d(X;\KMW_d(\det E))$ | if and only if the Euler class $e(E)$ vanishes |
| $r=d-1$ | $H^{d-1}(X;\KMW_{d-1}(\det E))$ and $H^d(X;\pi_{d-1}^{\mathbb{A}^1}(\mathbb{A}^{d-1}\smallsetminus0)(\det E))$ | if and only if the first vanishes and, for some choice, the second too |

The first row holds over every field [@AsokFasel2021ICM, Theorem 1]. For the second, the survey also says "a field" [@AsokFasel2021ICM, Theorem 4.2.2], but it refers to Morel, whose theory needs a perfect field [@AsokFasel2021ICM, §3.5]; his own statement is for $r\geq4$ and trivial determinant [@Morel2012, Theorem 32].

## Euler class and Chern class

The map from $\KMW_d$ to Milnor K-theory $\KM_d$ sends $e(E)$ to the top Chern class $c_d(E)$ in $H^d(X;\KM_d)=\mathrm{CH}^d(X)$, the group of zero-cycles modulo rational equivalence [@Morel2012, Remark 33]. If $k$ is algebraically closed and $r=d$, no information is lost: $E$ splits off a trivial line bundle if and only if
$c_d(E)=0$. This is a theorem of Murthy (1994), quoted in [@AsokFasel2015JAMS, p. 2].

Over $\mathbb{R}$ the Chern class is not enough, by an example of Swan, quoted in [@AsokFaselLerbet2025, p. 2]; we add the short argument. Let $X$ be the quadric $x^2+y^2+z^2=1$ over $\mathbb{R}$ and $T$ its tangent bundle, so $r=d=2$. The normal bundle is trivial, so $T\oplus\mathcal{O}\cong\mathcal{O}^3$ and $c_2(T)=0$. But if $T$ split off a trivial line
bundle, the real sphere would have a nowhere vanishing vector field. So $e(T)\neq0$ by the second row of the table with $r=d=2$. The Chern class forgets the [quadratic forms](/notes/why-quadratic-forms/) in $\KMW$.

## A worked case: rank 2 on a threefold

Let $X$ be a smooth affine threefold over $\mathbb{C}$ and $r=2$. For $i\geq2$ we have $\pi_i(\mathrm{BGL}_2)=\pi_{i-1}(\mathrm{SL}_2)$, and $\mathrm{SL}_2\simeq\mathbb{A}^2\smallsetminus0=S^{3,2}$. So a map $X\to\mathrm{BGL}_2$ is built from a line bundle $L$, the determinant, and the sheaves
$\pi_1$ and $\pi_2$ of $\mathrm{SL}_2$. In the table of [$S^{3,2}$](/motivic-unstable/s/3-2/) they stand in row $t=-2$, columns $0$ and $1$:

| Sheaf | It enters through | which is |
|---|---|---|
| $\pi_1=\KMW_2$ | $H^2(X;\KMW_2(L))$ | $\mathrm{CH}^2(X)$ |
| [$\pi_2$](/motivic-unstable/e/pi_2_0_of_s_3_2/), an extension of $\mathbf{K}^{\mathrm{Sp}}_3$ by $\mathbf{T}'_4$ | $H^3(X;\pi_2(L))$ | $0$ |

The class in the first row is $c_2(E)$; that the group is $\mathrm{CH}^2(X)$ uses that $\mathbb{C}$ is algebraically closed [@AsokFasel2014Duke, Corollary 5.3]. The second group would hold the choices that remain, and there are none. Asok and Fasel conclude that $E\mapsto(c_1(E),c_2(E))$ is a bijection

$$
V_2(X)\cong\mathrm{Pic}(X)\times\mathrm{CH}^2(X)
$$

for smooth affine threefolds over every algebraically closed field of characteristic $\neq2$ [@AsokFasel2014Duke, Theorem 6.6]. If $c_2(E)=0$, then $E$ has the same invariants as $\det E\oplus\mathcal{O}$, so the two are isomorphic: $E$ splits [@AsokFasel2015JAMS, p. 3].

Why is the second group zero? The sheaf is not. Cohomology in the top degree $3$ is a quotient of a sum over the closed points of $X$, and each point contributes the threefold [contraction](/techniques/contractions/) of the sheaf at $\mathbb{C}$
[@AsokBachmannHopkins2023, proof of Theorem 7.1.1, p. 69]. That contraction is the cell (row $t=1$, column $1$)

$$
\pi_{5,3}(S^{3,2})(\mathbb{C})=\mathbb{Z}/2,
$$

[isomorphic to the classical $\pi_5(S^3)$](/motivic-unstable/e/pi_5_3_of_s_3_2_c/). (Reading the proof through the cell is ours.) The $\mathbb{Z}/2$ comes from $\mathbf{K}^{\mathrm{Sp}}_3$ (the contraction of $\mathbf{T}'_4$ [has no sections over $\mathbb{C}$](/motivic-unstable/f/pi2_sl2_contraction_3/) [@AsokFasel2014Duke, proof of Theorem 7.4]), and globally $H^3(X;\pi_2(L))$ is a quotient of $\mathrm{CH}^3(X)/2$ [@AsokFasel2014Duke, Proposition 4.16 and proof of Theorem 6.6].
But $\mathrm{CH}^3(X)$ is divisible, as $X$ is affine [@AsokFasel2014Duke, proof of Theorem 6.6]. (Our sketch: a point of $X$ lies on a closed curve; its normalization $C$ is affine, so $\mathrm{Pic}(C)$ is a quotient of the points of a Jacobian, a divisible group; push forward to $X$.)

Over $\mathbb{R}$ the vanishing of $e(E)$ is not enough: there is an affine open $U\subset\mathbb{P}^3_{\mathbb{R}}$ and a rank 2 bundle on $U$ with trivial determinant and Euler class $0$ that does not split [@AsokFaselLerbet2025, Theorem 2].

## Murthy's splitting conjecture

For $r=d-1$ over an algebraically closed field, Murthy wrote that he knew no bundle with $c_{d-1}(E)=0$ that does not split off a trivial line bundle. That there is none became known as his splitting conjecture [@AsokFasel2015JAMS, Conjecture 1]. Its state, as far as we know in December 2026:

- For $d=2$ it is trivial, as $E$ is a line bundle.
- For $d=3$ and $d=4$ it is a theorem in characteristic $\neq2$ [@AsokFasel2015JAMS, p. 3 and Theorem 2]. The case $d=3$ is the one above; $d=4$ uses [$\pi_3$ of $\mathbb{A}^3\smallsetminus0$](/motivic-unstable/e/pi_3_0_of_s_5_3/).
- For all $d$ it is a theorem in characteristic $0$ [@AsokBachmannHopkins2023, Theorem 7.1.1]. The paper is to appear in the Annals of Mathematics. The new input is a [Freudenthal theorem for $\mathbb{P}^1$-suspension](/techniques/p1_freudenthal/), which controls the next
  homotopy sheaf of [$\mathbb{A}^n\smallsetminus0$](/motivic-unstable/f/abh_first_stem_punctured/) for all $n$ at once.
- In characteristic $p>0$ we found no proof for $d\geq5$, nor for $d=3,4$ in characteristic 2, left open in 2014 [@AsokFasel2015JAMS, Remark 5].

One rank lower, for $r=d-2$, a third sheaf enters: $\pi_{r+1}$ of $\mathbb{A}^r\smallsetminus0$, the next column of the tables.
