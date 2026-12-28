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

## How much room a projective space needs

An *immersion* of a manifold in $\mathbb{R}^m$ is a smooth map that may cross itself but has no folds and no corners. The projective plane does not lie in $\mathbb{R}^3$ without crossings, but it can be immersed there: Boy's surface. How large must $m$ be for $\mathbb{RP}^n$?

This is a question about vector bundles. Let $\xi$ be the tautological line bundle on $\mathbb{RP}^n$. The tangent bundle plus a trivial line is $(n+1)\xi$. In an immersion the normal bundle fills up what is missing, so stably it is $-(n+1)\xi$. By a theorem of Hirsch this condition is enough: for $n>8$ the space $\mathbb{RP}^n$ immerses in $\mathbb{R}^{n+k}$ if and only if a certain multiple of $\xi$, namely $(2^{\varphi(n)}-n-1)\xi$, is a bundle of rank $k$ plus a trivial one [@DavisDulaGonzalezMahowald2008, Lemma 2.1, p. 2]. Here $\varphi(n)$ counts the numbers $0<i\leq n$ that are 0, 1, 2 or 4 modulo 8, and $2^{\varphi(n)}$ is the order of $\xi-1$ in real K-theory. These are the numbers of [Bott periodicity](/notes/bott-periodicity/).

So we ask again how many trivial lines [split off](#splitting-off-a-line). Donald Davis keeps a list of what is known [@DavisImmersions]. From it, the smallest $m$ for $\mathbb{RP}^n$:

| $n$ | 2 | 3 | 4–6 | 7 | 8, 9 | 10, 11 | 12 | 13–15 | 16, 17 | 18, 19 |
|---|---|---|---|---|---|---|---|---|---|---|
| $m$ | 3 | 4 | 7 | 8 | 15 | 16 | 18 | 22 | 31 | 32 |

| $n$ | 20 | 21–23 | 24 | 25–27 | 28 | 29 | 30 | 31 | 32 |
|---|---|---|---|---|---|---|---|---|---|
| $m$ | 34 | 38 | 38 or 39 | 46 | 47 | 47 to 50 | 47 to 51 | 53 | 63 |

The jump at each power of 2 has an easy reason. The total Stiefel–Whitney class of the normal bundle is $(1+x)^{-n-1}$. For $n=2^i$ its last term is $x^{n-1}$, so the normal bundle has rank at least $n-1$, and $m\geq2n-1$. In general the class shows that $m\geq2^{i+1}-1$ for $2^i\leq n<2^{i+1}$. For other $n$ one needs K-theory, bordism and topological modular forms, and for the immersions themselves obstruction theory.

The smallest open case is $\mathbb{RP}^{24}$ in $\mathbb{R}^{38}$, by the state of the list (its latest entry is from 2011); a paper of 2016 still calls the case $n=24$ open [@CadavidGonzalezGuzman2016, p. 16].

There is a use for these numbers. A robot arm whose joint can point along any line through the origin of $\mathbb{R}^{n+1}$ needs a plan that takes it from each position to each other one. No plan can depend continuously on the two positions. The least number of cases into which one must divide the task is, for $n\neq1,3,7$, one more than the smallest $m$ above, by a theorem of Farber, Tabachnikov and Yuzvinsky [@Davis2011App].

## Rows that are no matrix

The simplest bundles are given by a row. If $a_0b_0+\dots+a_rb_r=1$ over a ring $A$, the columns $x$ with $\sum a_ix_i=0$ form a bundle $P$ of rank $r$ with $P\oplus A\cong A^{r+1}$. It is trivial if and only if $(a_0,\dots,a_r)$ is the first row of a matrix with determinant 1. Such a row is a map to $\mathbb{A}^{r+1}\smallsetminus0$, and the question is whether it lifts to $\operatorname{SL}_{r+1}$.

**With powers it works.** Suslin showed that $(a_0^{n_0},\dots,a_r^{n_r})$ is the first row of such a matrix, over every commutative ring, if $r!$ divides $n_0\cdots n_r$ [@Suslin1977StablyFree, Theorem 2, p. 537]. For $r=2$ one square is enough, and the matrix can be written down [@Suslin1977StablyFree, p. 547]:

$$
\begin{pmatrix}a_0&a_1&a_2^2\\ b_1^2&-b_2-b_0b_1&-a_0+2a_2b_1\\ b_2-b_0b_1&b_0^2&-a_1-2a_2b_0\end{pmatrix}
$$

Its determinant is $(a_0b_0+a_1b_1+a_2b_2)^2=1$.

**Topology says why $r!$.** Over $\mathbb{C}$ the numbers $(a,b)$ with $\sum a_ib_i=1$ form a space like the sphere $S^{2r+1}$, and the row of powers is a map of degree $n_0\cdots n_r$ from it to $S^{2r+1}$. This lifts to $\operatorname{SU}(r+1)$ exactly if the degree is a multiple of $r!$, because [$\pi_{2r}(\operatorname{SU}(r))=\mathbb{Z}/r!$](/notes/bott-periodicity/). So the condition cannot be weakened (this argument is ours). Without powers, for $r=2$, one gets a bundle of rank 2 that is not trivial, over every field [@Suslin1980Cancellation, Corollary, p. 327].

**What the obstruction is.** The universal row of length 3 lives on the quadric $Q_5$, $x_1y_1+x_2y_2+x_3y_3=1$. Its bundle $\xi$ has rank 2, and all its Chern classes are zero. Its Euler class lies in $\KMW_{-1}(k)$, the [Witt ring](/notes/eta-is-not-nilpotent/#all-fields-the-rank-modulo-2) of $k$, and it is $\eta$ [@DuboulozDegliseOstvaer2021, Remark 3.3.5, p. 12]. This is never zero, so $\xi$ does not split over any field, although no Chern class says so.

**The dimension is not enough.** Suslin's condition can be put as follows: the quotient of the polynomial ring in $a_0,\dots,a_r$ by the ideal of the powers $a_i^{n_i}$ has dimension $n_0\cdots n_r$, and this must be a multiple of $r!$. Nori asked whether it is enough, for any row of polynomials in the $a_i$ with 0 as its only zero over the algebraic closure, that the dimension is a multiple of $r!$. Fasel's answer is no. Over a field $k$ in which $-1$ is not a square, the row

$$
(x_1^2-x_2^2,\ x_1x_2,\ x_3)
$$

on $Q_5$ is not the first row of a matrix with determinant 1, but the dimension is 4 [@Fasel2012Degree, Theorem 4.7, p. 14]. What counts is a form in the Witt ring again. For this row it is $\langle1\rangle+\langle1\rangle$. For Suslin's row $(x_1^2,x_2,x_3)$ it is $\langle1\rangle+\langle-1\rangle=0$. Over $\mathbb{R}$ one can see the difference (our check): Fasel's row is, up to a factor 2, $z\mapsto z^2$ in $(x_1,x_2)$ and the identity in $x_3$, of degree 2. In Suslin's row $x_1\mapsto x_1^2$ has degree 0.

**A cube.** Take the ring $A$ of polynomial functions on the six planes of a cube, $X(X-1)Y(Y-1)Z(Z-1)=0$, over $\mathbb{R}$. The surface is a sphere up to homotopy. The row

$$
(2X-1,\ 2Y-1,\ 2Z-1)
$$

vanishes only in the centre of the cube, which is not on the surface. As a map to $\mathbb{R}^3\smallsetminus0$ it has degree 1, so it does not lift. Over a field $k$ in place of $\mathbb{R}$ and for nonzero $a,b,c$ in $k$, Suslin took the row $((1-a)X+a,(1-b)Y+b,(1-c)Z+c)$, which goes from $(a,b,c)$ in one corner to $(1,1,1)$ in the opposite one. Two such rows differ by a matrix exactly if the quadratic forms $\langle1,-a\rangle\langle1,-b\rangle\langle1,-c\rangle$ agree [@Suslin1980Cancellation, Theorem 8, p. 326]. For $a=b=c=-1$ this is the row above, and the form is $8\langle1\rangle$. In today's words this is what remains of the degree of a map to a [motivic sphere](/motivic-unstable/) if one divides by matrices (our reading): a quadratic form, and it was found in 1978.

**The same factorial in K-theory.** For an infinite field $F$ there are maps $K^{\mathrm M}_n(F)\to K_n(F)\to K^{\mathrm M}_n(F)$ whose composite is multiplication by $\pm(n-1)!$. Suslin asked whether the second one has the image $(n-1)!\,K^{\mathrm M}_n(F)$ and nothing more [@Suslin1984HomologyGL, p. 200]. This conjecture decides [the first group of $\operatorname{SL}_n$ that is not stable](/motivic-sl/). For $n=3$ he showed that it is Milnor's conjecture on quadratic forms in degree 3 [@Suslin1984HomologyGL, Proposition 4.5, p. 200], which he and Merkurjev then proved [@MerkurjevSuslin1990K3, Proposition 11.10, p. 542]. A preprint of 2026 claims it for every $n$ over infinite fields [@FengYangYin2026].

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
