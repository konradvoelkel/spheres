A knot is a closed curve in space. One of the best ways to tell two knots apart leads to a spectrum, that is, to an object made of spheres of many dimensions glued to each other. How they are glued is a matter for the stems. Most small knots use only multiplication by 2. The first one that needs the Hopf map $\eta$ has eight crossings.

## From a polynomial to a spectrum

Jones attached to every knot $K$ a polynomial in $q$ and $q^{-1}$, which one can compute from a drawing. Khovanov found groups behind it. His homology $\operatorname{Kh}^{i,j}(K)$ has two indices, and the polynomial counts its ranks with signs:

$$
\sum_{i,j}(-1)^i\,q^j\operatorname{rank}\operatorname{Kh}^{i,j}(K)=(q+q^{-1})\,J_K.
$$

Lipshitz and Sarkar went one step further. For each $j$ they built a spectrum $\mathcal X^j(K)$ whose cohomology groups are the $\operatorname{Kh}^{i,j}(K)$. It does not depend on the drawing [@LipshitzSarkar2014, Theorem 1.1, p. 2]. So a knot has not only homology groups but a stable homotopy type.

For the left-handed trefoil it looks like this [@LipshitzSarkar2014, Example 9.1, p. 63]:

| $j$ | $-9$ | $-7$ | $-5$ | $-3$ | $-1$ |
|---|---|---|---|---|---|
| spectrum | $S^{-3}$ | $\Sigma^{-4}\mathbb{RP}^2$ | $S^{-2}$ | $S^0$ | $S^0$ |
| contribution to the polynomial | $-q^{-9}$ | $0$ | $+q^{-5}$ | $+q^{-3}$ | $+q^{-1}$ |

The projective plane consists of two cells, and the boundary of one runs twice around the other. Its groups are finite, so the polynomial does not see it. For every alternating knot the spectrum is of this simple kind, a sum of pieces with at most two cells, glued by an integer. It then contains nothing that the homology does not know [@LipshitzSarkar2014, Proposition 9.2 and Corollary 9.3, p. 63].

## The square

When does a spectrum know more than its homology? When cells are glued by something that homology cannot see. The first such thing is $\eta$, the generator of $\pi_1^s=\mathbb{Z}/2$, which glues a cell to another two dimensions lower. It is seen by the operation $\operatorname{Sq}^2$, which raises the degree by 2, as the integer 2 is seen by $\operatorname{Sq}^1$. For $\mathbb{CP}^2$, two cells glued by [the Hopf map](/notes/hopf-fibrations/), $\operatorname{Sq}^2$ is not zero.

Lipshitz and Sarkar found a recipe for $\operatorname{Sq}^2$ on Khovanov homology that a computer can follow [@LipshitzSarkar2014Square, Theorem 2]. The result for the torus knot $T(3,4)$, which is the knot $8_{19}$ of the tables: at $j=11$ it has a group $\mathbb{Z}/2$ in degree 3 and a group $\mathbb{Z}$ in degree 4. Two spectra have this cohomology:

$$
\Sigma\mathbb{RP}^2\vee S^4\qquad\text{and}\qquad\Sigma^{-1}(\mathbb{RP}^5/\mathbb{RP}^2).
$$

In the second one the top cell is also glued to the bottom cell, by $\eta$. Only $\operatorname{Sq}^2$ can decide, and it is not zero: the knot has the second one [@LipshitzSarkar2014Square, Theorem 1, p. 2, and Table 1, p. 38].

## Six pieces

All prime knots and links with up to 11 crossings are made of only six kinds of pieces, shifted in dimension [@LipshitzSarkar2014Square, Corollary 4.4 and § 5, pp. 35–37]:

| piece | cells in dimension | glued by |
|---|---|---|
| $S^0$ | 0 | |
| $\mathbb{RP}^2$ | 1, 2 | 2 |
| $\mathbb{RP}^4/\mathbb{RP}^1$ | 2, 3, 4 | 2 between 4 and 3, $\eta$ between 4 and 2 |
| $\mathbb{RP}^5/\mathbb{RP}^2$ | 3, 4, 5 | 2 between 4 and 3, $\eta$ between 5 and 3 |
| $\mathbb{RP}^2\wedge\mathbb{RP}^2$ | 2, 3, 3, 4 | 2 four times, $\eta$ between 4 and 2 |
| $\mathbb{CP}^2$ | 2, 4 | $\eta$ |

In the list of allowed pieces $\mathbb{CP}^2$ is the simplest one with $\eta$. But it does not occur: not up to 11 crossings, and not in the computations of Seed, which contain all knots up to 14 crossings and many with 15 [@Seed2012, pp. 1–2 and Remark 3, p. 3]. The knot $10_{145}$ has all the other five. Whether some knot or link contains $\mathbb{CP}^2$ is one of our [open problems](/open/).

(The column on the right is our description; [@LipshitzSarkar2014Square] gives the pieces and the values of $\operatorname{Sq}^2$.)

## Two knots with the same homology

If two knots have the same Khovanov homology, can their spectra differ? Seed found such pairs [@Seed2012, Theorem 1 and Table 1, pp. 2–3]. One consists of a knot with 11 crossings and one with 13, called $11n70$ and $13n2566$. At $j=-7$ the first contains the piece $\mathbb{RP}^5/\mathbb{RP}^2$, the second the piece $\mathbb{RP}^2\wedge\mathbb{RP}^2$; the rest makes up for the difference in homology.

There is also an application to a geometric question. The *four-ball genus* $g_4$ of a knot is the smallest genus of a surface in the four-dimensional ball that is bounded by the knot. With $\operatorname{Sq}^2$ one can show for some small knots $K$, among them $9_{42}$, that $g_4(K\#L)=g_4(K)+g_4(L)$ when $L$ is the closure of a positive braid [@LawsonLipshitzSarkar2020, Corollary 1.5, p. 4]. The authors remark that several other invariants do not give this.

## Do higher stems occur?

Two links side by side have the smash product of their spectra [@LawsonLipshitzSarkar2020, Theorem 1, p. 3]. The formula of Cartan computes squares on products, and it follows that for every $n$ some link has $\operatorname{Sq}^n\neq0$. Connected sums do the same for the reduced version of the spectrum (Theorem 2, p. 3), and so there are also such knots [@LawsonLipshitzSarkar2020, Corollary 1.4, p. 3]. For links one can take $n$ trefoils: their spectrum contains the smash product of $n$ copies of $\mathbb{RP}^2$, and there $\operatorname{Sq}^n$ is $\operatorname{Sq}^1$ on each factor.

This does not mean that $\nu$ or $\sigma$ is used. In these examples 2 and $\eta$ suffice. With 13 crossings there is one knot whose spectrum has a piece spread over four dimensions, $13n3663$ [@LobbOrsonSchutz2022, Example 9.1, pp. 47–48]. For the torus knot $T(4,5)$ the authors leave open whether $\eta^2$ occurs (p. 47), and we have not seen a small knot in which $\nu$ must occur.

Another way from dimension three and four to the stems goes through the [Seiberg–Witten equations](/notes/four-manifolds/).
