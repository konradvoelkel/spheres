The row of weight 0 in the table of [$C_2$-equivariant stems](/c2-stable/) can be read in two ways: as groups of maps between spheres with a reflection, and as the cohomotopy of the infinite projective space $\mathbb{RP}^\infty$. That both readings give the same groups, up to a completion, was a conjecture of Graeme Segal. For the group with two elements it is a theorem of Wen-Hsiung Lin.

## The question

Let $G$ be a finite group. The finite sets on which $G$ acts can be added (disjoint union) and multiplied (product). With formal differences they form a ring, the Burnside ring $A(G)$. For $G=C_2$ every such set is built from a fixed point and a pair of points that are exchanged, so $A(C_2)$ is $\mathbb{Z}\oplus\mathbb{Z}$ as a group. (For other groups see [Degrees with symmetry](/notes/degrees-with-symmetry/).)

A finite $G$-set with $n$ elements gives a covering with $n$ sheets of the classifying space $BG$, and a covering gives an element of the stable cohomotopy $\pi^0(BG)$. So there is a map $A(G)\to\pi^0(BG)$. Segal conjectured that it becomes an isomorphism when $A(G)$ is completed at the ideal of differences of sets with the same number of elements [@Adams1982Segal, §§2–3, p. 202].

For $C_2$ the classifying space is $\mathbb{RP}^\infty$ and the completed ring is $\mathbb{Z}\oplus\mathbb{Z}_2$, with the 2-adic integers $\mathbb{Z}_2$. Lin proved the conjecture in this case, and also that $\pi^n(\mathbb{RP}^\infty)=0$ for $n>0$ [@Adams1982Segal, p. 202]. Carlsson proved it for all finite groups [@Carlsson1984].

## Why it is hard

The usual way to $\pi^n(\mathbb{RP}^\infty)$ goes cell by cell. It starts from the groups $H^i(\mathbb{RP}^\infty;\pi^s_j)$ with $i-j=n$, and for each $n$ infinitely many of them are not zero. For $n>0$ they must all cancel [@Adams1982Segal, pp. 202–203]. No finite computation shows this. In the other direction the theorem lets one compute the cohomotopy of $BG$ from finitely many stable groups.

## All degrees

Carlsson's theorem covers all degrees: $\pi^n(BG)$ is the completion of the group of stable $G$-maps in degree $n$, for spheres without action [@Adams1986Bourbaki, Corollaries 5 to 8, p. 258]. For $G=C_2$ and $n\geq0$ this says

$$
\pi^{-n}(\mathbb{RP}^\infty)\cong\text{the completion of }\pi^{C_2}_{n,0}.
$$

Here $\mathbb{RP}^\infty$ has an additional base point. The right side is in our table. It [splits](/notes/segal_c2_weight_zero_splitting/) by the subgroups of $C_2$, also after Segal:

$$
\pi^{C_2}_{n,0}\cong\pi^s_n\oplus\pi^s_n\oplus\pi^s_n(\mathbb{RP}^\infty),
$$

where the last group is reduced, that is, without the base point. The completion changes little: for $n>0$ it removes the odd torsion of the second $\pi^s_n$ (our own step). What remains is the formula that Lin and Adams found from the other side: the dual of $\mathbb{RP}^\infty$ is a sphere, a 2-adic sphere and $\mathbb{RP}^\infty$ again [@Adams1982Segal, pp. 203–204].

## In the table

The groups $\pi^{C_2}_{n,0}$ were computed by Araki and Iriye with other methods [@ArakiIriye1982; @Iriye1982]. Take away two copies of $\pi^s_n$, and what is left must be the stable homotopy of $\mathbb{RP}^\infty$:

| $n$ | [$\pi^{C_2}_{n,0}$](/c2-stable/#sel=_.1.0) without one $\pi^s_n$ | $\pi^s_n$ | left: $\pi^s_n(\mathbb{RP}^\infty)$ |
|---|---|---|---|
| 1 | $(\mathbb{Z}/2)^2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ |
| 2 | $(\mathbb{Z}/2)^2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ |
| 3 | $\mathbb{Z}/24\oplus\mathbb{Z}/8$ | $\mathbb{Z}/24$ | $\mathbb{Z}/8$ |
| 4 | $\mathbb{Z}/2$ | $0$ | $\mathbb{Z}/2$ |
| 5 | $0$ | $0$ | $0$ |
| 6 | $(\mathbb{Z}/2)^2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ |
| 7 | $\mathbb{Z}/240\oplus\mathbb{Z}/16\oplus\mathbb{Z}/2$ | $\mathbb{Z}/240$ | $\mathbb{Z}/16\oplus\mathbb{Z}/2$ |
| 8 | $(\mathbb{Z}/2)^5$ | $(\mathbb{Z}/2)^2$ | $(\mathbb{Z}/2)^3$ |
| 9 | $(\mathbb{Z}/2)^7$ | $(\mathbb{Z}/2)^3$ | $(\mathbb{Z}/2)^4$ |
| 10 | $\mathbb{Z}/8\oplus\mathbb{Z}/3\oplus(\mathbb{Z}/2)^2$ | $\mathbb{Z}/6$ | $\mathbb{Z}/8\oplus\mathbb{Z}/2$ |
| 11 | $\mathbb{Z}/63\oplus(\mathbb{Z}/8)^2$ | $\mathbb{Z}/504$ | $\mathbb{Z}/8$ |

The last column has another source. Mahowald computed the stable groups of projective spaces in 1967 to describe the metastable homotopy of spheres [@Mahowald1967Metastable, Table 4.1, p. 6]. The first column of that table, for the projective space that starts in dimension 1, has the same eleven groups. The comparison is ours.

So for example $\pi^{-3}(\mathbb{RP}^\infty)=\mathbb{Z}/24\oplus\mathbb{Z}/8\oplus\mathbb{Z}/8$. And on the other side, $\pi^{C_2}_{n,0}=0$ for $n<0$ is Lin's $\pi^n(\mathbb{RP}^\infty)=0$ for $n>0$. In the equivariant world this zero is obvious, as there are no essential maps from a sphere to a larger one. In the cohomotopy of $\mathbb{RP}^\infty$ it is the hard part.

## What the completion forgets

For $C_2$ the map from $A(G)$ to its completion loses nothing. For other groups it can. The Burnside ring of the icosahedral group $A_5$ has [an element $e$ with $e^2=e$](/notes/degrees-with-symmetry/#the-symmetries-of-the-icosahedron) that has degree 0 on all proper subgroups. In particular it has 0 elements, so it lies in the ideal by whose powers one completes. But $e=e^2=e^3=\cdots$ lies in every power. So $e$ becomes 0 in the completion, and in the cohomotopy of $BA_5$ (our small step). It is a stable map between spheres with $A_5$-action that cannot be seen from the space $BA_5$.

The same happens in K-theory, where the counterpart of Segal's conjecture is a theorem of Atiyah: the completed representation ring is the K-theory of $BG$. What is lost is known too, and Segal described it in 1968 for all compact Lie groups. For a finite group it is the characters that vanish on all elements whose order is a power of a prime [@Segal1968Representation, Proposition 3.10, p. 125]. The smallest example is the cyclic group with 6 elements. Let $L$ be its representation on $\mathbb{C}$ by sixth roots of unity. The character of

$$
(1-L^2)(1-L^3)
$$

is zero except on the two elements of order 6. So over $BC_6$ this difference of vector bundles is zero, although it is not zero as a representation.

## Before stabilizing there is nothing

All this is about stable maps. Take $\mathbb{RP}^\infty$ itself and map it to a sphere, or to any finite complex, or take a suspension $\Sigma^k\mathbb{RP}^\infty$ first. Sullivan conjectured that every such map can be contracted. Haynes Miller proved it in 1984: for every finite group $G$ and every connected complex $X$ of finite dimension the space of pointed maps $BG\to X$ is weakly contractible [@Miller1984Sullivan, Theorem A, p. 39].

So $[\Sigma^k\mathbb{RP}^\infty,S^k]=0$ for every $k\geq1$, and yet the stable group $\pi^0(\mathbb{RP}^\infty)$ contains the 2-adic integers. The two statements fit together. A stable class is a compatible family of maps on the finite skeleta $\mathbb{RP}^j$, and each of them needs its own number of suspensions. No number is enough for all.

Three consequences and neighbours:

- **Torsion never ends.** Serre had asked whether a finite simply connected complex always has infinitely many homotopy groups with $p$-torsion, if it is not trivial at $p$. McGibbon and Neisendorfer derived this from Miller's theorem [@Miller1983SullivanTalk, p. 4]. For spheres one can also see it from [the image of J](/notes/image-of-j/).
- **Maps that no finite part sees.** For $\mathbb{CP}^\infty$ in place of $\mathbb{RP}^\infty$ the answer is not zero. By a formula of Zabrodsky [@Miller1983SullivanTalk, p. 4] every map $\mathbb{CP}^\infty\to S^m$ is a *phantom*: it can be contracted on each finite skeleton. For every $m\geq2$ it gives $[\mathbb{CP}^\infty,S^m]=\operatorname{Ext}(\mathbb{Q},\mathbb{Z})$, an uncountable group (our computation). The reason is Serre's theorem on finiteness. The formula has one factor $\operatorname{Ext}(\mathbb{Q},\pi_{j+1}(S^m))$ for each even $j\geq2$. It vanishes if the group is finite, and just one of these groups is infinite: $\pi_m(S^m)$ for odd $m$, $\pi_{2m-1}(S^m)$ for even $m$.
- **Real points.** Sullivan came to the question from algebraic geometry: can one find the real points of a variety, up to homotopy and at 2, from the complex points with complex conjugation? See [the essay on $C_2$ and the real numbers](/notes/c2-and-real-motivic/).

## Its other face

Lin's theorem has a second form: the sphere is the limit of projective spaces that go down for ever. In this form it is the start of [the root invariant](/notes/the-root-invariant/).
