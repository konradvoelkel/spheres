The row of weight 0 in the table of [$C_2$-equivariant stems](/c2-stable/) can be read in two ways: as groups of maps between spheres with a reflection, and as the cohomotopy of the infinite projective space $\mathbb{RP}^\infty$. That both readings give the same groups, up to a completion, was a conjecture of Graeme Segal. For the group with two elements it is a theorem of Wen-Hsiung Lin.

## The question

Let $G$ be a finite group. The finite sets on which $G$ acts can be added (disjoint union) and multiplied (product). With formal differences they form a ring, the Burnside ring $A(G)$. For $G=C_2$ every such set is built from a fixed point and a pair of points that are exchanged, so $A(C_2)$ is $\mathbb{Z}\oplus\mathbb{Z}$ as a group.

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

## Its other face

Lin's theorem has a second form: the sphere is the limit of projective spaces that go down for ever. In this form it is the start of [the root invariant](/notes/the-root-invariant/).
