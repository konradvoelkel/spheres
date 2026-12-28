# Ideas for the atlas: tasters from fourteen authors in motivic homotopy theory

> 2026-12-27. **All fourteen ideas are built** (2026-12-27). This note keeps the places and what stayed open. Fifty papers by Isaksen, Xu, Asok, Fasel, Bachmann, Röndigs, Østvær, Levine, Hoyois, Wendt, Spitzweck, Hornbostel, Yakerson and Ananyevskiy, chosen because they had not been read here for ideas: a choice, not their complete works. The papers are listed in section 4.

How sure each statement is: **theorem** (proved in print, with the place), **ours** (an argument or computation of this note, refereed by nobody). "Read" means that the main session saw the place, not that it checked the proof. "Helper" means that only a cheaper model read it. Pages are those of the PDF.

## 1. The ideas in order

| | Idea | Where it is built | Sure? |
|---|---|---|---|
| 1 | Which maps between spheres are polynomial? Baum (1967): every stable class is quadratic. Wood (1968): between real spheres of dimensions $n\geq2r$ every polynomial map is constant. Asok, Bachmann and Hopkins (2607.26190, Theorem 3, p. 2): between complex affine quadrics every class of $\pi_n(S^m)$ has a polynomial representative. Fasel and Hornslien (2604.12541, Theorems 1 and 2, pp. 2–3) write down $\Sigma\eta$ over $\mathbb{Z}$ | the essay `polynomial-maps`, a test | the statements read (Baum and Wood only as quoted in 2607.26190, p. 25); the proof of Theorem 3 is only sketched in print; that the matrix of Theorem 1 has determinant 1 is computed again |
| 2 | Combing a sphere over a field: $x_0^2+\dots+x_n^2=1$ with $n>0$ even has a nowhere vanishing vector field exactly when the level of the field is at most $2n$ (2311.07486, Corollary 4.3, p. 17), and then its tangent bundle is trivial (2611.35285, Theorem 2, p. 3). So over a field of level 8 the 4-sphere is parallelizable, and the 2-sphere cannot be combed | the essay `combing-spheres`, a test | theorems, read; the combination is ours |
| 3 | Our own text has a gap: `why-quadratic-forms` concludes the Steinberg relation from a map that becomes trivial after one suspension. Hoyois (2410.16757, Remark 4.8, p. 9) says that this conclusion fails without a disjoint base point, and that two older proofs (Hu and Kriz 2001, Powell 2002) have this gap | `why-quadratic-forms`, corrected. The sources disagree about Hu and Kriz: Druzhinin (1809.00087v6, 1.2.2) takes back the doubts and credits them with the original proof. An entry on `/corrections/` would need their paper and both sides | read; Hu and Kriz not read |
| 4 | Exotic complex projective spaces: an exotic smooth structure on $\mathbb{CP}^n$ exists for a set of $n$ of density one, and for all $n\geq4$ in 266 of the 288 classes modulo 288 (2611.08406, Theorem B and p. 2). The first $n$ not covered by these classes is 16 | `exotic-spheres`, the open problem `exotic_complex_projective_spaces`, a test | preprint of November 2026, read; the count computed again |
| 5 | Vector fields on spheres decide a Hurewicz image: $\theta/(\rho^k\tau^n)$ comes from a $C_2$-equivariant map of spheres exactly when $S^n$ has $k$ independent vector fields (2605.26334, Theorem A, p. 2) | `combing-spheres`, last section | preprint, read |
| 6 | Norms forbid inverting $\eta$: with all norms kept, $\eta^{-1}$ of the sphere is zero (1711.03061, Examples 12.11 and 12.12, p. 65). By hand: the norm of the hyperbolic plane along $k(\sqrt a)/k$ is $\langle2\rangle-\langle2a\rangle$ in the Witt ring | `kinds-of-commutativity` | theorem, read; the hand computation is ours |
| 7 | No formula of type $[13,13,16]$ for products of sums of squares: Hopf's condition allows it, K-theory does not (math/0407226, Theorem 1.1, p. 1), over every field of characteristic not 2. Among $r\leq s\leq16$ K-theory gives the better bound in 14 cases | `hopf-fibrations`, a table with a test | theorem, read; the count of 14 is ours, computed twice |
| 8 | Lines on hypersurfaces of degree $2d-1$, counted with forms: signature $(2d-1)!!$, so 1, 3, 15, 105, … next to 1, 27, 2875, 698005, … (1806.10108, Example 8.2, p. 39); twisted cubics on the quintic threefold: signature 765 and rank 317206375 (2206.05729, p. 2) | `why-quadratic-forms`, a table with a test | theorems, read; the table for $d\leq7$ by a helper |
| 9 | Five places with errors, section 2 | four entries on `/corrections/` | see there |
| 10 | Three points turned in a circle: the cyclic permutation is trivial, seen on the three coordinate axes (2002.11439, Remark 3.7, p. 8) | `permutations` | proved there, read |
| 11 | The zeroth slice of the sphere only counts points, because Hilbert schemes of framed points are rational (1912.01595, Theorem 4.1, p. 6) | `slices-and-lines`, the history of the problem `voevodsky_zero_slice` | theorem, read |
| 12 | A row that is no matrix: $(x_1^2-x_2^2,\,x_1x_2,\,x_3)$ on $\sum x_iy_i=1$ cannot be completed if $-1$ is not a square; its degree is $\langle1,1\rangle$ (1103.4780, Corollary 4.6 and Theorem 4.7, p. 14) | `vector-bundles` | theorem, read |
| 13 | A plane bundle with trivial Chern classes and Euler class $\eta$, on $x_1y_1+x_2y_2+x_3y_3=1$ over any field (2104.03222, Remark 3.3.5, p. 12) | `vector-bundles` | a remark that cites Asok and Fasel, read |
| 14 | The equivariant generating hypothesis is false for every finite group except the trivial one (2609.24390, p. 1); its algebraic and motivic forms are false too (2609.15253, helper). Freyd's own hypothesis stays open | `prime-ideals`, the problem `freyd_generating_hypothesis` | preprints of 2026, the first read |

## 2. Errors found (idea 9)

| Place | Printed | Should be | Sure? |
|---|---|---|---|
| Kylling, Röndigs, Østvær 1811.03940v1, p. 3, after (1.9) | the sign of $\zeta_F(1-q)$ is negative if $r_1$ is odd | the sign is $(-1)^{r_1q/2}$ | certain: $\zeta(-3)=+1/120$ |
| the same, (5.2), p. 44 | a factor $2^{r_1}$ | none | $\mathbb{Q}$, $k=1$: the 2-part of $\zeta(-1)=-1/12$ is $1/4=2/8$; the formula gives $1/2$. It also disagrees with their Theorem 5.1. The orders 2 and 8 follow from their own (1.7) and (1.8) |
| Levine, Raksit 1808.08385v3, Examples 8.11 (1) and (2), p. 39 | $\chi$ of a quadric surface $\langle2\rangle+\langle-2a_0a_1a_2a_3\rangle$; of a blow-up $\langle1\rangle-\operatorname{Tr}\langle1\rangle$ | $\langle1\rangle+\langle-1\rangle$ added to each, and $+\langle-1\rangle\operatorname{Tr}\langle1\rangle$ for the last term | certain for the rank: $\chi=4$ and $3+r$. |
| the same, Example 8.12, p. 40 | $-\operatorname{Tr}\langle\delta\rangle$ | $+\operatorname{Tr}\langle-\delta\rangle$ | the same reason |
| Isaksen 2020, after Corollary 1.2, p. 184 in print | the examples $h_0$ and $h_0^2$ | not in the domain of $M$, since $h_0^3x\neq0$ | certain. The hypothesis $h_1^3x=0$, which we first took for a misprint, is meant so |
| the same, proof of Theorem 6.1, p. 189 | $h_1e_0v_3^3$ | $h_1e_0v_3^2$ | certain, by Theorem 1.1 |
| Kylling, Röndigs, Østvær, last line of Theorem 5.1, p. 575 | $\mathbf{KQ}_{8k+2,2}$, $\mathbf{KQ}_{8k+3,2}$ | $8k+10$, $8k+11$ | that the print is wrong: certain ($\mathbb{Q}$, $k=0$ gives 4 for $\zeta(-3)$). The corrected index: from Table 9 |
| the same, p. 508 | unknown when $\rho^2\neq0$ over imaginary quadratic fields | exactly when 2 splits | certain |
| Levine, Raksit, pp. 1848–1849 | $\sqrt{-a_1}$; $\sqrt d$ | $\sqrt{-a_1/a_0}$; $\sqrt{\delta(z_i)}$ | certain |

The published versions of the three papers were compared on 2026-12-28; all these places stand in print, and all are entered. A second instance that had not seen our claims found the first six rows again, and the last three.

Hornbostel and Naumann (math/0508466, Remark 11, p. 16) say that the $f$-invariant of $\beta_1$ in a paper of Laures lacks its second summand. That summand is $-\frac1p\bigl(\frac{E_{p-1}-1}{p}\bigr)^p$. Laures's paper is not compared.

## 3. Smaller ones, by helpers

- The motivic Adams conjecture bounds $\nu$: $k^N(k^2-1)\nu=0$ for every $k$ gives $24\nu=0$ over every field, if $\nu$ is the image of the generator, which the paper leaves to its reader (2310.00974, p. 3, Theorem 6.5). For `why-24`.
- Point counts see the weight: $|Q_{2n}(\mathbb{F}_q)|=q^{2n}+q^n$ (2104.08208, p. 9). For `what-a-weight-is`.
- Adams operations as forms: $\psi^n$ on $\mathbb{HP}^1$ is $n\bigl(\frac{n-1}2h+\langle-1\rangle^{(n-1)/2}\bigr)$ for odd $n$, up to a unit (2005.08871, Proposition 5.3.4, p. 19, read).
- The homotopy groups of $\mathrm{U}(d-1)$ inside Hilbert schemes of $d$ points (2002.11439, Theorem 8.2, p. 21); the step to homotopy groups is ours.
- Zero divisors of the sedenions: the unit ones form $V_2(\mathbb{R}^7)$, the pairs form $G_2$ (math/0511691, Proposition 12.1, p. 19). For `exceptional-groups`.
- A fourfold Massey product that is undefined although both threefold ones contain zero (1309.4637, section 4). For `toda-brackets`.
- Real splitting of bundles in four cases (2511.15616, Theorems 1 to 4, pp. 2–3). For `vector-bundles`.
- Exactly three octonion algebras on $Q_7$ (1704.03657, Example 4.1.11, p. 33). For `exceptional-groups`.
- Two-primary values of $\zeta_F$ as orders of hermitian K-groups (1811.03940, Theorem 1.10, p. 3). For `two-halves-of-zeta`; the last line of its Theorem 5.1 looks shifted.

**Doubts:** the open questions in these papers were not followed to later work. All of 2026 are preprints.

## 4. The papers

"P" = places read by the main session on the page; "helper" = read by a cheaper model with notes, proofs mostly not checked. Nothing for the atlas in 1712.00589, 1601.06642, 1807.02981, 2006.14934, 2207.02276 and 2210.07150. For Markus Spitzweck we looked at the introductions of 1207.4078, 0907.1510, 1604.00365 and 2103.17116, which are not in this list.

| Year | Work | By | arXiv | Read |
|---|---|---|---|---|
| 2004 | Algebraic K-theory and sums-of-squares formulas | Daniel Dugger, Daniel C. Isaksen | [math/0407226](https://arxiv.org/abs/math/0407226) | P |
| 2005 | Beta-elements and divided congruences | Jens Hornbostel, Niko Naumann | [math/0508466](https://arxiv.org/abs/math/0508466) | P |
| 2005 | Large annihilators in Cayley-Dickson algebras | Daniel K. Biss, Daniel Dugger, Daniel C. Isaksen | [math/0511691](https://arxiv.org/abs/math/0511691) | helper |
| 2006 | Etale homotopy and sums-of-squares formulas | Daniel Dugger, Daniel C. Isaksen | [math/0609301](https://arxiv.org/abs/math/0609301) | helper |
| 2009 | Eigentheory of Cayley-Dickson algebras | Daniel K. Biss, J. Daniel Christensen, Daniel Dugger, Daniel C. Isaksen | [0905.2987](https://arxiv.org/abs/0905.2987) | helper |
| 2009 | Projective modules over the real algebraic sphere of dimension 3 | Jean Fasel | [0911.3284](https://arxiv.org/abs/0911.3284) | helper |
| 2011 | A degree map on unimodular rows | Jean Fasel | [1103.4780](https://arxiv.org/abs/1103.4780) | P |
| 2013 | Slices of hermitian K-theory and Milnor's conjecture on quadratic forms | Oliver Röndigs, Paul Arne Østvær | [1311.5833](https://arxiv.org/abs/1311.5833) | helper |
| 2013 | When is a fourfold Massey product defined? | Daniel C. Isaksen | [1309.4637](https://arxiv.org/abs/1309.4637) | helper |
| 2014 | Algebraic vs. topological vector bundles on spheres | Aravind Asok, Jean Fasel | [1402.4156](https://arxiv.org/abs/1402.4156) | helper |
| 2014 | An explicit KO-degree map and applications | Aravind Asok, Jean Fasel | [1403.4588](https://arxiv.org/abs/1403.4588) | helper |
| 2016 | Cancellation theorem for framed motives of algebraic varieties | Alexey Ananyevskiy, Grigory Garkusha, Ivan Panin | [1601.06642](https://arxiv.org/abs/1601.06642) | helper |
| 2016 | The Grothendieck ring of varieties and algebraic K-theory of spaces | Oliver Röndigs | [1611.09327](https://arxiv.org/abs/1611.09327) | helper |
| 2017 | Aspects of enumerative geometry with quadratic forms | Marc Levine | [1703.03049](https://arxiv.org/abs/1703.03049) | helper |
| 2017 | Generically split octonion algebras and A^1-homotopy theory | Aravind Asok, Marc Hoyois, Matthias Wendt | [1704.03657](https://arxiv.org/abs/1704.03657) | helper |
| 2017 | Gigantic random simplicial complexes | Jens Grygierek, Martina Juhnke-Kubitzke, Matthias Reitzner and others | [1712.00589](https://arxiv.org/abs/1712.00589) | helper |
| 2017 | Norms in motivic homotopy theory | Tom Bachmann, Marc Hoyois | [1711.03061](https://arxiv.org/abs/1711.03061) | P |
| 2018 | Hermitian $K$-theory, Dedekind $ζ$-functions, and quadratic forms over rings of integers in number fields | Jonas Irgens Kylling, Oliver Röndigs, Paul Arne Østvær | [1811.03940](https://arxiv.org/abs/1811.03940) | P |
| 2018 | Motivic Euler characteristics and Witt-valued characteristic classes | Marc Levine | [1806.10108](https://arxiv.org/abs/1806.10108) | P |
| 2018 | Motivic Gauß-Bonnet formulas | Marc Levine, Arpon Raksit | [1808.08385](https://arxiv.org/abs/1808.08385) | P |
| 2018 | Motivic Tambara Functors | Tom Bachmann | [1807.02981](https://arxiv.org/abs/1807.02981) | helper |
| 2019 | The real cycle class map | Jens Hornbostel, Matthias Wendt, Heng Xie, Marcus Zibrowius | [1911.04150](https://arxiv.org/abs/1911.04150) | helper |
| 2019 | Voevodsky's slice conjectures via Hilbert schemes | Tom Bachmann, Elden Elmanto | [1912.01595](https://arxiv.org/abs/1912.01595) | P |
| 2020 | Cancellation theorem for motivic spaces with finite flat transfers | Tom Bachmann | [2006.14934](https://arxiv.org/abs/2006.14934) | helper |
| 2020 | The Hilbert scheme of infinite affine space and algebraic K-theory | Marc Hoyois, Joachim Jelisiejew, Denis Nardin and others | [2002.11439](https://arxiv.org/abs/2002.11439) | P |
| 2020 | The Mahowald operator in the cohomology of the Steenrod algebra | Daniel C. Isaksen | [2001.01758](https://arxiv.org/abs/2001.01758) | P |
| 2020 | The stable Adams operations on Hermitian K-theory | Jean Fasel, Olivier Haution | [2005.08871](https://arxiv.org/abs/2005.08871) | P |
| 2021 | Affine representability of quadrics revisited | Aravind Asok | [2104.08208](https://arxiv.org/abs/2104.08208) | helper |
| 2021 | Formal ternary laws and Buchstaber's 2-groups | David Coulette, Frédéric Déglise, Jean Fasel, Jens Hornbostel | [2112.03646](https://arxiv.org/abs/2112.03646) | helper |
| 2021 | Hermitian K-theory via oriented Gorenstein algebras | Marc Hoyois, Joachim Jelisiejew, Denis Nardin, Maria Yakerson | [2103.15474](https://arxiv.org/abs/2103.15474) | helper |
| 2021 | Stable motivic homotopy theory at infinity | Adrien Dubouloz, Frédéric Déglise, Paul Arne Østvær | [2104.03222](https://arxiv.org/abs/2104.03222) | P |
| 2022 | Bredon motivic cohomology of the complex numbers | Jeremiah Heller, Mircea Voineagu, Paul Arne Østvær | [2202.12366](https://arxiv.org/abs/2202.12366) | helper |
| 2022 | Introduction to Framed Correspondences | Marc Hoyois, Nikolai Opdan | [2207.02276](https://arxiv.org/abs/2207.02276) | helper |
| 2022 | Normed motivic spectra and power operations | Tom Bachmann, Elden Elmanto, Jeremiah Heller | [2210.07150](https://arxiv.org/abs/2210.07150) | helper |
| 2022 | Quadratic Counts of Twisted Cubics | Marc Levine, Sabrina Pauli | [2206.05729](https://arxiv.org/abs/2206.05729) | P |
| 2023 | Combing a hedgehog over a field | Alexey Ananyevskiy, Marc Levine | [2311.07486](https://arxiv.org/abs/2311.07486) | P |
| 2023 | The motivic Adams conjecture | Alexey Ananyevskiy, Elden Elmanto, Oliver Röndigs, Maria Yakerson | [2310.00974](https://arxiv.org/abs/2310.00974) | helper |
| 2024 | Remarks on the motivic sphere without $\mathbb A^1$-invariance | Marc Hoyois | [2410.16757](https://arxiv.org/abs/2410.16757) | P |
| 2025 | A sparse periodic family in the cohomology of the $\mathbb{C}$-motivic Steenrod algebra | Daniel C. Isaksen, Hana Jia Kong, Guchuan Li and others | [2504.16220](https://arxiv.org/abs/2504.16220) | helper |
| 2025 | Splitting vector bundles over real algebraic varieties | Aravind Asok, Jean Fasel, Samuel Lerbet | [2511.15616](https://arxiv.org/abs/2511.15616) | helper |
| 2026 | A Hurewicz Theorem for $RO(C_2)$-graded Equivariant Homology Governed by Vector Fields on Spheres | Manyi Guo, Guchuan Li, Yunze Lu and others | [2605.26334](https://arxiv.org/abs/2605.26334) | P |
| 2026 | Algebraic Knots and their Universal K^MW_2-Coverings | Matthias Wendt, Thor Wittich | [2607.17716](https://arxiv.org/abs/2607.17716) | helper |
| 2026 | Algebraic vs. analytic: a survey | Aravind Asok, Tom Bachmann, Michael J. Hopkins | [2607.26190](https://arxiv.org/abs/2607.26190) | P |
| 2026 | Differentials of arbitrary length in the $C_2$-equivariant and $\mathbb R$-motivic Adams spectral sequences | Hana Jia Kong, Sihao Ma, Zhouli Xu, Shangjie Zhang | [2612.32689](https://arxiv.org/abs/2612.32689) | helper |
| 2026 | Equivariant generating hypotheses for finite groups | Sihao Ma, XiaoLin Danny Shi, Zhouli Xu, Shangjie Zhang | [2609.24390](https://arxiv.org/abs/2609.24390) | P |
| 2026 | Exotic Hopf maps, weight shifting and applications to vector bundles | Jean Fasel, William Hornslien | [2604.12541](https://arxiv.org/abs/2604.12541) | P, Theorem 1 recomputed |
| 2026 | Exotic smooth structures on complex projective spaces | Yueshi Hou, Hana Jia Kong, Zhouli Xu | [2611.08406](https://arxiv.org/abs/2611.08406) | P, the residue count recomputed |
| 2026 | Generating hypotheses along the motivic deformation | Sihao Ma, Zhouli Xu | [2609.15253](https://arxiv.org/abs/2609.15253) | helper |
| 2026 | On the Anderson Dual of $H\underline{\mathbb Z}$ and $H\underline{\mathbb F}_2$ | Hana Jia Kong, Achim Krause, Yutao Liu and others | [2610.35796](https://arxiv.org/abs/2610.35796) | helper |
| 2026 | The vector fields problem on smooth affine quadrics | Alexey Ananyevskiy, Jean Fasel | [2611.35285](https://arxiv.org/abs/2611.35285) | P |
