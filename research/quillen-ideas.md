# Ideas for the atlas from the works of Daniel Quillen

> 2026-12-26. The eighth of the ten mathematicians Konrad asked for, after Snaith, Mahowald, Adams, Sullivan, Toda, F. Cohen and Haynes Miller. **All nine ideas are built** (2026-12-27): 1 and 8 in `the-chromatic-picture` and the history, 2 in `image-of-j`, 3 and 9 in the new essay `permutations`, 4 in `from-unstable-to-stable`, 5 and 7 in `bott-periodicity`, 6 in the history. This note keeps the places and what stays open. The list of works, with what was obtained and read, is [`quillen-bibliography.md`](quillen-bibliography.md).

The atlas already uses the Adams conjecture (1971), formal groups and complex cobordism, the theorem on symmetric groups, and the K-theory of $\mathbb{Z}$. This note looks for what lies beside them. Its main source are Quillen's working notebooks, which the [Clay Mathematics Institute](https://www.claymath.org/online-resources/quillen-notebooks/) offers as scans, with an index by Glenys Luke.

How sure each statement is: **theorem** (proved in print, with the place), **notebook** (written down by Quillen, perhaps with a proof, not published there), **ours** (an argument or computation of this note, refereed by nobody). "Read" means that the main session saw the place, not that it checked the proof. "Helper" means that only a cheaper model read it; read the place before anything is cited. "nb 1969-5, p. 5" is page 5 of the scan `1969-5.pdf`.

## 1. The answer in short

No new value for a homotopy group of a sphere. The gain is one discovery for the history (idea 1), one theorem that says what the K-theory of $\mathbb{Z}$ keeps of the stems, with the later answer to Quillen's open question (idea 2), and three subjects that the essays lack: symmetric groups, spinor groups, loops on $\operatorname{SU}(n)$.

| | Idea | Becomes | Sure? | First step | Size |
|---|---|---|---|---|---|
| 1 | **The chromatic picture on one sheet, 12 March 1969**: formal group laws sorted by height, the group of dimension $h^2$, classes of degree $1,3,\dots,2h-1$, and the wish for a cohomology theory at each height | a paragraph in the history, a line in `the-chromatic-picture` | notebook, read in full | look whether this has been noted in print | small |
| 2 | **What $K_*(\mathbb{Z})$ keeps of the stems**: Quillen's letter of 26 July 1972, with finite fields as test | a section with a table in `image-of-j`, a test | theorem (letter with proof, read in full); the end by Rognes–Weibel | read two places in Rognes–Weibel | small |
| 3 | **The first stems from permutations**: $\pi^s_1,\pi^s_2,\pi^s_3$ as homology of $\Sigma_\infty$, $A_\infty$ and its double cover | a short essay or a section in `why-24` | theorem; the last step ours | find a printed source for $\pi^s_3$ | small to medium |
| 4 | **Spinor groups and the Radon–Hurwitz numbers** | a paragraph beside the vector fields, a test | theorem, read; numbers checked | idea 2 of `miller-ideas.md` merged first | very small |
| 5 | **Loops on $\operatorname{SU}(n)$ have one even cell for each tuple of integers with sum 0** | a section with a small picture in `bott-periodicity` | notebook; the cell formula ours, checked in low degrees | find a printed source | small |
| 6 | **Algebraic cobordism, 16 May 1969** | a sentence or two in the history of motivic homotopy theory | notebook, read | none | very small |
| 7 | **Bott's groups in physics**: Witten's table of 1983 | a box in `bott-periodicity` | notebook, read; the four columns agree with Bott | find Witten's paper | small |
| 8 | **The formal group law by hand**: the first coefficients in terms of $\mathbb{CP}^1,\mathbb{CP}^2,\mathbb{CP}^3$ | an example in `the-chromatic-picture` | notebook, read; computed again by a helper | none | very small |
| 9 | **Finite sets make the sphere spectrum**: a model with pairs of finite sets | a paragraph with a drawing, together with 3 | notebook, read | none | small |

The columns "First step" and "Size" are from before the work.

## 2. The ideas in detail

### 1. The chromatic picture on one sheet

Read: nb 1969-5, pp. 1–8. Under the title "Decomposition of the Lazard scheme over $\mathbb{F}_p$" (12 March 1969) Quillen filters the space of all formal group laws in characteristic $p$ by height. The laws of height $h$ form one orbit under changes of coordinate, $N/H\cong X_h$, where the stabilizer $H$ of a law is a pro-étale group scheme (pp. 1–3, with a proof after Lazard).

The "Problem sheet" of the same day (pp. 5–8) asks:

- to compute the cohomology of this stabilizer. It is the group $E^\ast$ of units of the maximal order in the division algebra over $\mathbb{Q}_p$ with invariant $1/h$, and its part $E_1$ is a $p$-adic Lie group of dimension $h^2$. Quillen expects Poincaré duality of dimension $h^2$ and, unless $h<p-1$, no exterior algebra modulo $p$;
- whether there is a cohomology theory, an algebra over $MU$, whose formal group law has a given height, such that the endomorphisms of the law act on it like Adams operations;
- for the rational cohomology, and gives the answer: an exterior algebra on classes of degree $1,3,\dots,2h-1$ (p. 7, from Lazard and Koszul);
- whether for $h\to\infty$ the cohomology of the group approaches that of the Steenrod algebra (pp. 6 and 8).

The next sheet (p. 9) sets up the spectral sequence of a space filtered by closed subsets, and p. 10 wants to apply it to the scheme of formal group laws with its orbits.

These are the group, the theories and the filtration of today's chromatic homotopy theory. The atlas's history credits Jack Morava with seeing this in the early 1970s, and these pages are no claim of priority: they are private notes, and we found none of this in the papers by Quillen that we read. We do not know who saw them, how Morava's work relates to them, or whether this has been written about. The exterior algebra is the one behind the rational groups in `the-chromatic-picture` ($\zeta_i$ in degree $1-2i$).

Two days earlier (nb 1969-4, p. 38, read): a complete theory in which the class of $\mathbb{CP}^{p-1}$ is a unit becomes K-theory after an étale extension of its coefficients. That is height 1.

### 2. What the K-theory of the integers keeps of the stems

Read in full: a typed letter "Dear Jack", 26 July 1972, signed (nb 1972-6, pp. 49–55). It must be the letter to Milnor printed in *Lecture Notes in Mathematics* 551 (1976), pp. 182–188, which we do not have; that is our inference from title, date and length.

The unit map sends $\pi^s_n$ to $K_n(\mathbb{Z})$. Quillen proves (p. 53):

- $n=4s-1$: the image of $J$, of order $m_{2s}=24,240,504,480,264,\dots$, is mapped injectively. For $s$ even it is a direct summand. For $s$ odd its odd part is one.
- For $s$ odd the element of order 2 in the image of $J$ dies in $K_{4s-1}(\mathbb{F}_p)$ for every prime $p$. So finite fields do not see it.
- $n=8k+1,8k+2$: the elements $\mu$ and $\eta\mu$ of Adams survive and split off a $\mathbb{Z}/2$, because real K-theory sees them.

The proof for finite fields is a formula: $\pi^s_{4s-1}\to K_{4s-1}(\mathbb{F}_p)=\mathbb{Z}/(p^{2s}-1)$ is minus the $e$-invariant, without its $p$-part. **Ours** (computed for the stems 3 to 39): the part of the image of $J$ that $\mathbb{F}_p$ sees.

| Stem | image of $J$ | $\mathbb{F}_2$ | $\mathbb{F}_3$ | $\mathbb{F}_5$ | $\mathbb{F}_7$ | $\mathbb{F}_{11}$ |
|---|---|---|---|---|---|---|
| 3 | 24 | 3 | 4 | 12 | 12 | 12 |
| 7 | 240 | 15 | 80 | 48 | 240 | 240 |
| 11 | 504 | 63 | 28 | 252 | 36 | 252 |
| 15 | 480 | 15 | 160 | 96 | 480 | 480 |
| 19 | 264 | 33 | 44 | 132 | 132 | 12 |

The greatest common divisor of the numbers $p^{2s}-1$, over the primes $p$ that do not divide $m_{2s}$, is $m_{2s}$; `why-24` has this in another form. Each order $p^{2s}-1$ comes from Quillen's theorem $K_{2i-1}(\mathbb{F}_q)=\mathbb{Z}/(q^i-1)$, $K_{2i}(\mathbb{F}_q)=0$ (read: Nice 1970, Actes II, p. 51, Theorem 1).

**What became of the open points.** All is known. For odd $s$ the 2-part is not a summand (Lee and Szczarba for stem 3, Browder in general), and Waldhausen showed in 1982 that the image of $J$ in the stems $8k$ and $8k+1$, $k>0$, dies, as Quillen suspected (read: Mitchell 1994, Theorem 3.1, p. 182; Weibel, *The K-book*, VI, Remark 2.1.3, p. 7). By Mitchell the map factors through the image of $J$ with the $\mu$ family, so nothing else survives.

History for the same section: in Vancouver in 1974 Quillen reports that $K_3(\mathbb{Z})$ is finite and that Karoubi found at least 48 elements (read: Proceedings I, p. 175). In March 1970 a page headed "$K_*(\mathbb{Z})$?" says that there are no conjectures about these groups (read: nb 1970-6, p. 65).

### 3. The first stems from permutations

The theorem that Barratt, Priddy and Quillen found around 1970: the plus construction turns the classifying space of the infinite symmetric group into the component of the constant map in $\Omega^\infty S^\infty$. On 23 March 1970 the notebook has the argument by comparing homology and writes $\pi_q(B\Sigma)=\pi^s_q$ (read: nb 1970-7, p. 7; one step is marked "should"). The atlas uses the theorem in the text on Segal's conjecture but never shows what it gives for the first stems:

- $\pi^s_1=H_1(\Sigma_\infty)=\mathbb{Z}/2$: the sign of a permutation is $\eta$.
- $\pi^s_2=H_2(A_\infty)=\mathbb{Z}/2$: the double cover $\tilde A_n$ of the alternating group is $\eta^2$.
- $\pi^s_3=H_3(\tilde A_\infty)=\mathbb{Z}/24$.

The printed source is Epa and Ganter, *Platonic and alternating 2-groups* (arXiv 1605.09192), Theorem 5.2, Lemma 5.3 (after Hausmann 1978) and Lemma 5.9 (read): the maps from $\Sigma_n$, $A_n$, $\tilde A_n$ are isomorphisms for $n\geq2$; $n=4,5$ and $n\geq8$; $n=4,8$ and $n\geq11$. The binary tetrahedral group $\tilde A_4$ gives $\nu$. **Ours:** its subgroups of order $h$ give $\frac{24}h\nu$, and Poincaré's homology sphere $S^3/\tilde A_5$ gives $5\nu$.

Not found by the helper: a statement which $\Sigma_n$ sees which stem. nb 1971-11 has a proof that $H_i(\Sigma_n)$ becomes constant, without a range on the pages read.

### 4. Spinor groups and the Radon–Hurwitz numbers

Read: *Math. Ann.* 194 (1971), pp. 210–211. Let $2^h$ be the real dimension of a spin representation of $\operatorname{Spin}(n)$. For $n=8l+1,\dots,8l+8$ Table (6.2) gives $h=4l+0,1,2,2,3,3,3,3$. The first $h$ classes $w_2,\operatorname{Sq}^1w_2,\operatorname{Sq}^2\operatorname{Sq}^1w_2,\dots$ form a regular sequence in $H^*(B\operatorname{SO}(n);\mathbb{F}_2)$, and $H^*(B\operatorname{Spin}(n);\mathbb{F}_2)$ is the quotient by them, with one more polynomial generator in degree $2^h$ (Theorems 6.3 and 6.5).

For the atlas the table is the useful part. **Ours** (checked for $N<3000$): the number $\rho(N)$ of the vector fields is the largest $n$ with $2^{h(n)}\mid N$. So $S^{N-1}$ has $n-1$ independent fields exactly if $\mathbb{R}^N$ is a module over the Clifford algebra behind $\operatorname{Spin}(n)$. The period 8 of Bott is visible in the table. The section on vector fields comes with the branch `miller-ideas`.

### 5. Loops on $\operatorname{SU}(n)$

Read: nb 1975-1, p. 28. Theorem 1: the algebraic loops in a compact connected Lie group $K$ are homotopy equivalent to all loops $\Omega K$. Theorem 2: they form a complex with cells of even dimension only, one for each element of a basis of $H_*(\Omega K)$. So nothing cancels. The proof is announced but not in this notebook (helper).

**Ours** (helper, checked against the series $\prod_{i=1}^{n-1}(1-t^{2i})^{-1}$ for $n=2,\dots,6$ in low degrees): for $\operatorname{SU}(n)$ there is one cell for each $\lambda\in\mathbb{Z}^n$ with sum 0, of dimension $2\bigl(\sum_{i<j}|\lambda_i-\lambda_j|-\#\{i<j:\lambda_i>\lambda_j\}\bigr)$. For $n=2$ this is $\Omega S^3$ with one cell in each even dimension.

### 6. Algebraic cobordism in 1969

Read: nb 1969-12, pp. 1, 2 and 18. On 16 May 1969, under the title "Cobordism modulo torsion in algebraic geometry", Quillen writes down eight axioms for a theory with push-forwards on smooth quasi-projective varieties over a field (homotopy, projective bundles, an exact sequence for a closed subvariety, …), defines Chern classes and gets a formal group law. Such axioms were the starting point of the theory of Levine and Morel thirty years later; that comparison is ours, and their text should be opened before it is printed.

### 7. Bott's groups in physics

Read: nb 1983-14, pp. 16–18. Quillen copies a table of Witten: for quantum chromodynamics with many flavours the possible vacua form $\operatorname{SU}(F)$, $\operatorname{SU}(F)/\operatorname{O}(F)$ or $\operatorname{SU}(2F)/\operatorname{Sp}(F)$, depending on the colour group, and their stable groups $\pi_2,\dots,\pi_5$ have a meaning: confined charges, the baryon number, an ambiguity in quantizing, and that the number of colours is an integer.

| | $\pi_2$ | $\pi_3$ | $\pi_4$ | $\pi_5$ |
|---|---|---|---|---|
| $\operatorname{SU}(F)$ | 0 | $\mathbb{Z}$ | 0 | $\mathbb{Z}$ |
| $\operatorname{SU}(F)/\operatorname{O}(F)$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | 0 | $\mathbb{Z}$ |
| $\operatorname{SU}(2F)/\operatorname{Sp}(F)$ | 0 | 0 | 0 | $\mathbb{Z}$ |

The twelve groups agree with Bott periodicity (ours). The index calls this an interpretation of the stable homotopy groups; it means these, not the stems.

### 8. The formal group law by hand

Read: nb 1969-2, p. 38. With $P_n$ the class of $\mathbb{CP}^n$ and $F(X,Y)=X+Y+aXY+b(X^2Y+XY^2)+c(X^3Y+XY^3)+dX^2Y^2+\dots$ one gets $a=-P_1$, $b=P_1^2-P_2$, $c=-P_1^3+2P_1P_2-P_3$, $2d=-5P_1^3+8P_1P_2-3P_3$. So $d$ is a class of a manifold that is not a polynomial in the $P_n$ with integer coefficients. It is the first place where projective spaces do not suffice. A helper computed the four again by machine.

### 9. Finite sets make the sphere spectrum

Read: nb 1972-8, p. 46 (28 September 1972). Objects: pairs $(S^+,S^-)$ of finite sets, "positive and negative points". A map is a pair of injections with a bijection between what is left over. The classifying space of this category is $\Omega^\infty S^\infty$; its components are numbered by $|S^+|-|S^-|$. In October 1975 Quillen returned to an old plan to prove geometrically that finite sets give the stable stems and stopped at triangles (nb 1975-20, pp. 22–23, helper).

## 3. Smaller finds

- Real cobordism, July 1969 (nb 1969-15, pp. 45–46, read): $2\eta=0$ for a class $\eta$ of degree $(1,0)$, and by the helper multiplication by it becomes an isomorphism onto the cobordism of the real points. This $\eta$ is **not** the Hopf map but the class called $a$ or $\rho$ in the atlas.
- The operations of Brown–Peterson theory in closed form: *Bull. Amer. Math. Soc.* 75 (1969), Theorem 5, p. 1298 (read). They are the start of the Adams–Novikov spectral sequence; the atlas uses them only through its tables.
- A boxed conjecture of July 1970 (nb 1970-13, p. 11, read): on $K_iA$ the Adams operations have only the eigenvalues $k^j$ with $i/2\leq j\leq i+d$, $d$ the dimension. An early bound on weights.
- *Elementary proofs* (1971), Theorem 5.1, p. 47 (helper): the reduced cobordism of a finite complex is generated by classes of positive degree. The classes of negative degree on a point make this strong.
- Sullivan's splitting of the image of $J$, in Quillen's words (nb 1970-13, pp. 7–8, helper): a vector space over $\mathbb{F}_q$ is also a finite set, which maps $\operatorname{GL}_n(\mathbb{F}_q)$ to $\Sigma_{q^n}$.
- Serre's problem on projective modules (1976), sums of squares of hermitian forms (1968), cyclic homology (1988 on): nothing on homotopy groups of spheres.

## 4. What stays open

- **Not obtained**, and wanted most: *Rational homotopy theory* (1969), *On the cohomology and K-theory of the general linear groups over a finite field* (1972), *Higher algebraic K-theory. I* (1973), *The mod-$p$ lower central series and the Adams spectral sequence* (1966, with five others), the printed letter to Milnor (1976).
- Of the notebooks we fetched 25, all from 1968 to 1983, and read only selected pages; handwriting can be misread. Worth fetching next, from Luke's index: the days on $B\Sigma^+$ (5 May 1971), on open problems about the Adams conjecture (24 January 1970) and on the stability of $\Sigma_n$ (February 1975).
- No misprint of Quillen's was found that belongs on the corrections page; three in the author's file of Weibel's *K-book* are there now (`weibel_kbook_k_groups_of_z`).
- The letter to Milnor as printed was not compared with the copy in the notebook; Hausmann's paper of 1978 and Witten's papers were not read.
- Proofs were not checked, except where it says so.
