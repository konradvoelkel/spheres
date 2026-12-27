Much of the torsion in the stable stems comes in families that repeat with a fixed step. The chromatic picture sorts it by *height* $n=1,2,3,\dots$. Height 1 is essentially the [image of J](/notes/image-of-j/), and it is completely known. Higher
heights have longer periods and are much harder. The telescope conjecture said that two natural ways to isolate one height agree. This is true at height 1 and, by a preprint of 2023, false from height 2 on.

We work at one prime $p$; our example is $p=5$.

## Two families at the prime 5

The stems from 1 to 90 with 5-torsion, read off [the table of stable stems](/classical-stable/) and [a note on odd torsion](/notes/odd_torsion_outside_image_of_j/); for stem 86, where the table has no whole group, from the note alone.

| Stems | 5-primary part | Name |
|---|---|---|
| 7, 15, 23, 31, 47, 55, 63, 71, 87 | $\mathbb{Z}/5$ | image of J |
| [39](/classical-stable/stem/39/), [79](/classical-stable/stem/79/) | $\mathbb{Z}/25$ | image of J |
| [38](/classical-stable/stem/38/), [86](/classical-stable/stem/86/) | $\mathbb{Z}/5$ | $\beta_1$, $\beta_2$ |
| 45, 76, 83 | $\mathbb{Z}/5$ | $\alpha_1\beta_1$, $\beta_1^2$, $\alpha_1\beta_1^2$ |

Together the first two rows have step 8. The stems 38 and 86 are the start of a family with step 48: [the $\beta_t$](/classical-stable/f/mrw_beta_family_nonzero/) in stem $48t-10$ are nonzero for all $t\ge1$.

## Where a step comes from

It cannot come from multiplying by a stable element: by Nishida's theorem [every element of positive stem is nilpotent](/notes/nilpotence/). But finite complexes other than the sphere can have self-maps $\Sigma^dX\to X$, $d>0$, that are not nilpotent.

Let $S/5$ be the cofibre of $5\colon S\to S$, with cells in dimensions 0 and 1. Adams and Toda found a map $\alpha\colon\Sigma^8S/5\to S/5$ of which no iterate is zero. Include the bottom cell and pinch to the top one:

$$
S^{8t}\to\Sigma^{8t}S/5\xrightarrow{\ \alpha^t\ }S/5\to S^1.
$$

This is an element $\alpha_t$ of stem $8t-1$, and it is never zero. (In stem 39 it is 5 times a generator.) Now repeat the construction. The cofibre $V(1)$ of $\alpha$ has a top cell in dimension 10 and, by Smith and Toda, a self-map $\beta\colon\Sigma^{48}V(1)\to V(1)$. It gives $\beta_t$ in stem $48t-10$
[@Ravenel1992Orange, Examples 2.4.1 and 2.4.2].

**How far can one go?** One can try to repeat the construction again and again: from $V(n-1)$ with a self-map $v_n$ to its cofibre $V(n)$, in which $p,v_1,\dots,v_n$ are all zero. Toda showed in 1971 that $V(1)$ exists for $p\geq3$, $V(2)$ for $p\geq5$ and $V(3)$ for $p\geq7$. No further one was built for fifty years. And there is a limit: Lee Nave proved in 2010 that $V(\frac{p+1}2)$ does not exist (we know this only from papers that cite it), so at $p=7$ there is no $V(4)$. In October 2026 Angeltveit posted a proof that $V(4)$ exists for all $p\geq11$ [@Angeltveit2026, Theorem 1.1 and pp. 1–2] (a preprint, we did not check the proof). It improves a paper from OpenAI that has the prime 1009 only, and a second paper from there claims that every $V(n)$ exists for some prime. So the bound 11 cannot be improved. In the proof it has another reason: the proof needs a multiplication on $V(3)$, and that is known from $p=11$ on.

Two theorems make this a pattern. They use the Morava K-theories $K(n)$ at $p$, homology theories with coefficients $\mathbb{F}_p[v_n^{\pm1}]$ and $|v_n|=2(p^n-1)$. For $p=5$ the degrees are 8, 48, 248, … A finite $p$-local complex has *type* $n$
if $K(n)$ is the first of $K(0)=H\mathbb{Q},K(1),K(2),\dots$ that does not vanish on it. The sphere has type 0, $S/5$ type 1, $V(1)$ type 2.

- **Nilpotence** (Devinatz, Hopkins, Smith). A self-map of a finite spectrum that is zero in complex bordism is nilpotent [@DevinatzHopkinsSmith1988, Corollary 2].
- **Periodicity** (Hopkins, Smith). Every finite $p$-local complex of type $n\ge1$ has a self-map that is an isomorphism on $K(n)$ and nilpotent on the other $K(m)$. Some iterate of such a *$v_n$-self-map* acts
  on $K(n)$ as a power of $v_n$ [@HopkinsSmith1998, Theorem 9 and Corollary 3.3].

The degree of that iterate is a multiple of $2(p^n-1)$, and so are the steps found this way. Often only a power of $v_n$ is available. At $p=2$ the Moore spectrum has a $v_1^4$-map and no smaller one [@Ravenel1992Orange, Example 2.4.1], which gives the step 8. At height 2 the atlas has
[families with step 192](/classical-stable/f/hm_kappa_bar_192_periodic/), the degree of $v_2^{32}$ [@CarrickDavies2025, footnote 3].

## Where the heights come from

Complex cobordism has Chern classes for line bundles, and there is a power series $F$ with $c_1(L\otimes L')=F(c_1L,c_1L')$. It behaves like an addition: a *formal group law*. Quillen proved in 1969 that it is the universal one [@Quillen1969, p. 1293].

Its first coefficients can be found by hand. Let $P_n$ be the class of $\mathbb{CP}^n$ in the cobordism ring. With $\psi(x)=x+\frac{P_1}2x^2+\frac{P_2}3x^3+\cdots$ one has $\psi(F(x,y))=\psi(x)+\psi(y)$. Comparing coefficients gives [@QuillenNotebooks, 1969-2, p. 38]

$$
F(x,y)=x+y-P_1\,xy+(P_1^2-P_2)(x^2y+xy^2)-(P_1^3-2P_1P_2+P_3)(x^3y+xy^3)+d\,x^2y^2+\cdots
$$

$$
\text{with}\quad d=\tfrac12(-5P_1^3+8P_1P_2-3P_3).
$$

All coefficients are classes of manifolds. So $d$ is one, although it is not a polynomial in the $P_n$ with whole coefficients: in real dimension 6 the projective spaces no longer suffice.

Now work modulo $p$ and add $x$ to itself $p$ times. The result begins with a multiple of $x^{p^n}$ for some $n\geq1$, or it is zero; this $n$ is the *height*. For $x+y+xy$, the law of K-theory, $p$-fold addition gives $(1+x)^p-1=x^p$, so its height is 1.

The rest of the picture stands on sheets that Quillen wrote on 12 March 1969 and did not publish. Up to a change of the coordinate, after an extension of the coefficients, there is one law for each height [@QuillenNotebooks, 1969-5, pp. 1–3]. The symmetries of the law of height $n$ form a $p$-adic Lie group of dimension $n^2$, the units of a maximal order in a division algebra over $\mathbb{Q}_p$. A "problem sheet" asks for the cohomology of this group, and for a cohomology theory at each height on which the symmetries act like Adams operations [@QuillenNotebooks, 1969-5, pp. 5–6]. Jack Morava built such theories and studied this group in the years after; the [history](/notes/history/#colours) tells more. Rationally the sheet has the answer: an exterior algebra on classes of degree $1,3,\dots,2n-1$ [@QuillenNotebooks, 1969-5, p. 7]. The same classes return [below](#with-rational-coefficients).

## How commutative can they be?

The theories in this story have products. Is $xy=yx$ true in them in the strictest sense, with all higher homotopies? For complex cobordism it is. For its piece at a prime $p$, the Brown–Peterson spectrum $BP$ with $\pi_*BP=\mathbb{Z}_{(p)}[v_1,v_2,\dots]$, the question was open for decades. Lawson showed in 2017 that the answer is no at $p=2$: there is no $\mathbb{E}_{12}$-product, so of the infinitely many levels of commutativity at most 11 are reached [@Lawson2018, Theorem 1.1.2, p. 5]. For odd $p$ Senger showed the same with $2(p^2+2)$ in place of 12 (cited there, p. 7).

The proof is of the kind that settled the [Hopf invariant](/notes/hopf-fibrations/#why-there-are-no-more). The homology of $BP$ modulo 2 consists of the squares in the dual Steenrod algebra $\mathbb{F}_2[\xi_1,\xi_2,\dots]$. All primary operations respect the squares, so they give no contradiction. But there is a secondary operation, and it takes $\xi_1^2$, of degree 2, to $\xi_5$, of degree 31, up to products (Theorem 1.1.1, p. 5). The element $\xi_5$ is not a square.

If one keeps only $v_1,\dots,v_n$, the spectrum is called $BP\langle n\rangle$. It has a strictly commutative product for $n=0$ and 1, where it is the ordinary homology and a piece of K-theory. For $n=2$ and $p=2$ there is one too, made from elliptic curves with a point of order 3 [@LawsonNaumann2012, Theorem 1.1, p. 3]. From $n=4$ on there is none.

## Heights from symmetries

The heights can also be seen with manifolds and nothing else. On the manifolds whose stable tangent bundle is complex let a group $G=(\mathbb{Z}/p)^n$ act and respect this complex structure. Suppose that no point is fixed by all of $G$. What does this say about the class of the manifold in cobordism?

- For $n=1$ the class is divisible by $p$. The simplest example is $p$ copies of one manifold that are permuted.
- For $n=2$ there is a new example, the projective space $\mathbb{CP}^{p-1}$. Let one generator permute the $p$ coordinates in a circle, and let the other multiply them by $1,\zeta,\dots,\zeta^{p-1}$, with $\zeta^p=1$. The two commute, because a common factor of the coordinates does not matter, and no point is fixed by both. For $p=2$ this is the sphere with the half turns about three axes at right angles.

tom Dieck showed in 1972 that this goes on in the same way: the classes with such an action form the ideal generated by

$$
p,\;m_1,\;\dots,\;m_{n-1},
$$

where $m_i$ is a suitable manifold of real dimension $2(p^i-1)$ [@tomDieck1972Kobordismentheorie, Sätze 1 and 2, p. 32]. These are the degrees of $v_1,v_2,\dots$, and at the prime $p$ it is the ideal $(p,v_1,\dots,v_{n-1})$ that a height $\geq n$ sets to zero (this identification is common knowledge, not stated there). $\mathbb{CP}^{p-1}$ can serve as $m_1$ (our own step, from its characteristic number $p$). So the classes without such an action of $(\mathbb{Z}/p)^n$ are exactly those that can still be seen at the heights from $n$ on.

## What the K(1)-local sphere sees

The K(1)-local sphere $L_{K(1)}S$ keeps only what $K(1)$ sees. For odd $p$ it is the fibre of $\psi-1$ on a summand of $p$-complete K-theory, where $\psi$ is an Adams operation [@BarthelBeaudry2020, (4.4) and Remark 4.3].

For $p=5$ the summand has a $\mathbb{Z}_5$ in each degree $8k$, and with the choice of $\psi$ in the source, $\psi-1$ is multiplication by $6^{4k}-1$. For $k\neq0$ the cokernel appears one degree lower, in stem $8k-1$. For $k=1$ the number is $1295=5\cdot259$. In general it has one more factor 5 than $k$, so $k=5$ gives $\mathbb{Z}/25$. For $k=0$ the map is zero and leaves $\mathbb{Z}_5$ in the degrees 0 and $-1$. This is the whole answer [@BarthelBeaudry2020, p. 33]. Beside the stems:

| Stem | 5-primary part of $\pi^s$ | $\pi_*L_{K(1)}S$ |
|---|---|---|
| $-9$ | 0 | $\mathbb{Z}/5$ |
| 7 | $\mathbb{Z}/5$ | $\mathbb{Z}/5$ |
| 38 | $\mathbb{Z}/5$ | 0 |
| 39 | $\mathbb{Z}/25$ | $\mathbb{Z}/25$ |

At odd primes the image of J maps isomorphically onto the positive stems of the local sphere [@Chedalavada2026, p. 3; @Ravenel1984, Theorem 8.10(c) and Remark 8.12].
The $\beta_t$ become zero, and so do all their multiples, since the local groups in the stems $48t-10$ are zero (our own step).

## With rational coefficients

The $\mathbb{Z}_5$ in degree $-1$ is the first case of a theorem. Tensored with $\mathbb{Q}$, the homotopy groups of $L_{K(n)}S$ form an exterior algebra over $\mathbb{Q}_p$ on classes $\zeta_1,\dots,\zeta_n$, with $\zeta_i$ in degree $1-2i$. This holds for every height and every prime. Work of Lazard and Morava
suggested it in the 1970s; the proof is in a preprint of 2024 by Barthel, Schlank, Stapleton and Weinstein [@BarthelSchlankStapletonWeinstein2024, Theorem A and p. 2].

| Height | Degrees with a $\mathbb{Q}_p$ |
|---|---|
| 1 | 0, $-1$ |
| 2 | 0, $-1$, $-3$, $-4$ |
| 3 | 0, $-1$, $-3$, $-4$, $-5$, $-6$, $-8$, $-9$ |

All degrees are 0 or negative, where the sphere itself has only the $\mathbb{Z}$ in degree 0. So the new classes say nothing about a single stem. They belong to the gluing, below.

At height 2 the whole answer is also computed for $p\ge5$ [@Behrens2012SE2, §1], and [it is far more complicated](/notes/beyond_k2_local_sphere/).

## Spheres that are not spheres

A spectrum $X$ is *invertible* if some $Y$ has $X\wedge Y\simeq S$. Among all spectra only the spheres $S^m$, $m\in\mathbb{Z}$, are invertible. After localization at one height there are more. That one should look there was an idea of Mike Hopkins. With the localized product they form the *Picard group*. Some of them can be told from $S^0$ by the module $E_*X$ over the symmetries at this height. Others cannot. These are called *exotic*: every algebraic invariant of this kind takes them for the ordinary sphere. The exotic ones form a group $\kappa_n$ [@BeaudryBobkovaGoerssHennPhamStojanoska2022, pp. 1–3].

| height $n$ | prime | $\kappa_n$ | order |
|---|---|---|---|
| 1 | 2 | $\mathbb{Z}/2$ | 2 |
| 2 | 2 | $(\mathbb{Z}/8)^2\times(\mathbb{Z}/2)^3$ | 512 |
| 2 | 3 | $(\mathbb{Z}/3)^2$ | 9 |
| 2 | $p>3$ | 0 | 1 |

The first line is a theorem of Hopkins, Mahowald and Sadofsky, the second of a preprint of 2022, the third of Goerss, Henn, Mahowald and Rezk [@GoerssHennMahowaldRezk2015, Theorem 1.1, p. 2]. At height 2 and $p=3$ the whole Picard group is $\mathbb{Z}_3\times\mathbb{Z}_3\times\mathbb{Z}/16\times\mathbb{Z}/3\times\mathbb{Z}/3$ (the same paper, Theorem 1.2). The first factors contain the ordinary spheres $S^m$, and the last two are the exotic ones. In the table only the primes 2 and 3 have exotic spheres. In general it is not even known that $\kappa_n$ is finite.

One can see a small part of this without any theory. At height 1 and $p=2$ the exotic sphere looks like $S^0$ to complex K-theory, but not to real K-theory (the same paper, p. 2).

## Putting the heights together

Let $L_nS$ be the localization that keeps the heights $0,\dots,n$. The limit of the tower $\dots\to L_2S\to L_1S\to L_0S$ is the $p$-local sphere [@Ravenel1992Orange, Theorem 7.5.7]. Every nonzero class is seen at some finite stage [@Ravenel1992Orange, (8.6.2)].

One step of the tower is a pullback square: $L_nS$ is glued from $L_{K(n)}S$ and $L_{n-1}S$ along $L_{n-1}L_{K(n)}S$. Hopkins's *chromatic splitting conjecture* predicts how. In its weak form the map $L_{n-1}S\to L_{n-1}L_{K(n)}S$, on $p$-complete spheres, is the inclusion of a summand. In its strong form the
other summands are listed, one for each product of the classes $\zeta_i$ [@BeaudryGoerssHenn2022, Conjectures 1.1.10 and 1.1.11]. At height 2 and odd $p$ [@BarthelBeaudry2020, Theorem 6.7]:

$$
L_1L_{K(2)}S\simeq L_1(S^0\vee S^{-1})\vee L_0(S^{-3}\vee S^{-4}).
$$

| Case | Weak form | Strong form |
|---|---|---|
| $n=1$; $n=2$, $p$ odd | true | true |
| $n=2$, $p=2$ | true | false: two more summands, made from $S/2$ |
| $n=p=3$; $p\ge5$ and $p\le n<\sqrt2(p-1)$ | false | false |
| all other $n\ge3$ | open | open; claimed to be false for $n=3$, $p\ge5$ |

The first two rows are in [@BeaudryGoerssHenn2022, pp. 4–6]. The third is a preprint of October 2026 [@BeaudrySchlank2026, Theorem 1.1]; its proof was found by Claude, and the two authors say that they verified it. We took what they cite as given and followed the rest. The idea is short. Take the class $\beta_1$ in stem $2p(p-1)-2$, which has filtration 2 in the Adams–Novikov spectral sequence, and let $p\ge5$.

- The power $\beta_1^{(p-1)^2}$ is not zero in $L_{K(p-1)}S$ (this rests on a theorem of Nave). So it is not zero in $L_{n-1}S$ either, as $p-1\le n-1$.
- It has filtration at least $2(p-1)^2$. In $L_{K(n)}S$ everything of filtration above $n^2$ is zero if $p-1$ does not divide $n$. Here it does not, since $p-1<n<2(p-1)$; and $2(p-1)^2>n^2$ is the bound on $n$.

So the map kills an element that is not zero, and it is not the inclusion of a summand. For $p=5$ this is $\beta_1^{16}$ in stem 608. For $n=p=3$ one takes $\beta_1^5$ in stem 50, of filtration at least $10>9$; that it is not zero at height 2 is a theorem of Henn, Karamanov and Mahowald.

For primes that are large compared with $n$ the question stays open. Here there are claims in papers written by a language model of OpenAI, which nobody has signed for and whose proofs we did not check. For $p>n+1$ the overlap $L_{n-1}L_{K(n)}S$ is said to have a filtration whose layers are the predicted summands; whether it splits is left open [@OpenAI2026FilteredSplitting, Theorem 1.1]. For $n=3$ and $p\ge5$ it is said not to be their direct sum [@OpenAI2026SplittingHeightThree, Corollary 1.2].

The rational part is settled for all $n$ and $p$ by the theorem in [With rational coefficients](#with-rational-coefficients). A preprint of November 2026 proves the weak form after localization at $K(n-1)$, for odd $p$ if $p-1$ does not divide $n-1$
[@BarthelMannRaySchlankSengerWeinsteinZhou2026, Corollary B]. The dated steps are on [the page of open problems](/open/#problem-chromatic_splitting_conjecture).

Morava counted what the strong form would mean for $L_nS$: how many copies of $\mathbb{Q}/\mathbb{Z}_{(p)}$ its homotopy groups contain [@Morava2014, §2]. *If* it holds up to height $n$, there are $3^{n-1}$, the first of them in degree $-2n$. (At $p=2$ this fails from $n=2$ on. For $n=3$ it fails at $p=3$ and, if the claim above is right, for $p\ge5$. So the last row rests on a hypothesis that is false or claimed to be false at every prime. Whether the count survives without it, we have not checked.)

| $n$ | Copies of $\mathbb{Q}/\mathbb{Z}_{(p)}$ in $\pi_*L_nS$ |
|---|---|
| 1 | 1 in degree $-2$ |
| 2 | 2 in degree $-4$, 1 in degree $-5$ |
| 3 | 4 in degree $-6$, 3 in $-7$, 1 in $-9$, 1 in $-10$ |

The sphere has no such groups. This fits: as $n$ grows they move away below, and the limit of the tower does not see them.

## A lowest height for every class

The $E_2$ page of the [Adams–Novikov spectral sequence](/notes/odd-primes/) is itself put together from heights. The *chromatic spectral sequence* has one column for each $n\ge0$, and a class on line $s$ that comes from column $n$ comes from a group $\mathrm{Ext}^{s-n}(M^n)$
[@Ravenel2003, Proposition 5.1.8]. Here we call $n$ the height of the class. So $n\le s$.

There is also a bound from below. Morava showed that the cohomology of height $n$ stops: if $p-1$ does not divide $n$, then $\mathrm{Ext}^i(M^0_n)=0$ for $i>n^2$ [@Ravenel2003, 5.1.15]. The reason is a group, the automorphisms of a formal group of height $n$, which is a $p$-adic Lie group of dimension $n^2$. The rest is
our own step. $M^n$ is reached from $M^0_n$ in $n$ steps, and in each the vanishing carries over by a long exact sequence, because every element is killed by a power of the next $v_i$ [@Ravenel2003, 5.1.16]. So column $n$ ends at line $n^2+n$. At odd $p$ the columns 0 and 1 give nothing in positive stems from line 2 on
[@Ravenel2003, Theorems 5.2.1 and 5.3.5]. Hence:

**The bound.** At an odd prime, a class on line $s\ge2$ in a positive stem has height at least the smallest $n\ge2$ with $n^2+n\ge s$ or $p-1$ dividing $n$.

| Line $s$ | 2 to 6 | 7 to 12 | 13 to 20 | 21 to 30 | from 31 |
|---|---|---|---|---|---|
| height at least, $p=5$ | 2 | 3 | 4 | 4 | 4 |
| height at least, $p=7$ | 2 | 3 | 4 | 5 | 6 |

At $p=5$ more than half of the groups in [our table](/ext/odd/5/#heights) need height 4. In the stems up to 90 above, no class lies above line 5, and the bound is 2. The first class that needs more is $\alpha_1\beta_1^3$ in stem 121, on line 7. Its factors have the heights 1 and 2, but the product has height at least 3. It survives,
and it is [the 5-primary part of that stem](/classical-stable/stem/121/).

At $p=3$ the bound is 2 on every line, since $p-1=2$. At $p=2$ it says nothing. And it is a statement about algebra, the $E_2$ page; we do not claim that $\alpha_1\beta_1^3$ becomes zero in $L_2S$.

## The telescope conjecture

Take a finite complex $X$ of type $n$ with a $v_n$-self-map $v$. There are two ways to keep only height $n$:

- the *telescope* $v^{-1}X$, in which $v$ is made invertible. Its homotopy groups record the elements of $\pi_*X$ that no power of $v$ kills.
- the localization $L_{K(n)}X$, which one can hope to compute, from formal groups.

There is a map $v^{-1}X\to L_{K(n)}X$. The telescope conjecture says that it is an equivalence [@Ravenel1992Orange, 7.5.5]; Ravenel's first version, of 1984, is in terms of Bousfield classes [@Ravenel1984, 10.5].

| $n$ | State, at every prime | Source |
|---|---|---|
| 0 | true, trivially | [@Ravenel1992Orange, p. 76] |
| 1 | proved, published | [@Ravenel1984, Theorem 10.12]; Mahowald ($p=2$) and Miller ($p$ odd), as credited in [@BurklundHahnLevySchlank2023, p. 3] |
| $\ge2$ | disproved, in a preprint | [@BurklundHahnLevySchlank2023, Theorem A] |

The disproof, by Burklund, Hahn, Levy and Schlank, is on the arXiv since October 2023; in December 2026 we found no journal version.

By the thick subcategory theorem [@HopkinsSmith1998, Theorem 7] the conjecture holds, at a given prime, for all complexes of type $n$ if it holds for one [@Ravenel1992Orange, p. 76]. So for $n\ge2$ it fails for every one, by our own step: if it held for all, the telescopes would have the Bousfield class of $K(n)$, by the smash product theorem [@Ravenel1992Orange, 7.5.6], against Theorem A. So the telescope of $\beta$ on $V(1)$ at $p=5$ is not the K(2)-local $V(1)$.

## What the failure means for the tables

No entry of the atlas assumes the conjecture.

What is lost is a guarantee: we no longer know that K(2)-local computations find every family of height 2. The height of an element of the stems can be defined by telescopes or by the $L_nS$. The two would agree if the conjecture were true [@Ravenel1992Orange, pp. 76–77]; our sources do not say whether they differ on a class of the stems.
