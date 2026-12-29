# Ideas for the atlas from the works of Dennis Sullivan

> 2026-12-26. The fourth of the ten mathematicians Konrad asked for, after [`snaith-ideas.md`](snaith-ideas.md), [`mahowald-ideas.md`](mahowald-ideas.md) and [`adams-ideas.md`](adams-ideas.md). **Built on 2026-12-26 (Konrad): 1 to 5; 6 to 8 are undecided.** The list of works, with what was obtained and read, is
> [`sullivan-bibliography.md`](sullivan-bibliography.md).

The atlas names Sullivan once, for a proof of the Adams conjecture. The works that matter here are those on topology, mostly from 1965 to 1977; the later ones on dynamics, hyperbolic geometry and fluids were not fetched.

How sure each statement is: **theorem** (proved, with the place), **stated** (claimed at the place, proof elsewhere or not given), **ours** (an argument or computation of this note, refereed by nobody). "Read" means that the main session saw the statement at the place named, not that it checked the proof.
"Helper" means that only a cheaper model read it; read the place before anything is cited.

Short names: **MIT** = *Geometric topology: localization, periodicity and Galois symmetry* (notes of 1970, edition of 2005); **Genetics** = *Genetics of homotopy theory and the Adams conjecture* (1974); **Seminar** = *Triangulating and smoothing homotopy equivalences and homeomorphisms* (1967, printed 1996).

## 1. The answer in short

No new value for a homotopy group of a sphere. The gain is on the edges of the tables: where our numbers come up in other mathematics, and what a homotopy group looks like one prime at a time.

| | Idea | Becomes | Sure? | First step | Size |
|---|---|---|---|---|---|
| 1 | **24, 240, 504 and lattices**: the Euler class of a bundle with group $\operatorname{SL}_n(\mathbb{Z})$ is killed by these numbers | a section in `why-24`, a link from `two-halves-of-zeta` | first part theorem; the bound stated, proof ours | look whether the exact order is known | small |
| 2 | **Smooth, piecewise linear, topological**: the groups $\pi_i(G/O)$, $\pi_i(G/PL)$, $\Theta_i$ side by side | a table in `exotic-spheres`, computed from our stems, and a test | theorem; the comparison ours | done for $\Theta_n$ (`scripts/atlas/homotopy_spheres.py`); $\pi_i(G/O)$ beyond 19 is open | medium |
| 3 | **The primes of the exotic spheres**: 7, 23, 31, 37, 47, … | a paragraph in `exotic-spheres` | stated; the meaning ours, tested to 107 | write out the short argument | very small |
| 4 | **Odd spheres that are loop spaces at a prime** | a section with a table in `odd-primes` | theorem | none | small |
| 5 | **What a map of degree $d$ does to homotopy groups** | a section in `from-unstable-to-stable`, a table for small spheres, a test | example stated; the formula by Toda 1952 | a table from Toda's formulas | small |
| 6 | **One prime at a time**: the arithmetic square with worked examples | an essay, together with idea 6 of the Adams note | theorem | choose the examples | medium |
| 7 | **The Sullivan conjecture and real points** | a paragraph in `segals-conjecture` and `c2-and-real-motivic` | theorem (Miller, Carlsson, Lannes) | wait for the reading of Haynes Miller | small |
| 8 | **Free loop spaces of spheres, rationally**, and closed geodesics | an open problem and a small table | theorem | decide whether it belongs to the atlas | small |

**Our recommendation: 1 to 5.** Idea 6 is worth an essay of its own later. Idea 7 fits better after the reading of Miller, who proved the main case. Idea 8 leaves the subject of the atlas.

## 2. The ideas in detail

### 2.1 Numbers from the image of J, on lattices (theorem, stated, ours)

*La classe d'Euler réelle d'un fibré vectoriel à groupe structural $\operatorname{SL}_n(\mathbb{Z})$ est nulle*, C. R. Acad. Sci. Paris 281 (1975), 17–18 (read, both pages). Let $n$ be even and $\gamma$ a real bundle of rank $n$ whose structure group is reduced to the discrete group $\operatorname{SL}_n(\mathbb{Z})$. Then the real Euler class of $\gamma$ is zero.
Remark 3 adds, without a written proof, that the universal integral class satisfies $a_ne_n=0$, where $a_n$ is the greatest common divisor of the numbers $k^N(k^n-1)$ for $k\geq2$ and $N$ large. Footnote 5: $a_n$ is the denominator of $b_n/2n$, and its part in topology is well known (Adams).

| $n$ | 2 | 4 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|---|---|
| $a_n$ | 24 | 240 | 504 | 480 | 264 | 65520 |

Both descriptions were computed and agree for all even $n\leq20$. The number $a_n$ is the order of the image of J in stem $2n-1$: stems 3, 7, 11, 15, 19, 23 in the table.

**A proof of the bound (ours).** Let $E\to K$ be the bundle of tori $\gamma/\gamma_{\mathbb{Z}}$, $s$ its zero section and $z\in H^n(E;\mathbb{Z})$ the class dual to $s(K)$, so that $s^*z=e$. Multiplication by $k$ in the fibres is a covering $k\colon E\to E$ with $k^n$ sheets.

1. $k\circ s=s$, so $k_*z=z$ and $s^*k^*=s^*$.
2. $k_*k^*=k^n$. On $H^p(K;\Lambda^q)$, the second page of the spectral sequence of $E\to K$, the map $k^*$ is multiplication by $k^q$. So $k^*$ is invertible once $k$ is inverted, and then $k_*=k^n(k^*)^{-1}$ and $k^*k_*=k^n$ too.
3. Hence $k^*z=k^*k_*z=k^nz$ over $\mathbb{Z}[1/k]$. Apply $s^*$: $e=k^ne$ there, that is $k^N(k^n-1)e=0$ for some $N$.

Finitely many $k$ give the bound $a_n$. The same few lines prove the theorem. A check: $H^2(\operatorname{SL}_2(\mathbb{Z});\mathbb{Z})=\mathbb{Z}/12$, and 12 divides 24.

**Why it fits.** `why-24` explains 24 as the largest $m$ for which all units square to 1. This is a place where a reader can watch the same number at work on lattices, by multiplication by $k$ on a torus. For $n=2$ the order is 12, not 24. **Open for us:** the exact order for larger $n$; one quick search found nothing.

### 2.2 The homotopy groups of G/O, G/PL and PL/O (theorem)

Seminar, p. 70 (read): the exact sequence $\dots\to P_{i+1}\to\Theta_i\to A_i\to P_i\to\Theta_{i-1}\to\dots$ with $P_i=0,\mathbb{Z}/2,0,\mathbb{Z}$ of period 4 and $A_i=\pi_i(G/O)$:

| $i$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| $A_i$ | 0 | $\mathbb{Z}/2$ | 0 | $\mathbb{Z}$ | 0 | $\mathbb{Z}/2$ | 0 | $\mathbb{Z}\oplus\mathbb{Z}/2$ | $(\mathbb{Z}/2)^2$ | $\mathbb{Z}/6$ |

| $i$ | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |
|---|---|---|---|---|---|---|---|---|---|
| $A_i$ | 0 | $\mathbb{Z}$ | $\mathbb{Z}/3$ | $(\mathbb{Z}/2)^2$ | $\mathbb{Z}/2$ | $\mathbb{Z}\oplus\mathbb{Z}/2$ | $(\mathbb{Z}/2)^3$ | $\mathbb{Z}/2\oplus\mathbb{Z}/8$ | $\mathbb{Z}/2$ |

**Compared (helper and main session):** for every $i\leq19$ this is the stable stem modulo the image of J, plus $\mathbb{Z}$ if 4 divides $i$. So the table can be computed from ours, much further than 19.

The same space at each prime (Genetics, p. 24; read): away from 2, $G/PL$ and $G/\mathrm{Top}$ are $BO$; at 2, $G/\mathrm{Top}$ is a product of Eilenberg–MacLane spaces, and $G/PL$ too except for one $k$-invariant, $\delta Sq^2$, between degrees 2 and 4. That one is Rochlin's theorem.

*Geometric periodicity and the invariants of manifolds* (1971), p. 69 (read) splits the stems for $n\leq19$ into two rows: classes seen by K-theory (the image of J and the family $\mu$) and the rest. In every degree the two rows add up to our table (helper, looked over by the main session). It is an early form of what we show as the $K(1)$-local sphere, and Sullivan calls it the rational points of K-theory.

A smaller table for the same essay, Seminar, Theorem 9, p. 98 (read): the piecewise linear manifolds homotopy equivalent to $\mathbb{CP}^n$ correspond to $\mathbb{Z}$, $\mathbb{Z}\oplus\mathbb{Z}/2$, $\mathbb{Z}\oplus\mathbb{Z}/2\oplus\mathbb{Z}$, … for $n=3,4,5,\dots$

### 2.3 The primes of the exotic spheres (stated; the meaning ours)

MIT, p. 232 (read): at an odd prime $p$ the smooth theory of bundles is a direct summand of the topological one, except for the irregular primes and the primes for which 2 has odd order modulo $p$.

**Ours:** these are the primes that divide the order of some $bP_{4i}$ with $2\leq i\leq(p-1)/2$. That order is $2^{2i-2}(2^{2i-1}-1)$ times the numerator of $4B_{2i}/i$. The factor $2^{2i-1}-1$ is divisible by $p$ for some $i$ exactly if 2 has odd order, and the numerators bring in the irregular primes. Computed for all odd $p\leq107$, both lists are 7, 23, 31, 37, 47, 59, 67, 71, 73, 79, 89, 101, 103.
The essay already shows $28=4\cdot7$, $992=32\cdot31$ and $8128=64\cdot127$, so the first primes are on the page.

### 2.4 Odd spheres that are loop spaces at a prime (theorem)

MIT, p. 103 (read): for odd $p$ the $p$-completed sphere $S^{n-1}$ is a loop space if and only if $n$ is even and $n$ divides $2p-2$. So $S^{2n-1}$ is one exactly if $n$ divides $p-1$. The proof builds the space: $\mathbb{Z}/n$ sits in the $p$-adic units and acts on $K(\mathbb{Z}_p,2)$; the completed quotient has a polynomial ring on one class of degree $2n$, and its loops are the sphere (pp. 104–105; read as text). At 2 only $S^1$ and $S^3$ remain.

| | $S^3$ | $S^5$ | $S^7$ | $S^9$ | $S^{11}$ | $S^{13}$ |
|---|---|---|---|---|---|---|
| loop space at $p$ | all $p$ | $p\equiv1\,(3)$ | $p\equiv1\,(4)$ | $p\equiv1\,(5)$ | $p\equiv1\,(6)$ | $p\equiv1\,(7)$ |

(The table is the corollary written out; $S^3$ is a group.) It stands well beside `hopf-fibrations`: at 2 the list of good spheres ends at once, at odd primes it never ends.

### 2.5 A map of degree d (example stated; the formula by Toda 1952)

MIT, p. 34 (read): a map of degree $d$ on $S^2$ multiplies $\pi_3(S^2)=\mathbb{Z}$ by $d^2$; a map of degree 2 on $S^4$ acts on $\pi_8(S^4)=(\mathbb{Z}/2)^2$ by the matrix with rows $(0,1)$, $(0,0)$, found by David Frank; and a map of degree $d$ is nilpotent on the $d$-torsion of every $\pi_j(S^i)$.

**The calculation (Toda 1952, *Some relations in homotopy groups of spheres*, Corollary (4.4); found again by us):** $(2\iota_4)\circ\nu_4=4\nu_4-E\nu'$. Compose with $\eta_7$: $\nu_4\eta_7$ goes to $E\nu'\eta_7$, and $E\nu'\eta_7$ goes to 0. So doubling the sphere does not double its homotopy groups, and only in the stable range does the difference go away. The atlas shows the groups but says nothing on this. A table of the maps of degree 2 for small spheres can be made from Toda's Hopf invariants, and Frank's example tests it.

### 2.6 One prime at a time (theorem)

The arithmetic square puts a space together from its completions and its rational form. Examples from Sullivan (helper, except where noted):

- Every self-map of $\mathbb{HP}^\infty$ has degree 0 or an odd square on $S^4$; the maps are built prime by prime (Genetics, pp. 58–59; MIT, p. 164).
- At an odd prime the completion of $BO_2$ is that of $\mathbb{HP}^\infty$. So a space with two homotopy groups gets infinitely many, those of $S^3$ (MIT, pp. 75–76).
- The spheres of §2.4.
- Idea 6 of the Adams note: $S^3\times S^7$ at 2, $\operatorname{Sp}(2)$ at the other primes.
- Completing the classifying space of the infinite symmetric group gives the stable stems (MIT, p. 73).

### 2.7 The Sullivan conjecture (theorem)

MIT, pp. 179–180 (read as text): the fixed points of an involution, completed at 2, should be the homotopy fixed points. For the trivial involution this says that the based maps from $\mathbb{RP}^\infty$ to a finite complex form a contractible space. Haynes Miller proved this in 1984; the editor also names Carlsson and Lannes. It is the unstable neighbour of Segal's conjecture. MIT, pp. 183–186 (helper) draws the consequence for algebraic varieties: the real points are seen by étale homotopy, at 2.

### 2.8 Free loop spaces (theorem)

*The homology theory of the closed geodesic problem* (with Vigué-Poirrier, 1976), pp. 643–644 (helper): the rational cohomology of the free loop spaces of $S^n$, $\mathbb{CP}^n$ and $\mathbb{HP}^n$. For $S^2$ there is one class in each degree. The method says nothing about closed geodesics on spheres. Whether every metric on $S^n$, $n\geq3$, has infinitely many is open as far as we know; not looked up.

## 3. What gave nothing

String topology and differential K-theory: of the papers read, none mentions Whitehead products, Hopf invariants, the e-invariant or the image of J (helper; several were read only in part). One bridge would be ours: Adams's complex e-invariant is the character of a framed manifold in *Characters for complex bundles and their connections* (with Simons). It sees only 12 of the 24 in stem 3. Also nothing: the works on quasiconformal and Lipschitz manifolds, on affine manifolds, on local formulas for characteristic classes.

## 4. Not read

The middle parts of the thesis (searched only), sections 1 to 7 of the paper with Morgan on the transversality class, and the proofs almost everywhere. Two manuscripts have no file on the author's page. The second part of the MIT notes was never written.
