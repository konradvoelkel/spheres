# Ideas for the atlas from the works of Victor Snaith

> 2026-12-26. Konrad asked to go through the works of ten mathematicians one after another, in the manner of [`morava-ideas.md`](morava-ideas.md); this is the first of the ten.
> **Konrad chose ideas 1 to 4 the same day, and they are built**, as sections of the essays `hopf-fibrations`, `kervaire-invariant-one`, `why-24` and `bott-periodicity`. Where §2 speaks of them as still to do, it is superseded; what was read for them is in
> `docs/VERIFICATION.md`, with the matrix of 2.1 in a corrected normalisation. The rest is undecided. The list of works, with what was obtained and read, is [`snaith-bibliography.md`](snaith-bibliography.md).

Victor Percy Snaith, 1944–2021. The stable splitting of $\Omega^n\Sigma^nX$ and the construction of K-theory from the stable homotopy of $\mathbb{CP}^\infty$ carry Snaith's name. The later work is mostly number theory
(Galois modules, explicit Brauer induction), with a return to the Kervaire invariant after 2000.

How sure each statement is: **theorem** (proved, with the place), **conjecture**, **ours** (an argument or computation of this note, refereed by nobody). "Read" means that the main session saw the statement at the place
named. "Helper" means that only a cheaper model read it; read the place before anything is cited. Page numbers are printed ones unless "PDF" is said. "The book" is *Stable homotopy around the Arf–Kervaire invariant* (2009).

## 1. The answer in short

The works contain **no new value for the tables**. They offer short proofs and explicit examples for essays we already have. In order of what we would take up:

| | Idea | Becomes | Sure? | First step | Size |
|---|---|---|---|---|---|
| 1 | **Hopf invariant one by a 2×2 matrix.** An Adams operation on the K-homology of $\mathbb{RP}^n$ leaves only $n=1,3,7$ | a section in `hopf-fibrations` | theorem | read Proposition 6.1.7 and Theorem 1.5.6 of the book on the page | small |
| 2 | **The Kervaire invariant seen by K-theory.** Lifted to $\mathbb{RP}^\infty$, a class has invariant one exactly if one K-theory image in a finite cyclic group is not zero; and a framed 30-manifold | a section in `kervaire-invariant-one`, linked with the note on Kahn–Priddy | theorem | read Knapp's proof if it can be had, and Jones's paper of 1978 | small to medium |
| 3 | **24 as the largest $m$ for which every unit squares to 1.** With the exponents 4, 6, … the same rule gives 240, 504, … | a paragraph in `why-24`, a line in `image-of-j` | theorem | write the elementary proof out | very small |
| 4 | **K-theory from the projective space.** Invert the Bott class in the stable homotopy of $\mathbb{P}^\infty$, and K-theory comes out, in topology and over a base scheme | a section in `bott-periodicity`, perhaps an item that joins the atlases | theorem | collect the hypotheses on the base in arXiv 0712.2817 | small |
| 5 | **Whitehead squares are never divisible by 4** on the spheres $S^{8m-1}$ | a test on the unstable tables, a sentence in the essay of idea 2 | theorem | collect the squares $[\iota_n,\iota_n]$ the atlas already names | very small |
| 6 | **Rational stems over number fields**, with ranks for a few fields | a small family beside the one over $\mathbb{Z}$ | theorem of others, applied by us | choose the fields; read Weibel IV.1.18 again | small |
| 7 | **The operation $\psi^3$ as one infinite triangular matrix** with diagonal $1,9,9^2,\dots$ | an essay for readers who like matrices | theorem | decide if it is wanted | medium |
| 8 | **Stable homotopy of $BU(n)$ up to degree 10** | a test for our programs | theorem, printed table of 1979 | see which program can take $\mathbb{CP}^\infty$ | small |

**Our recommendation: 1, 2 and 3 together, then 4.** Idea 1 is the best find: a complete proof of a famous theorem that fits on half a page, in an essay that now only quotes Adams.

## 2. The ideas in detail

### 2.1 Hopf invariant one by a 2×2 matrix (theorem)

**The idea.** The Whitehead square $[\iota_n,\iota_n]$ vanishes exactly for $n=1,3,7$. For these $n$ the sphere is an H-space. For the converse:

1. If the square vanishes, the double cover $S^{n-1}\to\mathbb{RP}^{n-1}$ is stably trivial at the prime 2, so $\mathbb{RP}^n$ splits stably as $\mathbb{RP}^{n-1}\vee S^n$. This step uses the Snaith splitting and the Kahn–Priddy map.
2. K-homology excludes even $n$. For $n=2t+1$ it is $\mathbb{Z}\oplus\mathbb{Z}/2^t$ in odd degrees, and in a suitable basis
$$\psi^k=\begin{pmatrix}1&\frac{1-k^{t+1}}{2k^t}\\0&1\end{pmatrix}.$$
3. A splitting needs a vector fixed by $\psi^k$ over the generator, so $k^{t+1}\equiv1\bmod 2^{t+1}$ for every odd $k$. For $k=3$ this leaves $t+1=1,2,4$.

**Where.** The book, Theorem 6.3.2, p. 130, with 6.3.1, p. 129 (read). The matrix is Corollary 6.1.9 and Proposition 6.1.10(b), pp. 123–124 (read); the K-groups are Proposition 6.1.7, PDF p. 135 (helper). According to the book the argument first appeared in a book review by Snaith.

**The last step in numbers (ours).** The power of 2 in $3^m-1$ is 2 for odd $m$ and $2^{\nu_2(m)+2}$ for even $m$. We need at least $2^m$:

| $m$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| exponent of 2 in $3^m-1$ | 1 | 3 | 1 | 4 | 1 | 3 | 1 | 5 |
| enough? | yes | yes | no | **yes** | no | no | no | no |

From $m=5$ on, $m$ is larger than $\nu_2(m)+2$, so nothing more can come. These are the spheres $S^1,S^3,S^7$.

**In the atlas.** `hopf-fibrations`, section "Why there are no more", which cites Adams and gives no reason.

**Limits.** Step 1 rests on two theorems the essay would quote. The degree in which $\psi^k$ is normalised needs care.

### 2.2 The Kervaire invariant seen by K-theory (theorem)

**The idea.** By Kahn and Priddy every 2-primary element of a positive stem comes from a stable map $\Theta$ of a sphere to $\mathbb{RP}^\infty$. Let the stem be $2^{n+1}-2$. Then the image of $\Theta$ in the stem has Kervaire invariant one
exactly if $Sq^{2^n}$ is not zero on the cone of $\Theta$, and exactly if the image of $\Theta$ in
$$ju_{2^{n+1}-2}(\mathbb{RP}^\infty)\cong\mathbb{Z}/2^{n+2}$$
is not zero. Twice that image is always zero. Here $ju$ is the fibre of $\psi^3-1$ on 2-adic connective K-theory. So the K-theory of the sphere itself does not see these classes, but the K-theory of the space they come from does.

**Where.** arXiv 1001.4751 §8.2 and Theorem 8.8; the book, Theorem 7.2.2, p. 148 (read). Conjectured by Barratt, Jones and Mahowald. The survey names Knapp (1997) for the first complete proof; Snaith gave others from 2002 on.

**A framed manifold of dimension 30.** Let $M=\mathbb{RP}^2\#(S^1\times S^1)$, let $X\to M$ be a certain principal bundle for the dihedral group $D_8$, and let $D_8$ permute four factors. Then $N=X\times_{D_8}(\mathbb{RP}^7)^4$ is a closed
manifold of dimension $2+28=30$ that can be framed. With the 4-plane bundle made from the four Hopf line bundles it gives a framed 30-manifold of Kervaire invariant one. The book, Lemma 2.3.2, p. 45 (read), and Proposition 2.3.4,
PDF p. 61 (helper). The invariant is that of the pair of manifold and bundle: another framed manifold is made from it, and $N$ itself is not claimed to have invariant one. John Jones used $X\times_{D_8}(S^7)^4$ in 1978.

**In the atlas.** `kervaire-invariant-one`; the note `kahn_priddy_stems_from_rp_infinity`. The dimensions 2, 6, 14 are products of two spheres, 30 is the first that is not.

**Limits.** The proofs were not checked. The book and the survey are older than the results of Hill–Hopkins–Ravenel and of Lin–Wang–Xu, and expect no class in dimension 126. For that the atlas's own item holds.

### 2.3 24 as the largest $m$ for which every unit squares to 1 (theorem)

**The idea.** For even $n$ let $w_n$ be the largest $m$ such that $a^n\equiv1\bmod m$ for all $a$ prime to $m$. Then $w_n$ is the denominator of $B_n/2n$.

| $n$ | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 |
|---|---|---|---|---|---|---|---|---|
| $w_n$ | 24 | 240 | 504 | 480 | 264 | 65520 | 24 | 16320 |

So the image of J in stem $2n-1$ has the order $w_n$.

**Where.** arXiv math/0203293 p. 2, the definition of $w_{n+1}(\mathbb{Q})$ after Conjecture 1.2 (read). We computed both sides for all even $n$ from 2 to 22; they agree.

**In the atlas.** `why-24` does not have it. `what-a-weight-is` uses that $a^2\equiv1\bmod 24$, but not that 24 is the largest such number. `image-of-j` has the denominators.

**Limits.** A characterisation of the number, not a reason for the group. For the essay we would write out the elementary proof: $m$ may contain a prime $p$ only if $p-1$ divides $n$, and the power of $p$ follows from the structure
of $(\mathbb{Z}/p^k)^\times$.

### 2.4 K-theory from the projective space (theorem)

**The idea.** Take the stable homotopy of $\mathbb{CP}^\infty$ and invert the class $\beta$ of $\mathbb{CP}^1$. The result is periodic complex K-theory: $\Sigma^\infty_+\mathbb{CP}^\infty[\beta^{-1}]\simeq KU$. With $BU$ in place of $\mathbb{CP}^\infty$ one
gets periodic complex cobordism. Every torsion class of $\pi^s_*(\mathbb{CP}^\infty)$ dies on the way: some power of $\beta$ kills it.

**Where.** *Algebraic cobordism and K-theory* (1979), Theorems 9.1.1 and 9.1.2, p. 79 (read). Over a noetherian base of finite dimension: Gepner–Snaith, arXiv 0712.2817, Theorems 4.17 (read) and 3.9 (text), for $\mathrm{KGL}$ (homotopy K-theory if the
base is not regular) and for periodic $\mathrm{MGL}$. Annala, Hoyois and Iwasa, arXiv 2204.03434, treat K-theory that is not homotopy invariant (search result, not read).

**In the atlas.** `bott-periodicity` says that $\mathrm{KGL}$ is periodic; this says that it is what periodicity makes of line bundles. One statement holds in two of our theories, so it could also be an item.

**Limits.** We found no version for $\mathrm{KO}$ or $\mathrm{KQ}$. The memoir asks (Problem 3, PDF p. 152; helper) if $\mathrm{KO}$ comes from $\mathbb{HP}^\infty$ in this way. Two short searches found no answer. Before that
goes to `/open/` it needs a proper search.

### 2.5 Whitehead squares are never divisible by 4 (theorem)

**The idea.** On $S^{8m-1}$ the square $[\iota,\iota]\in\pi_{16m-3}(S^{8m-1})$ is never divisible by 4, and it is divisible by 2 only if $8m$ is a power of 2.

**Where.** The book, Theorem 6.3.4, p. 131 (read). The proof rests on Theorem 8.1.2, which was not checked.

**In the atlas.** On $S^{15}$ the tables have $[\iota_{15},\iota_{15}]=\pm2\sigma_{15}^2$ with $\sigma_{15}^2$ of order 4 (Toda, (10.10)): divisible by 2, not by 4, and 16 is a power of 2. That is the first case of the theorem. The statement on 2 is
in the atlas in a sharper form, from Hill–Hopkins–Ravenel, Theorem 1.5; the one on 4 is new. It can become an automatic test.

### 2.6 Rational stems over number fields (theorem of others, applied by us)

**The idea.** The essay on the two halves of zeta has the rational stems over $\mathbb{Z}$. For the ring of integers of a number field with $r_1$ real and $r_2$ pairs of complex places the group $\pi_{-1,-n}\otimes\mathbb{Q}$ has rank $r_1+r_2$
for odd $n\geq3$ and $r_2$ for even $n\geq2$. Over $\mathbb{Q}(i)$ or $\mathbb{Q}(\sqrt{-3})$ there is a class already for $n=2$, and its regulator belongs to $\zeta_F'(-1)$.

**Where.** The ranks are Borel's; they stand in Choo–Snaith, arXiv 0904.3300 p. 12 (helper), and in our note `motivic_serre_finiteness`. The programs of Choo, Mannan, Sánchez-García and Snaith (arXiv 0908.3765) approximate the regulator.

**Limits.** The ranks are not new to the atlas; a table for four or five fields would be. The computed regulators have error bounds too wide to be entered as values.

### 2.7 The operation $\psi^3$ as a triangular matrix (theorem)

The left $bu$-module automorphisms of $bu\wedge bo$ that act trivially on mod 2 homology form the group of infinite upper triangular matrices over the 2-adic integers. The operation $1\wedge\psi^3$ is conjugate to the matrix with $1,9,9^2,\dots$ on the
diagonal and ones above it: Barker–Snaith, arXiv math/0502472, Theorem 1.1 (read); the book, Theorem 5.1.2 (helper). The products $(\psi^3-1)(\psi^3-9)\cdots$ then lose one column after the other. It is a good example to compute by hand, but it
belongs to $bu\wedge bo$, for which the atlas has no table.

### 2.8 A table to test programs with (theorem)

$\pi^s_j(BU(n))$ is a direct sum of pieces $A_j(1),\dots,A_j(n)$. Modulo odd torsion, for $j\leq10$, the memoir of 1979 has (Tables 6.2–6.6, p. 26, read):

| $j$ | 2 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|
| $A_j(1)=\pi^s_j(\mathbb{CP}^\infty)$ | $\mathbb{Z}$ | $\mathbb{Z}$ | $\mathbb{Z}/2$ | $\mathbb{Z}$ | $\mathbb{Z}/2$ | $\mathbb{Z}\oplus\mathbb{Z}/2$ | $\mathbb{Z}/8$ | $\mathbb{Z}$ |
| $A_j(2)$ | – | $\mathbb{Z}$ | – | $\mathbb{Z}$ | – | $\mathbb{Z}^2$ | $\mathbb{Z}/2$ | $\mathbb{Z}^2\oplus\mathbb{Z}/2$ |
| $A_j(3)$ | – | – | – | $\mathbb{Z}$ | – | $\mathbb{Z}$ | – | $\mathbb{Z}^2$ |
| $A_j(4)$ | – | – | – | – | – | $\mathbb{Z}$ | – | $\mathbb{Z}$ |
| $A_j(5)$ | – | – | – | – | – | – | – | $\mathbb{Z}$ |

Check (ours): the rank of $A_{2m}(n)$ is the number of partitions of $m$ into $n$ parts, as it must be. The first row is Mosher's computation.

## 3. Other candidates

| | Where | Sure? | Use |
|---|---|---|---|
| Symmetric maps $(S^n)^m\to S^n$, $n=2t+1$, exist for $m=3$ and $4$ with a degree divisible only by 2 and 3 on each factor | Snaith–Ucci, *Pacific J. Math.* 45 (1973), §3, pp. 375–376 (read) | theorem | an aside: how far a sphere is from having a commutative product |
| $\Omega S^n$ is homotopy commutative exactly for $n=1,3,7$; otherwise its nilpotency is 2 (odd $n$) or at most 3 (even $n$) | *Osaka J. Math.* 13 (1976), Corollary 2.4 (helper) | theorem | `from-unstable-to-stable`: iterated Whitehead products stop early |
| Kervaire classes do not factor through $\mathbb{RP}^\infty\wedge\mathbb{RP}^\infty$ by the Hopf construction | arXiv 1002.4845, Theorem 1.2 (read in the text) | theorem as stated | none now |
| For $n>2$ the lift of a Kervaire class does not desuspend to $S^{2^n-1}\to\Sigma\mathbb{RP}^\infty$ (Kee Lam) | the book, Theorem 2.3.6, PDF p. 61 (helper) | theorem as stated | a sentence for the EHP pages |
| Second Stiefel–Whitney class of a trace form, by Serre | *Canad. Math. Bull.* 28 (1985), Theorem 1.6 (helper) | theorem | an example for `why-quadratic-forms`, which has trace forms already |
| Bott-inverted hermitian K-theory satisfies étale descent; $\mathrm{KO}\wedge C\eta=\mathrm{KU}$ in algebra | *Canad. J. Math.* 39 (1987), Theorem 3.3 (helper) | theorem | background for the pages on $\mathrm{KQ}$ |
| K-theory with finite coefficients surjects onto étale K-theory after inverting Bott, $\ell>3$ | Dwyer–Friedlander–Snaith–Thomason, *Invent. Math.* 66 (1982), Theorem 1 (helper) | theorem | history of the Quillen–Lichtenbaum conjecture |
| Kochman's computation of the stems grew out of work with Snaith on $B\mathrm{Sp}$ in 1979 | arXiv 1001.4751 §2.2 (read in the text) | Snaith's account | a sentence for `/notes/history/` |

**Conjectures and questions, not for `/open/` yet:** Adams operations on algebraic K-theory against the motivic Steenrod operations, and a motivic form of the Snaith splitting (the book, PDF pp. 224–225; helper). The later literature was not searched.

**No bearing on the atlas:** Galois module structure, explicit Brauer induction, Stark's conjecture, *Derived Langlands*. Only introductions and main statements of these were read.

## 4. What was read, and what is missing

- **Obtained:** 39 entries of the bibliography, among them the memoir of 1979, the book of 2009 (as a scan, read by OCR), and all 20 arXiv listings.
- **Read by the main session:** only the places marked "read" above. Everything else rests on the notes of four helpers.
- **Missing:** 102 entries, among them most of the work on homotopy theory from 1970 to 1984. The ones that matter most: *The complex J-homomorphism. I* (1977) and *The 2-primary J-homomorphism* (1977), *On the stable cohomotopy of $\mathbb{RP}^\infty$* (1978),
  *Localized stable homotopy of some classifying spaces* (1981), *On $\pi_*(BO)$ and the Arf invariant of framed manifolds* (1982, with Tornehave), the second memoir (1983), and *A history of the Arf–Kervaire invariant problem* (2013).
  They could add to ideas 2 and 4, and to the pages on the image of J.
