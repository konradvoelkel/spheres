# Ideas for the atlas from the works of Jack Morava

> 2026-12-26. Konrad asked to go through all of Morava's work, as far as it can be had, for ideas that could give the atlas insights.
> **Konrad chose ideas 1 to 4 the same day, and they are built**: the essays `the-chromatic-picture` and `two-halves-of-zeta`, the heights on `/ext/odd/`, the problem `chromatic_splitting_conjecture`, and
> the rational stems over ℤ (`dfjk_rational_stems_spec_z`, `dfjk_rational_stems_spec_z_zero`). The rest is undecided. Where §2 speaks of ideas 1 to 4 as still to do, it is superseded; what was read for them is in `docs/VERIFICATION.md`.
> The list of works, with what was obtained and read, is [`morava-bibliography.md`](morava-bibliography.md).

Jack Johnson Morava, 6 August 1944 – 1 August 2025. Morava saw that the starting page of Novikov's spectral sequence is sorted by the height of
formal groups, and that the cohomology of one $p$-adic group for each height governs it.

How sure each statement is: **theorem** (proved, with the place), **conjecture**, **suggestion** (Morava's own guess or analogy), **ours** (an argument or
computation of this note, refereed by nobody). "Read" means read by the main session at the place named. "Helper" means that only a cheaper model
read it; read the place before anything is cited.

## 1. The answer in short

The works contain **no new value for the tables**. What they offer is structure: which height a class can belong to, what the pieces of the chromatic
picture add up to, and why the image of J and the rational stems over ℤ are two halves of one story. In order of what we would take up:

| | Idea | Becomes | Sure? | First step | Size |
|---|---|---|---|---|---|
| 1 | **A lowest height for every class at an odd prime.** Morava's vanishing theorem bounds the height from the filtration alone | a column or a tint on `/ext/odd/`, a section in the essay on the chromatic picture | theorem, applied by us | read Ravenel 5.1.15 and 5.1.16 on the page image, then add the bound to the script that writes the tables | small |
| 2 | **The rational K(n)-local sphere, at every height and prime.** Expected since Morava's work of the 1970s, proved in 2024 | a section in the same essay, perhaps a row of a K(n)-local sphere | theorem (preprint) | read Theorem A of arXiv 2402.00960 on the page image | small |
| 3 | **How the heights are glued.** The chromatic splitting conjecture, its failure at $n=p=2$, the theorem of November 2026, and Morava's count of the pieces | an open problem with its state, a small table | theorem and conjecture, kept apart | read Hovey's statement of the conjecture, and Beaudry's paper | small to medium |
| 4 | **Two halves of zeta.** Values at negative integers give the image of J, values at odd positive integers the rational stems over ℤ | an essay; the values wait in `TODO.md` (C-25) | the two halves are theorems, the parallel is an analogy | get Weibel's chapter or Borel and Soulé, then enter C-25 | medium |
| 5 | **The integers from the 3-sphere.** $H\mathbb{Z}$ and $H\mathbb{F}_2$ are Thom spectra over double loop spaces of $S^3$; braids give a picture | an essay with a picture, a constraint between two atlases as an aside | theorem, others' | read Mahowald's or Blumberg's proof for the exact statement | medium |
| 6 | **Primary sources for the history.** The note of November 1972, the lecture notes of 1973, "Forms of K-theory" (written 1973) | two or three sentences and references in `/notes/history/` | read | a decision: may the notes on Haynes Miller's page be cited | small |
| 7 | **Stems 0 to 3 as gradings and twists of K-theory.** The Picard spectrum of KU is the dual of the first stems | a note at the stems 1 and 2; a conjecture with $\mathbb{Z}/24$ as an open problem | theorem and conjecture | read §5.5 of arXiv 2306.10112 on the page | small |
| 8 | **An independent check of `oddnov`** against the cohomology of the height-2 group | a test | theorem to compare with | see if `oddnov` can take the module $BP_*/(p,v_1)$ | medium |

**Our recommendation: 1, 2 and 3 together**, as one revision of the essay on the chromatic picture. That essay ends with the telescope conjecture and says
under "Putting the heights together" only that the tower converges. Idea 1 is the only one that says something about every class we have already computed.

## 2. The ideas in detail

### 2.1 A lowest height for every class (theorem; the application is ours)

**The idea.** Classes of the Adams–Novikov $E_2$ term are sorted into layers, one for each height $n$. For the layer $n$ Morava showed that the cohomology
stops: if $p-1$ does not divide $n$, it is zero above degree $n^2$, because the stabilizer group $S_n$ has that dimension. So a class of high filtration cannot
belong to a low height.

**Where.** Morava, *Annals* 1985, 2.0.2 (the periodic part is the cohomology of the group), 2.2.1 and 2.2.2 (dimension $n^2$, duality), read. Announced in the
lecture notes of 1973, PDF p. 94, read. As "Morava Vanishing Theorem" in Ravenel's green book, 1.4.11 and 5.1.15, read in the text layer:
$\mathrm{Ext}^s(M^0_n)=0$ for $s>n^2$ if $(p-1)\nmid n$.

**What follows (ours).** Layer $n$ contributes to filtration $s$ through $\mathrm{Ext}^{s-n}(M_0^n)$, and $M_0^n$ is built from copies of $M_n^0$ (Bockstein sequences, Ravenel 5.1.16). So a class in filtration
$s$ has height at least the smallest $n$ with $n^2+n\ge s$ or $(p-1)\mid n$. For $s\ge2$ at an odd prime height 1 drops out as well, because its
contribution to $\mathrm{Ext}^2$ vanishes in positive stems (Ravenel, PDF p. 185, text layer).

| Filtration | 2–6 | 7–12 | 13–20 | 21–30 | from 31 on |
|---|---|---|---|---|---|
| height at least, $p=5$ | 2 | 3 | 4 | 4 | 4 |
| height at least, $p=7$ | 2 | 3 | 4 | 5 | 6 |

Counted on the tables in `data/ext/` in the complete range (nonzero groups $\mathrm{Ext}^{s,t}$ with $s\ge2$):

| $p$ | groups | ≥ 2 | ≥ 3 | ≥ 4 | ≥ 5 | ≥ 6 | higher |
|---|---|---|---|---|---|---|---|
| 5 (to stem 1046) | 1242 | 244 | 264 | 734 | – | – | – |
| 7 (to stem 2176) | 1068 | 233 | 235 | 238 | 209 | 153 | – |
| 11 (to stem 8262) | 2161 | 368 | 350 | 389 | 400 | 337 | 317 |

Each group is counted once, at its lowest possible height. At $p=5$ more than half of the groups cannot have a height below 4.

**The surprise.** $\alpha_1$ has height 1 and $\beta_1$ height 2, but their product need not. At $p=5$ the class $\alpha_1\beta_1^3$ in stem 121 has filtration 7, so its
height is at least 3. It is the first such class at $p=5$, and it survives: the atlas has the 5-primary $\pi^s_{121}=\mathbb{Z}/5$. At $p=7$ the first is in stem 257.
The powers of $\beta_1$ climb until they need the height $p-1$, where the group has elements of order $p$ and its cohomology never stops.

**Limits.** It is a lower bound, for the algebraic layers. At $p=3$ it says nothing beyond height 2, because $p-1=2$; at $p=2$ nothing at all. To say the same of homotopy ("$L_2S$ does
not see $\alpha_1\beta_1^3$") one needs the vanishing above $n^2+n$ for $L_nS$ when $n<p-1$, due to Hovey and Sadofsky; a search result names it, we have not read it.

**In the atlas.** Nothing of the kind. The pages `/ext/odd/` do not mention heights beyond a link to the essay.

### 2.2 The rational K(n)-local sphere (theorem, preprint)

**The idea.** With rational coefficients the cohomology of $S_n$ is an exterior algebra on classes of degree $1,3,\dots,2n-1$. Morava pointed this out (*Annals* 1985, Remark 2.2.5, read; it is
Lazard's theorem applied to a division algebra), and the work suggested that it gives the rational homotopy of the K(n)-local sphere.

**What became of it.** Proved. Barthel, Schlank, Stapleton and Weinstein, arXiv 2402.00960v2 (2025), Theorem A (read in the text layer, p. 2): for all $n$ and $p$

$$\mathbb{Q}\otimes\pi_*L_{K(n)}S\cong\Lambda_{\mathbb{Q}_p}(\zeta_1,\dots,\zeta_n),\qquad|\zeta_i|=1-2i.$$

They trace the expectation to Morava's work of the early 1970s. Before, it was known for $n\le2$ only.

**In the atlas.** The essay computes the case $n=1$, $p=5$: a $\mathbb{Z}_5$ in the degrees 0 and $-1$. That is $\Lambda(\zeta_1)$. The next line would be $n=2$: the degrees $0,-1,-3,-4$.
Rational classes sit only in degrees $\le0$, so none of them is a stem; the essay should say that.

### 2.3 How the heights are glued (theorem and conjecture)

**The idea.** $L_nS$ is glued from $L_{K(n)}S$ and $L_{n-1}S$. Hopkins's chromatic splitting conjecture says exactly how. Morava's note arXiv 1406.3286 (read in full) counts what it
would mean: the copies of $(\mathbb{Q}/\mathbb{Z})_{(p)}$ in $\pi_*L_nS$. With $L_n(T)=\sum_s(\text{number in }\pi_{-s})\,T^s$ and $\epsilon_k(T)=\prod_{0\le i<k}(1+T^{2i+1})$, the Proposition of §2 gives

$$\sum_{n\ge0}L_n(T)u^n=\Bigl(1-\sum_{k\ge1}\epsilon_{k-1}(T)(uT^2)^k\Bigr)^{-1}.$$

| $n$ | Copies of $\mathbb{Q}/\mathbb{Z}$, by degree | Together |
|---|---|---|
| 1 | $\pi_{-2}$: 1 (theorem, Ravenel) | 1 |
| 2 | $\pi_{-4}$: 2, $\pi_{-5}$: 1 | 3 |
| 3 | $\pi_{-6}$: 4, $\pi_{-7}$: 3, $\pi_{-9}$: 1, $\pi_{-10}$: 1 | 9 |
| 4 | $\pi_{-8}$: 8, $\pi_{-9}$: 8, $\pi_{-10}$: 1, $\pi_{-11}$: 3, $\pi_{-12}$: 3, $\pi_{-13}$, $\pi_{-14}$, $\pi_{-16}$, $\pi_{-17}$: 1 each | 27 |

The rows to $n=3$ are in the paper and agree with our recursion; row 4 is ours. The sums are $3^{n-1}$, as they should be, checked to $n=6$. We use the Proposition, not the Corollary on p. 4.

**State of the conjecture** (Beaudry–Schlank read in full; arXiv 2402.00960, arXiv 2611.27879 and the papers by OpenAI in the introduction; the first two points only in abstracts and citations):

- $n=p=2$: the strong form is false (Beaudry, *Geom. Topol.* 21, 2017). All predicted pieces are there, and some more (Beaudry–Goerss–Henn, *Geom. Topol.* 26, 2022).
- $n\le2$, odd $p$: true, by long computations.
- Rationally: true for all heights and primes (arXiv 2402.00960).
- $n=p=3$, and $p\ge5$ with $p\le n<\sqrt2(p-1)$: the weak form is false (Beaudry–Schlank, hexagon:2610.00138, October 2026; proof found by Claude, verified by the two authors), so the strong form too. For $n=3$, $p\ge5$ a paper by OpenAI claims that the strong form is false; another claims a filtration by the predicted pieces for $p>n+1$. Rows 3 and 4 of the table above assume the strong form.
- From height $h$ to $h-1$: the weak form is true if $(p-1)\nmid(h-1)$, and for $h=2$, $p$ odd, the strong form has a proof without long computations (arXiv 2611.27879v1, 20 November 2026, Corollary B and Theorem C).

We have not settled whether the rational theorem already makes the count in the table unconditional.

**In the atlas.** The problem `chromatic_splitting_conjecture` on `/open/`, and a section of the essay `the-chromatic-picture` with the table above to $n=3$.

### 2.4 Two halves of zeta (theorems; the parallel is a suggestion)

**The idea.** The image of J in stem $4k-1$ is $\mathrm{Ext}^1$ of modules with Adams operations, and its order is the denominator of $\zeta(1-2k)/2$. The group $\mathrm{Ext}^1$ of mixed Tate motives over ℤ from
$\mathbb{Q}(0)$ to $\mathbb{Q}(n)$ is $K_{2n-1}(\mathbb{Z})\otimes\mathbb{Q}$, which is $\mathbb{Q}$ for odd $n>1$ and belongs to $\zeta(n)$. Even weights give finite groups, odd weights give rational ones. Geometrically:
vector bundles over spheres against bundles of smooth discs.

**Where.** arXiv math/0306151 §4.2; 0908.3124 §1; 1402.3693 §§1.1, 3.1 (the last one: helper). The two facts are of Adams and Quillen, and of Borel and Beilinson. The parallel is Morava's,
who calls it striking. The further hope, that one Galois group explains both, is a suggestion, and nobody has proved it.

**In the atlas.** More than half is there: the first half is in the essay on the image of J, and `dfjk_rational_stems_spec_z` gives the rational stems over ℤ as rational K-theory of ℤ. The entry says that
it stops because Borel's computation was not read, and `TODO.md` keeps that as C-25: $\pi_{-1,-(2k+1)}(\mathbb{1}_{\mathbb{Z}})\otimes\mathbb{Q}\cong\mathbb{Q}$ for $k\ge1$. So this idea gives an open task a reason:
the same motivic sphere over ℤ shows the image of J in positive stems and the odd zeta values in weight $-(2k+1)$.

### 2.5 The integers from the 3-sphere (theorem, others')

**The idea.** $H\mathbb{F}_2$ is the Thom spectrum of a bundle over $\Omega^2S^3$ (Mahowald), and $H\mathbb{Z}$ of one over $\Omega^2(S^3\langle3\rangle)$, $S^3$ with $\pi_3$ removed (Mahowald, Hopkins).
In other words $H\mathbb{Z}$ is the sphere spectrum divided by an action of a loop space of $S^3$. At an odd prime the first class that has to die is $\alpha_1$ in stem $2p-3$, and it comes from $\pi_{2p}(S^3)$.

**Where.** Beardsley–Morava, arXiv 1710.05992, §2.2, Theorem 1 in §2.4, §3.1 (read). Braids: the braid groups together give $\Omega^2S^2=\mathbb{Z}\times\Omega^2S^3$, the ℤ is the writhe, and the braids of writhe 0 give
$\Omega^2(S^3\langle3\rangle)$ (its appendix §4; Morava–Rolfsen, arXiv 1809.01994, §§5–8, read).

**Later work.** $C_2$-equivariantly: Behrens–Wilson, arXiv 1707.02582, and Hahn–Wilson, *Geom. Topol.* 24 (2020). Over ℂ: Cranford, arXiv 2610.26771v1 (October 2026), only relative to $\mathrm{MGL}$; Question 1.1 there, whether
the motivic $H\mathbb{F}_2$ is the Thom spectrum of a spherical bundle, is said to be open.

**In the atlas.** Nothing. It would be the first essay in which an unstable row, $\pi_*S^3$, produces the ground ring of the stable atlas.

### 2.6 Sources for the history (read)

- *The moduli variety for formal groups*, two pages, communicated by Atiyah on 22 November 1972. It states the layers, their codimension and their groups, and that the group at infinite height is the one
  behind the reduced Steenrod algebra. The essay says that a lost preprint of 1972 was found again in 2022 and cites Ravenel for it; now we can cite the text.
- Lecture notes, "Bording School", Princeton 1973, 98 handwritten pages on Haynes Miller's page, which names Morava as the author; the scan itself bears no name, and a reference in it dates to October 1973 (helper).
  PDF pp. 90–98 (read): height-$n$ comodules are the representations of $S_n$; their Ext is $H^*(S_n)$; at height 1 the class of degree 1 is Adams's e-invariant; duality of dimension $n^2$. That is twelve years before the *Annals*.
- *Forms of K-theory*, *Math. Z.* 201 (1989), written in 1973: cohomology theories from elliptic curves (Theorem 2, read). The closing remarks say why it was printed so late (helper).
- At $p=2$, stunted projective spaces were found on two roads, by Boardman from involutions and by Mahowald from the root invariant: arXiv 1106.5416, Remark iv (read). Morava's memory, not checked at the sources.

### 2.7 Stems 0 to 3 as gradings and twists of K-theory (theorem and conjecture)

**The idea.** The invertible modules over KU form a spectrum. Up to degree 3 it is the Anderson dual of the sphere: $\mathrm{pic}_0^3(KU)\simeq\Sigma^3I_{\mathbb{Z}}$ in that range. So the even and odd grading of K-theory is dual to $\eta^2$, the
twist by a real line bundle to $\eta$, and the twist by a class in $H^3(X;\mathbb{Z})$ to $\pi_0$. The first k-invariant $Sq^2$ is multiplication by $\eta$.

**Where.** Beardsley–Luecke–Morava, *Algebr. Geom. Topol.* 26 (2026), arXiv 2306.10112v3, Theorem 5.31 (read). Conjecture 5.35: the next step, the Brauer spectrum of KU, has $\pi_0=\mathbb{Z}/24$, dual to $\pi^s_3$.

**In the atlas.** Nothing on Picard spectra or duality.

### 2.8 A check of our programs at height 2 (theorem to compare with)

For $n=2$, $p\ge5$ the cohomology of the strict group has the Poincaré series $(1+T)^2(1+T+T^2)$, twelve dimensions in all, with $h_0,h_1$ in the internal degrees $2p^i(p-1)$ (*Annals* 1985, 2.2.4, read; Ravenel 6.3.22). The Ext of
$BP_*/(p,v_1)$ becomes that, periodically in $v_2$, once $v_2$ is inverted. A run of `oddnov` for this module at $p=5$ or 7 would test the program where no table is published. It needs a change of `oddnov` (coefficients in a quotient module) and a small run; not tried.

## 3. The other candidates

**Usable as one sentence, a note or a picture**

| Idea | Where | Kind | State |
|---|---|---|---|
| K-theory of finite sets is the sphere, so stems 1 and 2 are $K_1$ and $K_2$ of "𝔽₁": $\eta$ is the sign of a permutation, $\eta^2$ the double cover of the alternating groups | Chu–Morava, arXiv 1009.3235, Cor. 4.3, §5 (helper); notes on Manin's theorem §§I–III (read) | theorem, classical | good for a note at the stems 1 and 2 |
| J through the finite fields: $\mathbb{S}\to K(\mathbb{Z})\to K(\mathbb{F}_q)$ and $K_{2i-1}(\mathbb{F}_q)=\mathbb{Z}/(q^i-1)$ | the same notes §IV (read) | theorem, Quillen | partly in the atlas (stems over finite fields); the remarks on $q\to1$ are a suggestion |
| Image of J = the centre of the group, everything else = the non-abelian rest | *Annals* 1985, 2.1.5 (read) | theorem and reading | a sentence in the chromatic essay |
| Number of supersingular curves at $p$: how many copies of height 2 elliptic cohomology sees | arXiv 2006.16093 (read) | theorem, Baker | a small table |
| $\alpha_1$ explains why $(\mathbb{Z}/2^r)^\times$ is not cyclic | arXiv 1105.0539 §4, credited to Angeltveit (read) | remark | a curiosity for `why-24` |
| Interval, disc and 4-ball bound $S^0,S^1,S^3$ and invert the periodicity classes for $C_2$, $U(1)$, $SU(2)$ | arXiv 1210.4086 §1 (helper) | theorem as stated | a picture |
| Maps from $(\mathbb{P}^1(\mathbb{C}),\mathbb{P}^1(\mathbb{R}))$ that respect conjugation are a relative $\pi_2$ | arXiv math/0610048 §1.2 (read) | theorem; the reading as a $C_2$-group is ours | an elementary example for the $C_2$ pages |
| Away from 2 the same $E_2$ term comes from $\mathrm{MSp}$ and odd formal group laws | Baker–Morava, arXiv 1403.2596, after Thm 3.2 (read) | theorem | a remark; no gain for the programs |
| The Tate construction lowers the height by one | Ando–Morava–Sadofsky, *Geom. Topol.* 2 (1998), Theorem A (helper) | theorem | background for an essay on root invariants |

**Conjectures and suggestions: nothing to enter**

- A motivic version of MU with an action of the motivic Galois group (math/0306151 §4.5); one Galois group behind mixed Tate motives and Waldhausen's $A(*)$ (0908.3124 §3.2, 1108.4627); a fundamental groupoid of the stable
  homotopy category, with a map from the Weil group of $\mathbb{Q}_p$ to the units of the division algebra (math/0509001). Morava calls the last one speculative on its first page. The part about $\mathbb{Q}_p$ in its §§1.1–1.2 is a theorem (Weil, Shafarevich).
- Integral lifts of $K(n)$ indexed by local fields (1207.4011, 1808.08587), partly constructed; and Kervaire classes as topological automorphic forms (1105.0539 §3). The latter text calls dimension 126 open; the atlas follows Lin–Wang–Xu.
- A ring map from MU that lifts the Γ-genus (1101.1647): built away from 2; even zeta values on one side, odd ones on the other. Belongs to 2.4 as an aside.

**No bearing on the atlas** (read by the helpers): relativity and gravity, Lévi-Strauss, phylogenetic trees, chemical networks, games, networks, polylogarithms, loop groups, symplectic cobordism.

## 4. What was read, and what is missing

- **arXiv:** all 72 listings. One is withdrawn, and its replacement is there. The other 71 were obtained. 70 were read through, at least by a helper; of *The tangent bundle …* only version 1 could be had, and only its introduction was read.
- **Not on arXiv:** obtained and read are the *Annals* paper, *Forms of K-theory*, the Astérisque paper, the note of 1972, the notes of 1973, the typescript with Shimizu, four talks and notes, and some course sheets.
- **Read by the main session:** nine arXiv papers in full, seven in large part; of the *Annals* paper the introduction and §2, of *Forms of K-theory* the introduction to §2, the note of 1972, and 19 of the 98 pages of 1973.
- **Missing:** about 25 works, mostly printed between 1970 and 1995. The gap that matters is **three papers in Springer Lecture Notes 658 (1978)**, among them *The E₂-term of Novikov's spectral sequence*. Next *Browder–Fröhlich symbols* (1989) and *Some Weil group
  representations* (1988). They could change this list; the later works could not.
- `morava-to-waldhausen.pdf` on Miller's page is not by Morava: it is a letter of 1987 to Waldhausen signed by Tom Goodwillie (helper).
- No text refused processing by language models.
