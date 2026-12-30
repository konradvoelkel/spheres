# Ideas for the atlas from the works of Mark Mahowald

> 2026-12-26. The second of the ten mathematicians Konrad asked for, after [`morava-ideas.md`](morava-ideas.md) and Snaith. **Konrad chose ideas 1 to 4 the same day, and they are built**: 99 groups of $\operatorname{SO}(n)$ (the rest of the table is an open task in `TODO.md`), the essay `the-root-invariant`, a section in `exponents`, and two additions to `kervaire-invariant-one`. The other ideas are open. The list of works, with
> what was obtained and read, is [`mahowald-bibliography.md`](mahowald-bibliography.md).

Mark Edward Mahowald, 1931–2013, worked at Northwestern University from 1963. The atlas already rests on several of the papers: the image of J in the EHP sequence, the family $\eta_j$, the differentials with Tangora and Barratt, the class in
stem 62, $tmf$ and exotic spheres. This note lists only what is not in the atlas yet.

How sure each statement is: **theorem** (proved, with the place), **conjecture**, **ours** (an argument or computation of this note, refereed by nobody). "Read" means that the main session saw the statement at the place named, not that it
checked the proof. "Helper" means that only a cheaper model read it; read the place before anything is cited. Page numbers are printed ones unless "PDF" is said.

## 1. The answer in short

Unlike Snaith's, these works contain **new values for the tables**. In order of what we would take up:

| | Idea | Becomes | Sure? | First step | Size |
|---|---|---|---|---|---|
| 1 | **$\operatorname{SO}(n)$ beyond degree 29.** In the metastable range the group is the stable one plus a group of a stunted projective space, which Mahowald tabulated | up to 240 open cells for $n\leq31$, and more for every larger $n$ | theorem and a printed table; the odd primes by us | settle on which $n$ the entries A, B, C depend, transcribe the table twice | medium |
| 2 | **The root invariant.** It sends a stable class to another one, mostly of the next chromatic height: $2\mapsto\eta\mapsto\nu\mapsto\sigma\mapsto\sigma^2$ | an essay with a table of 16 values, and later a map from the stable stems to themselves | theorem | read Behrens's paper in full | medium |
| 3 | **One formula for the large cyclic groups of $\operatorname{Sp}(n)$** | a section on $v_1$-periodic groups, and a test on our tables | theorem; the comparison by us | decide where it stands: the page of $\operatorname{Sp}(n)$ or an essay | small to medium |
| 4 | **More for the Kervaire essay**: where the classes are born, and what survives when $\theta_j$ does not | two paragraphs and a small table in `kervaire-invariant-one` and `from-unstable-to-stable` | theorem, one part a statement without proof | look up Crabb–Knapp for the Whitehead products | small |
| 5 | **Picard groups**: the invertible objects of a localized stable world, with exotic ones | a section in `the-chromatic-picture` | theorem | read Hopkins–Mahowald–Sadofsky at the places named | small |
| 6 | **The Hurewicz image of $tmf$, stated in full** | lower bounds in infinitely many stems, and a published proof for the family of $\bar\kappa$ | theorem | compute the list of stems from the homotopy of $tmf$ | medium |
| 7 | **Eilenberg–MacLane spectra are Thom spectra** over $\Omega^2S^3$ | a paragraph or a note | theorem | check the statement at odd primes | very small |
| 8 | **Tests for our programs**: Ext of $\mathbb{RP}^\infty$ up to line 2 in all stems; unstable Adams $E_2$-terms to stem 51 | tests | theorem; printed tables | see which program takes a module other than the sphere | small to medium |
| 9 | **Unstable stems 33 to 40 in the metastable range** | new cells | printed table, partly doubtful | see §2.9 before anything is entered | medium |

**Our recommendation: 1 and 2 first, then 3 and 4.** Idea 1 fills the most open cells of any source we have met in this series. Idea 2 is the largest gap: the invariant bears Mahowald's name, and the atlas nowhere explains it.

**Already corrected on the way.** The box on the bo-resolution quoted a vanishing line that Mahowald replaced in an addendum of 1984. The box now cites the addendum; its statements on the stable stems stay
(`docs/VERIFICATION.md`, log of 2026-12-26).

## 2. The ideas in detail

### 2.1 $\operatorname{SO}(n)$ beyond degree 29 (theorem, table, and a step of ours)

**The idea.** For $n\geq13$ and $q<2(n-1)$,
$$\pi_q(\operatorname{SO}(n))\cong\pi_q(\operatorname{SO})\oplus\pi_{q+1}(V_{2n,n}),$$
and the Stiefel manifold can be replaced by the stunted projective space $P_n=\mathbb{RP}^\infty/\mathbb{RP}^{n-1}$. Mahowald's memoir tabulates the 2-primary part of $\pi_{n+k}(P_n)$ for $0\leq k\leq29$.

**Where.** *On the metastable homotopy of $O(n)$*, Proc. AMS 19 (1968), Theorem 2, p. 639 (read); it is a theorem of Barratt and Mahowald of 1964. The page prints $\pi_{q-1}(V_{2n,n})$; the exact sequence of
$O(n)\to O(2n)\to V_{2n,n}$ gives $q+1$, and so does the comparison below. The table is Table 4.1 of *The metastable homotopy of $S^n$*, pp. 6–7 (read).

**Checked (helper's program, run again by the main session).** For $13\leq n\leq27$ and $q\leq29$, 131 cells of the atlas can be compared at the prime 2. All 131 agree; 7 more were left out because the table has a letter there instead of a group.

**In the atlas.** The table for $\operatorname{SO}(n)$ ends at degree 29. For $n\leq31$ the theorem reaches 240 cells beyond it (those with a letter in the table included), and for every larger $n$ the 30 degrees from $n-1$ to $n+28$.

**At odd primes (ours).** For $q<2(n-1)$ and $n$ odd, $\pi_q(\operatorname{SO}(n))$ is the stable group, by Harris's comparison with $\operatorname{Sp}(\tfrac{n-1}2)$. For $n$ even there is one more summand, the odd part of the stable stem
$\pi^s_{q-n+1}$, from the splitting off of $S^{n-1}$. With it the values would be integral.

**Limits.** The letters A, B, C in the table stand for groups that depend on more than $n$ modulo 16 and need Proposition 4.1 there. The memoir says that not all extensions are settled. Its row $k$ goes beyond our comparison from $k=15$ on: the 131 cells use
the rows 1 to 14 only. Several entries of the table are wrong (errata `mahowald_1967_table_4_1_*`), so what the atlas has from it rests on a computation of our own, and the table confirms it: [`stunted-projective-groups.md`](../proofs/stunted-projective-groups.md).

### 2.2 The root invariant (theorem)

**The idea.** By Lin's theorem the sphere $S^{-1}$ is, at 2, the limit of the stunted projective spectra $P_{-N}$. So a class $\alpha\in\pi_t(S)$ is seen first on some cell of dimension $-N$, and what is seen there is a new class $R(\alpha)$ in stem
$t+N-1$, up to some indeterminacy. It tends to raise the chromatic height by one.

| $\alpha$ | $R(\alpha)$ | $\alpha$ | $R(\alpha)$ |
|---|---|---|---|
| $\eta$ | $\nu$ | $8\sigma$ | $\eta^2\eta_4$ |
| $\eta^2$ | $\nu^2$ | $\eta\sigma$ | $\nu^*$ |
| $\eta^3$ | $\nu^3$ | $\eta^2\sigma$ | $\nu\nu^*$ |
| $\nu$ | $\sigma$ | $\bar\alpha_5$ | $\nu\bar\kappa$ |
| $2\nu$ | $\eta\sigma$ | $\bar\alpha_5\eta$ | $\kappa^2=\varepsilon\bar\kappa$ |
| $\sigma$ | $\sigma^2$ | $\bar\alpha_5\eta^2$ | $\eta\bar q$ |
| $2\sigma$ | $\eta_4$ | $\bar\alpha_{6/2}$ | $\nu^2\bar\kappa$ |
| $4\sigma$ | $\eta\eta_4$ | $\bar\alpha_6$ | $\bar q$ |

The powers of 2 go to the edge of the Adams spectral sequence: $R(2^i)$ is known for every $i$. At odd primes $R(p^i)=\alpha_i$, and for $p\geq5$ $R(\alpha_i)=\beta_i$.

**Where.** The definition is in the memoir of 1967, Definition II.4.4, PDF p. 24 (helper). The table is Theorem 11.1 of Behrens, *Some root invariants at the prime 2*, Geom. Topol. Monogr. 10 (2007), p. 30, arXiv math/0507183 (read); the powers of 2 are there on
p. 23 and the odd primes on p. 10 (read), after Mahowald–Ravenel, Johnson and Sadofsky. That the invariant of a $v_n$-periodic class is $v_n$-torsion is Mahowald–Shick, *Bull. London Math. Soc.* 20 (1988), Theorem 1.4 (helper).

**In the atlas.** No page explains it. It is used without a definition in a $C_2$-equivariant entry and in a correction, and two motivic versions are cited. An essay could join these: the $C_2$-equivariant stems compute the invariant.

**A check on the letters of the table (ours).** $\pi_{-1}(P_{-N})$ must contain an element of order 2, 4, 8, 16, 16, 16, 16, 32, 32, 64, 128, 256 for $N=1,\dots,12$, by the values $R(2^i)$. For $N\leq9$ this is the largest summand in Mahowald's table. For $N=10,\dots,15$ the entry in the table has a letter: there the large group
depends on more than $n$ modulo 16.

**Open.** Mahowald and Ravenel conjectured that $R(\theta_j)$ contains $\theta_{j+1}$ if both exist (*Toward a global understanding*, 1987, §8; helper). Whether it is known for $\theta_5$ was not looked up.

### 2.3 One formula for the large cyclic groups of $\operatorname{Sp}(n)$ (theorem; comparison ours)

**The idea.** Inverting $v_1$ leaves the periodic part of the 2-primary homotopy groups. For $\operatorname{Sp}(n)$ it is known completely, with period 8 in the degree. In degree $4k-2$ it is a cyclic group of order $2^{e(k,n)}$, for even $k$ with
$\lfloor\log_2(4n/3)\rfloor$ further summands $\mathbb{Z}/2$, and $e(k,n)$ is an explicit minimum of 2-adic valuations.

**Where.** Bendersky–Davis–Mahowald, *Pacific J. Math.* 170 (1995), Theorem 1.5, p. 321 (read), with formulas (1.3) and (1.4) on p. 320 (helper; our program uses them and reproduces the closed formulas of Proposition 5.1).

**Compared with the atlas (ours).** The cyclic group in degree $4k-2$, and what our table has at 2:

| | degrees with exactly this cyclic summand | orders |
|---|---|---|
| $\operatorname{Sp}(2)$ | 10, 14, 18, 22, 26 | 8, 16, 8, 32, 8 |
| $\operatorname{Sp}(3)$ | 14, 18 | 32, 16 |
| $\operatorname{Sp}(4)$ | 18, 22 | 128, 128 |
| $\operatorname{Sp}(5)$ | 22, 26 | 512, 128 |
| $\operatorname{Sp}(6)$ | 26, 30 | 1024, 4096 |

These are all the cells in degrees $4k-2\geq4n+2$ that the build of 2026-12-25 could compare; the newer groups after Lundell are not in it. In the lowest even case ($k$ even) the summands $\mathbb{Z}/2$ are not there yet. That is no contradiction: the periodic group is a summand
of some later group, not of each one.

**Limits.** The formula gives no single cell. It is a test and an explanation. The same paper bounds the 2-exponent of $\operatorname{Sp}(n)$ from below by 2, 5, 7, 12, 13, 16, 20 for $n=1,\dots,7$ (Corollary 5.4; helper).
The analogous formula for the spheres $S^{4i-1}$ fits 68 of our cells (helper).

### 2.4 More for the Kervaire essay (theorem; one table without proof)

- **Where the classes are born.** Goerss and Mahowald list the stable generators outside the image of J whose Hopf invariant lies in it: $\nu^2$ on $S^4$, $\sigma^2$ on $S^8$, $\nu^*$ on $S^{12}$, $\theta_4$ on $S^{23}$, $\theta_5$ on $S^{54}$, $\theta_6$, if it exists, on $S^{116}$, and
  $\eta_j$ on $S^{2^j-2}$. *The Kervaire invariant in homotopy theory* (talk, 2010), p. 9 (read; stated without proof). The entries for $\eta_3$, $\eta_4$ and $\nu^*$ agree with Toda's (helper).
- **What survives.** $h_2h_j^2$ is a permanent cycle for every $j\geq5$, although $h_j^2$ is not for $j\geq7$. Cohen–Jones–Mahowald, *Invent. Math.* 79 (1985), Theorem 4.12, p. 118 (read), first observed by Bruner.
- **A home for every $\theta_j$.** In $\pi_*(\Sigma^{-2}\mathbb{CP}^\infty)$ a class $\theta_j$ exists for all $j\geq1$. The same paper, Theorem 1.9, p. 101 (helper; used on p. 118, read). This fits the lift to $\mathbb{RP}^\infty$ that the essay now has after Snaith.
- **As a Whitehead product.** $h_j^2$ survives exactly if a certain product $[\iota_n,\beta_j]$ vanishes, $\beta_j$ in the image of J. A conjecture of 1967; the talk, p. 8, says that Crabb and Knapp proved it (helper; their paper was not read).

### 2.5 Picard groups (theorem)

**The idea.** A spectrum is invertible if another one smashes with it to the sphere. In the whole stable world only the spheres $S^n$ are. After localization there are more, some of them *exotic*: homology cannot tell them from the sphere.

| Height, prime | Picard group | exotic part | Where |
|---|---|---|---|
| 1, $p$ odd | $\mathbb{Z}_p\times\mathbb{Z}/(2p-2)$ | 0 | Hopkins–Mahowald–Sadofsky 1994, Proposition 2.7 (helper) |
| 1, $p=2$ | $\mathbb{Z}_2^\times\times\mathbb{Z}/4$ | not zero | the same, Theorem 3.3 (helper) |
| 2, $p>3$ | $\mathbb{Z}_p^2\times\mathbb{Z}/2(p^2-1)$ | 0 | Goerss–Henn–Mahowald–Rezk 2015, Theorem 2.11 (helper) |
| 2, $p=3$ | $\mathbb{Z}_3^2\times\mathbb{Z}/16\times(\mathbb{Z}/3)^2$ | $(\mathbb{Z}/3)^2$ | the same, Theorems 1.1 and 1.2, p. 2 of arXiv 1210.7033v3 (read) |

These are the $K(n)$-local groups. The case $n=p=2$ is later work by others and was not read.

**Beside it.** Brown–Comenetz duality sends $ko$ to $\Sigma^6ko$ and $tmf$, at 2 and 3, to $\Sigma^{23}tmf$, in the sense of Mahowald–Rezk 1999, Corollary 9.3 (helper). One sentence each on the pages of the two spectra.

### 2.6 The Hurewicz image of $tmf$, stated in full (theorem)

**The idea.** At 2, the classes of $\pi_*tmf$ that come from the sphere are known exactly: everything in degrees up to 3, the classes $c_4^i\eta$ and $c_4^i\eta^2$, and everything killed by a power of $c_4$ outside the degrees $24k+3$.

**Where.** Behrens–Mahowald–Quigley, *The 2-primary Hurewicz image of tmf*, Theorem 1.2, p. 4 (read).

**In the atlas.** We cite the paper for a figure and in the history. With the 192-periodicity of $\pi_*tmf$ the theorem bounds the stable stems from below in infinitely many degrees. It would also support the entry on the family of $\bar\kappa$ of order 8, which
rests on a sketch of 1998; that $\Delta^{8j}\bar\kappa$ has order 8 in $\pi_*tmf$ needs its own source.

### 2.7 Eilenberg–MacLane spectra are Thom spectra (theorem)

The spectrum $H\mathbb{F}_2$ is the Thom spectrum of a double loop map $\Omega^2S^3\to BO$, and $H\mathbb{Z}$ at 2 that of its restriction to the fibre of $\Omega^2S^3\to S^1$. *Ring spectra which are Thom complexes*, Duke Math. J. 46 (1979), §2.6 and Proposition 2.8, pp. 552–553 (helper).
So ordinary homology is built from the double loop space of a sphere. There are $C_2$-equivariant and motivic questions of the same kind; a note could compare them.

### 2.8 Tests for our programs

- Ext of $H^*(\mathbb{RP}^\infty)$ in filtrations 0, 1 and 2 for all stems, with differentials: Cohen–Lin–Mahowald, *Pacific J. Math.* 134 (1988), Theorems 1.1 to 1.3, p. 28 (helper).
- The unstable Adams $E_2$-terms of all spheres through stem 51: Curtis–Goerss–Mahowald–Milgram 1987, Appendix B (helper). The atlas has no unstable Ext table.
- $E_\infty$ of the sphere above a line of slope $3/10$ is only the image of J and its relatives: Davis–Mahowald, *Topology* 28 (1989), Corollary 1.3. A helper compared it with our data in the stems 30 to 95; it holds.

### 2.9 Unstable stems 33 to 40 in the metastable range (table, partly doubtful)

Table 4.2 of the memoir gives $\pi_{n+k}(S^n)$ at 2 for $23\leq k\leq40$ and $n\geq12$. In the stems 23 to 28 all 87 cells we can compare agree (helper's program, run again). Beyond stem 32 the atlas has few groups. But the same authors' stable stems of 1967 are wrong in the stems 33, 34, 37, 38, 40 and 41
(our correction `mahowald_tangora_1967_table_1_1_2`), and this table uses the stable stems of its time. Only the summand $\pi_{k+1}(P_n)$ could be taken from it, with the stable part from today's tables.

Compared on 2026-12-27 with our 2-primary groups in the stems 33 to 40, $n\geq12$ (table read on the page images, the summands $\pi_{k+1}(P_n)$ from Table 4.1). Of the 147 cells of `unstable_groups_stems_33_50`, `unstable_compared_groups_stems_34_49` and `unstable_last_page_groups_stems_36_45` 69 agree: 12, 14, 15, 11, 1, 2, 14 and 0 in the stems 33 to 40. In 7 the order agrees and the group does not, in 53 the order differs, and in 18 the table has no entry, or it or Table 4.1 has a blank or a letter. Of `near_stable_groups_stems_35_87` the 2-primary parts of 6 cells agree and 3 differ, all in stem 38. The orders in the cells $(20,35)$ and $(16,36)$ of `exact_orders_stems_34_50` agree too. `/new-results/` does not count the cells that agree. All of these are cited since 2026-12-29, after a second reading, and the stem 38 is entered as a correction. So are the groups of row 36 in the columns 14 and 15, which are too large.

### 2.10 What the memoir says about our groups near the stable range (stems 35 to 89)

**The memoir states most of them.** Tables 4.3 and 4.4 (pp. 10–11) give $\pi_{2n+k}(S^n)$ at 2 for $n\geq40$: in general $\pi^s_{n+k}\oplus\pi_{n+k+1}(P_n)$, where the second summand stands in Table 4.1 (row $k+1$, column $n$ mod 16). Table 4.3 is for stems $s=n+k$ with $s-i$ not a power of 2, where $i$ is the residue of $s$ mod 16 from $-1$ to $14$. Table 4.4 is for $s=2^j+i$: there one stable class (near $h_1h_j$, $h_1^2h_j$, $h_2^2h_j$) is taken out of $\pi^s_s$, or its image $I_n$ out of $\pi_{s+1}(P_n)$, or both. The stable stems to 89 were not known in 1967. So the memoir determines these groups once today's stable stems are put in; it does not print them. It prints the groups only in Table 4.2, to stem 40.

The six items with our groups (`near_stable_groups_stems_35_87` and the five `metastable_groups_*`) have 463 cells. In 423 of them $n\geq40$ (or more) and $k=s-n$ is inside the range that the two tables draw:

| Cells | Compared with the memoir |
|---|---|
| 380 | the same group |
| 17 | Table 4.1 has one of its letters $A$, $B$ there; what is printed beside it agrees, the letter was not evaluated |
| 23 | the same order, another group |
| 3 | another order |

Of the other 40 cells ($n<40$, or $k$ beyond the printed range), 9 are printed in Table 4.2.

**The three orders.**

- $\pi_{145}(S^{66})$ (stem 79): Table 4.1 prints $(\mathbb{Z}/2)^2$ at $k=14$, $n\equiv2$; we have $(\mathbb{Z}/2)^3$. This is our correction `mahowald_1967_table_4_1_extensions` (c).
- $\pi_{126}(S^{62})$ (stem 64): Table 4.4 (row $i=0$, from $k=2$) takes $h_1h_6$ out of $\pi^s_{64}$. We keep it: $\eta_6$ comes from $S^{62}$. So the table's range is one place too long here, or we are wrong.
- $\pi_{124}(S^{58})$ (stem 66): row $i=2$ (from $k=8$) takes a class out of $\pi^s_{66}$ (printed $h_1^2h_j$, which lies in stem 65; $h_1^3h_j$ must be meant). Our groups keep all of $\pi^s_{66}$ on $S^{58}$, not on $S^{57}$.

The first is settled. The other two are places where the boundary of a range decides, and where our groups rest on Baer's data; neither is a correction yet.

**The 23 other groups.**

- 9 are places where we have corrected Table 4.1 or differ in an extension that is already recorded: $k=11$, $n\equiv12$; $k=14$, $n\equiv10$; $k=15$, $n\equiv5,13$ (mod 16).
- 9 are stem 62, $n=55$ to $63$: the memoir's sum $\pi^s_{62}\oplus\pi_{63}(P_n)$ against a non-split extension. It comes from $\theta_5$, with $2\theta_5\neq0$ on these spheres.
- 3 are $\pi_{123}(S^{58})$, $\pi_{124}(S^{59})$ and $\pi_{124}(S^{55})$ (stems 65 and 69), where one larger cyclic summand of ours stands for two or three of the formula after its quotient.
- **2 are new: $\pi_{94}(S^{40})$ and $\pi_{158}(S^{72})$.** Table 4.1 prints $\mathbb{Z}/32\oplus\mathbb{Z}/16\oplus(\mathbb{Z}/2)^2$ at $k=15$, $n\equiv8$; our groups have $\mathbb{Z}/64\oplus\mathbb{Z}/8$ in place of $\mathbb{Z}/32\oplus\mathbb{Z}/16$. The argument of `proofs/stunted-projective-groups.md`, step 5, gives for $n\equiv8$ an extension group $\mathbb{Z}/8\oplus\mathbb{Z}/64$ in $K$-theory, of the right order $2^9$. That the $e$-invariant maps the image of J part onto it is not proved here. This is a candidate for a correction; it has had no second reader.

**What this means for the items.** For 380 cells our part is to put in later stable stems and, in stems 62 to 66, to settle extensions; the splitting itself is in the memoir, stated without detailed proof. The items' statements and the page on new results should say so.

Read on rendered pages of a scan; a second instance, without our groups, read the captions, the ranges of Tables 4.3 and 4.4 and the disputed entries of Table 4.1 again. The ends of the ranges in Tables 4.3 and 4.4 are vertical lines between column labels, so the last $k$ of a range can be off by one. Chapter V, where the propositions behind the two tables stand, was not read.

## 3. Other candidates

| Candidate | Where | Sure? | Note |
|---|---|---|---|
| Sphere of origin and Adams filtration of the image of J in one formula | Davis–Mahowald 1989, Theorem 1.1 (helper) | theorem | a clearer source than the corrected Theorem 8.4 of 1982 |
| Homotopy of $TMF_0(3)$, period 48 | Mahowald–Rezk 2009, Proposition 4.1 (helper) | theorem | a row for a spectrum page |
| $\pi_*L_2V(1)$ at 3, all generators, period 144 | Goerss–Henn–Mahowald 2004, introduction (helper) | theorem | could be a generated table |
| A relation false in Ext but true in homotopy forces the first differential on $e_0$ | Mahowald 1968, Theorem 3.1 (helper) | theorem | an example for `reading-an-ext-chart` |
| $\mathbb{RP}^{2^e-1}$ immerses in $\mathbb{R}^{2^{e+1}-e-7}$ for $e\geq7$ | Davis–Dula–González–Mahowald 2008, Theorem 1.1 (helper) | theorem | geometry for `vector-bundles` |
| Unstable $v_1$-periodic groups of odd spheres as J-homology of stunted projective spaces | Mahowald 1982, §7, with the correction of 1984 (helper) | theorem | a map between two theories |
| A theorem of 1982 that $\mathcal{A}/\!/\mathcal{A}(2)$ is not the cohomology of a spectrum was wrong; $tmf$ is one | *Remembering Mark Mahowald*, p. 5 (helper) | recollection | the cause was a wrong published stem: a story for `history`, and for why we list corrections |

## 4. What was read, and what is missing

Five helpers read 49 texts; what each work got is in the bibliography. The main session read the places marked "read" and checked no long proof.

**The most useful works we do not have:**

- Mahowald–Ravenel, *The root invariant in homotopy theory* (Topology 32, 1993): for idea 2.
- Bendersky–Davis–Mahowald on $\operatorname{Sp}(2)$ and $\operatorname{Sp}(3)$, and Davis–Mahowald on $G_2$ and $F_4$ (1990 to 1992): the same as idea 3 for the exceptional groups.
- Barratt–Mahowald, *The metastable homotopy of $O(n)$* (Bull. AMS 70, 1964): the original of idea 1.
- Davis–Mahowald, *The SO(n)-of-origin* (1989), and Lin–Mahowald on Minami's theorem (1998).

No text refused processing by language models.
