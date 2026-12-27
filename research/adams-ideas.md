# Ideas for the atlas from the works of J. F. Adams

> 2026-12-26. The third of the ten mathematicians Konrad asked for, after [`snaith-ideas.md`](snaith-ideas.md) and [`mahowald-ideas.md`](mahowald-ideas.md). **Built on 2026-12-26 (Konrad): 1 to 5; 6 to 8 are undecided.** The list of works, with what was obtained and read, is
> [`adams-bibliography.md`](adams-bibliography.md).

John Frank Adams, 1930–1989, worked in Manchester and Cambridge. The atlas already rests on the theorem on Hopf invariant one, on the papers J(X) I, III and IV, and on the spectral sequence that has Adams's name. This note lists only what is not in the atlas yet.

How sure each statement is: **theorem** (proved, with the place), **stated** (claimed at the place, proof elsewhere or not given), **ours** (an argument or computation of this note, refereed by nobody). "Read" means that the main session saw the statement at the place named, not that it checked the proof.
"Helper" means that only a cheaper model read it; read the place before anything is cited.

## 1. The answer in short

These works bring few new values, but sharp statements with numbers in them: formulas, examples and bounds that can be shown to a reader and tested on our tables.

| | Idea | Becomes | Sure? | First step | Size |
|---|---|---|---|---|---|
| 1 | **Toda brackets in the image of J, with numbers**: one formula, ten examples | a section in `toda-brackets` and a test | theorem; one example misprinted | write the small program for the formula | small |
| 2 | **The edge of Ext**: the exact line above which the chart is empty, and the period 8 along it | a section in `reading-an-ext-chart`, a drawn line on our charts, a test | stated by Adams; tested by us for $s\leq90$ | find the published proof of 1966 or another source | small to medium |
| 3 | **Segal's conjecture for the group of order 2** | an explanation of our $C_2$ column of weight 0, a test, a chapter for the history | theorem (Lin); the comparison by us | read tom Dieck's splitting at a source | medium |
| 4 | **Three repairs in essays**: the factor 2, the credit for the numbers 24, 240, 504, and $e(\eta)=1/2$ by hand | sentences in `why-24`, `image-of-j`, `hopf-fibrations` | theorem | none | very small |
| 5 | **Two corrections**: an impossible bracket of 1966 and three impossible differentials of 1961 | two entries on the corrections page | ours, near certain | look whether later editions repair them | very small |
| 6 | **A space mixed from two groups**: $S^3\times S^7$ at 2 and $\operatorname{Sp}(2)$ at the other primes | an example in an essay on one prime at a time | theorem; the groups by us | decide in which essay | small |
| 7 | **The homotopy of $ku\wedge ku$** | a page of a new kind: cooperations | theorem; a table by a program | recompute the torsion | medium |
| 8 | **Vector fields on spheres** | an essay | theorem, but the paper is not to be had free | get the paper of 1962 | medium |

**Our recommendation: 1 to 5.** They are small, and each corrects or tests something we already show. Idea 8 is the best known theorem that the atlas lacks, but without the paper it would rest on second hand.

## 2. The ideas in detail

### 2.1 Toda brackets with numbers (theorem)

Let $j_r$ be the generator of the image of J in stem $r=4s-1$. Its real e-invariant is $1/24$, $-1/240$, $1/504$, $-1/480$, $1/264$ for $r=3,7,11,15,19$ (*On the groups J(X). IV*, Example 7.17, p. 45; read). For a bracket with a whole number in the middle, Theorem 11.1 (p. 53; read) gives
$$e\{h,q,f\}=-q\,e(f)\,e(h)\bmod 1 .$$
With the number at the end there is one more factor, a rational number $\delta$ (Theorems 11.4 and 11.5, pp. 54–55; read). Adams's examples, all read:

| Bracket | Value | Modulo |
|---|---|---|
| $\{j_3,24,j_3\}$ | $40j_7$ | |
| $\{j_3,24,10j_7\}$ | $21j_{11}$ | |
| $\{j_3,24,21j_{11}\}$ | $80j_{15}$ | $\eta\kappa$ |
| $\{j_7,240,j_7\}$ | $2j_{15}$ | $\eta\kappa$ |
| $\{j_7,j_3,24\}$ | $-j_{11}$ | $24j_{11}$ |
| $\{j_3,j_7,240\}$ | $7j_{11}$ | $24j_{11}$ |
| $\{j_{11},j_3,24\}$ | $-4j_{15}$ | $24j_{15}$, $\eta\kappa$ |
| $\{j_7,2j_7,120\}$ | $j_{15}$ | $120j_{15}$, $\eta\kappa$ |
| $\{j_3,j_{11},504\}$ | $-4j_{15}$ | $24j_{15}$, $\eta\kappa$ |

The tenth is in §2.5. A helper's program confirms the nine. The first one says at 2 that $\langle\nu,8,\nu\rangle$ is $8\sigma$ up to sign.

### 2.2 The edge of Ext (stated; tested by us)

In the Adams spectral sequence at 2, $\operatorname{Ext}^{s,t}=0$ for $s<t<f(s)$, with
$$f(4n)=12n-1,\quad f(4n+1)=12n+2,\quad f(4n+2)=12n+4,\quad f(4n+3)=12n+6,$$
and this is best possible (*Stable homotopy theory*, 1961 lectures, p. 61; read). In the chart: the edge rises by 4 lines in 8 stems, and that is the period of Bott. Near the edge the groups themselves have this period, and in wider strips the periods are $8\cdot2^k$ stems (pp. 61–62; read).

**Tested (helper, run again by the main session):** in our table over $\mathbb{C}$, without the $\tau$-torsion, the bound holds and is attained for every $s=1,\dots,90$. Adams guessed that the periodic region is $t<2f(s)$; the dimensions agree with that for $s\leq31$ (helper).

**Caution.** The proof in the lectures is for a weaker statement. The paper is *A periodicity theorem in homological algebra* (1966), which we do not have.

**A consequence** for `exponents`: the 2-primary elements of stem $r$ have order at most about $2^{r/2}$ (p. 69; helper).

### 2.3 Segal's conjecture for $\mathbb{Z}/2$ (theorem of Lin; comparison ours)

The stable cohomotopy of $\mathbb{RP}^\infty$ is zero in positive degrees, $\mathbb{Z}\oplus\mathbb{Z}_2$ in degree 0, and in negative degrees known by a duality: the functional dual of $\mathbb{RP}^\infty$ is $\mathbb{RP}^\infty$ again, with a 2-adic Moore spectrum added
(*Graeme Segal's Burnside ring conjecture*, Bull. AMS 6 (1982), pp. 202–204; read).

**In the atlas (ours).** Together with the splitting of tom Dieck (from general knowledge; to be read) it says for weight 0, at the prime 2 and for $n>0$:
$$\pi^{C_2}_{n,0}\cong\pi^s_n\oplus\pi^s_n\oplus\pi^s_n(\mathbb{RP}^\infty).$$
The last group stands in the first column of Mahowald's table of 1967, which we compare with our groups of $\operatorname{SO}(n)$:

| $n$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $\pi^s_n(\mathbb{RP}^\infty)$ | 2 | 2 | 8 | 2 | 0 | 2 | 16, 2 | $2^3$ | $2^4$ | 8, 2 | 8 | 0 | 0 |

With it the formula gives our $C_2$ values for $n=2,3$ and $n=7,\dots,13$; these we compared. The history essay names neither Segal's conjecture nor Lin nor Carlsson.

### 2.4 Three repairs (theorem)

- **The factor 2.** The essays say that real K-theory gains a factor 2. Exactly: in the stems $\equiv3$ modulo 8 the complex e-invariant is twice the real one, in the stems $\equiv7$ they are equal (J(X) IV, Proposition 7.14, p. 44; read). `why-24` is right for stem 3; the sentence in `image-of-j` speaks of all stems and needs a look.
- **The credit.** The number $w_n$ of `why-24` is Adams's $m(n)$ (J(X) IV, pp. 53–54; read; from J(X) II, §2). The essay cites a source of 2005.
- **$e(\eta)=1/2$** follows in two lines from the Chern character of $\mathbb{CP}^2$ (J(X) IV, Example 7.4, p. 41; helper).

### 2.5 Two corrections (ours)

- **J(X) IV, p. 55** (read): "$\{j_3,2j_3,12\}=0$ mod $12j_7$". By Corollary 11.6 on the next page the 3-primary e-invariant is $-12\cdot\frac24\cdot\frac16\cdot\frac1{12}=-\frac1{12}$, which is not zero modulo the indeterminacy. The value should be $8j_7$. The helper and the main session got this independently.
- **The lectures of 1961, p. 55** (read): $d_3(h_2h_4)$, $d_3(h_0h_2h_4)$ and $d_3(h_0^2h_2h_4)$ are listed as nonzero. They are zero: these classes detect $\nu^*$, $2\nu^*$ and $4\nu^*$ in the 2-primary part $\mathbb{Z}/8\oplus\mathbb{Z}/2$ of stem 18.

### 2.6 A mixed space (theorem; the group ours)

There is a finite complex $X$ that is $S^3\times S^7$ at 2 and $\operatorname{Sp}(2)$ at the other primes; it is an H-space and shows that finite H-spaces are not only products of $S^7$, $\mathbb{RP}^7$ and Lie groups. The method is Zabrodsky's; the first counterexample was Hilton and Roitberg's
(*Localisation and completion*, arXiv 1012.5020, pp. 5–6; read; that $X$ is an H-space: helper). Since $\pi_6(S^3\times S^7)=\mathbb{Z}/12$ and $\pi_6(\operatorname{Sp}(2))=0$, we get $\pi_6(X)=\mathbb{Z}/4$. The atlas has both groups in many degrees, so a reader could mix the whole table.

### 2.7 The homotopy of $ku\wedge ku$ (theorem)

Modulo torsion, $\pi_*(ku\wedge ku)$ is the ring of polynomials $f(u,v)$ over $\mathbb{Q}$ with two integrality conditions, and at 2 it has the basis of all
$$\frac{u^i(v-u)(v-3u)\cdots(v-(2n-1)u)}{2^{\,n+\min(\nu_2(n!),\,i)}}$$
(*Stable homotopy and generalised homology*, Theorem 17.5, p. 356, Proposition 17.6, p. 358; read; the closed form of the exponent: helper). The torsion has order 2 (Proposition 17.2; helper). A helper's program confirms the basis up to degree 24. The atlas has pages on $ko$, $ku$ and $tmf$, but no cooperations.

### 2.8 Smaller things (helper)

- Products and brackets of the classes $\mu_{8k+1}$; $\langle\mu_r,2,\mu_s\rangle$ has order 4 (J(X) IV, pp. 68–70).
- A short proof that $d_2(h_4)=h_0h_3^2$: $\sigma^2$ has to have order 2 (*On the structure and applications of the Steenrod algebra*, 1958, p. 184), for `reading-an-ext-chart`.
- For the history: Adams's check in 1973 that $\gamma_1\neq0$, when published claims contradicted each other (*Localisation and completion*, §7).
- An open question of 1985: how fast the cohomotopy of $BG$ converges, even for $\mathbb{Z}/2$ (Bourbaki exposé 645, Problem 9, p. 258). Whether it is settled was not looked up.

## 3. What gave nothing

*Modules over the Steenrod algebra* (with Margolis), *Atomic spaces and spectra* (with Kuhn), the exposé on Wall's work, and most of *Uniqueness of BSO* (with Priddy), of which only parts were read.

## 4. Most wanted

- *Vector fields on spheres*, Annals of Mathematics 75 (1962), for idea 8.
- *A periodicity theorem in homological algebra*, Proc. Cambridge Philos. Soc. 62 (1966), for idea 2.
- *On the groups J(X). II*, Topology 3 (1965), for idea 4 and for the groups $J(\mathbb{RP}^n)$.
- *Calculation of Lin's Ext groups* (with Lin, Davis, Mahowald), 1980, for idea 3 and for the essay on the root invariant.
