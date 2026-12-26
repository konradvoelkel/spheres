# Ideas for the atlas from the works of Hirosi Toda

> 2026-12-26. The fifth of the ten mathematicians Konrad asked for, after [`snaith-ideas.md`](snaith-ideas.md), [`mahowald-ideas.md`](mahowald-ideas.md), [`adams-ideas.md`](adams-ideas.md) and [`sullivan-ideas.md`](sullivan-ideas.md). **Built on 2026-12-26 (Konrad): all eight; idea 1 in the stems 1 to 7 only.** The list of works, with what was obtained and read, is
> [`toda-bibliography.md`](toda-bibliography.md).

No author is used more in the atlas: the unstable tables to stem 19 with their generators, stem 20, the 3-primary tables, and the groups $SU(3)$, $SU(4)$, $Sp(n)$ come from Toda and Mimura–Toda. So this reading looked for what lies beside the values.

How sure each statement is: **theorem** (proved, with the place), **stated** (claimed at the place, proof elsewhere or not given), **ours** (an argument or computation of this note, refereed by nobody). "Read" means that the main session saw the statement at the place named, not that it checked the proof.
"Helper" means that only a cheaper model read it; read the place before anything is cited. "Not in the atlas" rests on searches of the data and the essays.

Short names: **CM** = *Composition methods in homotopy groups of spheres* (1962); **II, III, IV** = *p-primary components of homotopy groups* (1958, 1958, 1959).

## 1. The answer in short

No new value for a homotopy group of a sphere. The gain is the structure between the values: how the generators multiply, where the boundary map of the EHP sequence sends them, and which brackets they fill.

| | Idea | Becomes | Sure? | First step | Size |
|---|---|---|---|---|---|
| 1 | **The third map of the EHP sequence**: we show $E$ and $H$ of each generator, but not $\Delta$; with it the unstable compositions | data beside the element tables, a test of exactness | theorem | the values of $\Delta$ in stems 1 to 7 | large, in steps |
| 2 | **Brackets and products at every odd prime**: $\langle\alpha_s,p,\alpha_t\rangle=\alpha_{s+t}$ and its relatives | relations in the data, a table in `odd-primes`, a test | theorem | settle how a relation for all $p$ is recorded | medium |
| 3 | **Three additions on Toda brackets**: the first one (1952), $\langle r,\alpha,r\rangle$ for odd $r$, ten brackets that give $\zeta$ | sections in `toda-brackets`, a sentence in `history` | theorem | none | small |
| 4 | **Three errors and six misprints** in Toda's papers | entries on the corrections page | shown by our tables, by a later paper or by degrees | none | small |
| 5 | **Names for the generators of $\pi_i$ of $SU(3)$, $SU(4)$, $Sp(2)$**, $i\le23$ | the first element tables for Lie groups | theorem | read the subscripts on sharper images | medium |
| 6 | **Modulo 3 the stable stems do not multiply associatively**, and $\alpha_1$ measures the failure | a section in `odd-primes` | theorem | none | small |
| 7 | **Relations are born too**: $\beta_1^3\beta_2=0$ holds from $S^{15}$ on | a table in `from-unstable-to-stable` or `odd-primes` | theorem, stated | read the pages in the 2003 paper | small |
| 8 | **Triple Whitehead products** $[\iota_{2n},[\iota_{2n},\iota_{2n}]]$ and the Hopf invariant at 3 | a section in `hopf-fibrations` | theorem | read Liulevicius's memoir | small |

Open: $\Delta$ and the composites from stem 8 on (*Composition methods*, chapters VI to XII).

## 2. The ideas in detail

### 2.1 The map Δ and the unstable compositions (theorem)

CM, Proposition 4.2 (p. 35; helper), is the exact sequence at the prime 2
$$\cdots\to\pi_i(S^n)\xrightarrow{E}\pi_{i+1}(S^{n+1})\xrightarrow{H}\pi_{i+1}(S^{2n+1})\xrightarrow{\Delta}\pi_{i-1}(S^n)\to\cdots$$
The atlas records $E$ and $H$ on the generators (84 values of $H$). It has no place for $\Delta$, and its relations are stable or motivic only.

A hand count (helper, to about 10%) finds 283 relations in the numbered statements of chapters V to XII:

| | compositions | brackets | $\Delta$ | $H$ | suspensions |
|---|---|---|---|---|---|
| number | 91 | 62 | 61 | 51 | 18 |

Examples, all with the helper: $\Delta(\iota_9)=\pm(2\nu_4-E\nu')$ (5.8); $\Delta(\iota_{11})=\nu_5\circ\eta_8$ (5.10); $\Delta(\iota_{17})=\pm(2\sigma_8-E\sigma')$ (5.16); $\Delta(\iota_{19})=\sigma_9\circ\eta_{16}+\bar\nu_9+\varepsilon_9$ (7.1); $\eta_9\circ\sigma_{10}=\bar\nu_9+\varepsilon_9$ (Lemma 6.4).

**Why it is worth it.** With all three maps the sequence can be tested: at every place the image of one map is the kernel of the next. No other check of the unstable tables is as strong. A reader sees why an element dies or is born on a sphere.
**Difficulties.** Some values hold up to sign or up to an odd factor that the book leaves open. $\Delta$ is given on generators, and on the other elements only through compositions. So the format has to allow "known up to sign", and the test has to say which places it could not decide.

### 2.2 Products and brackets at every odd prime (theorem)

IV, pp. 322–325. Let $p$ be odd, $\alpha_t$ in stem $2t(p-1)-1$. Read on the page:

- **Proposition 4.16**, p. 322: $\{\alpha_s,p\iota,\alpha_t\}=\alpha_{s+t}$ for $s+t\le p^2$. One pair is excepted, $\{s,t\}=\{1,(p-1)p-1\}$, where the bracket is a coset of the group generated by $\alpha_1\beta_1^{p-1}$.
- **Proposition 4.17**, p. 323: $\alpha_t\alpha_s=0$ for $s+t\le p^2$. If also $s+t<p^2$ and $p\nmid s+t$, then $\{\alpha_t,\alpha_s,p\iota\}=\frac{t}{s+t}\alpha_{s+t}$ modulo multiples of $p$. If $s+t=rp$ with $r<p$, the value is $\frac tr\alpha'_{rp}$, where $p\alpha'_{rp}=\alpha_{rp}$.

With the helper only: $\alpha_t\beta_s=0$ for $2\le t<p^2$, $1\le s<p$ (Proposition 4.18, p. 325).

The fraction $t/(s+t)$ is a good thing to show: the product is zero, and the bracket still remembers both indices. The smallest case: at $p=3$, $\alpha_1^2=0$ in stem 6 and $\langle\alpha_1,3,\alpha_1\rangle=\alpha_2$ in stem 7. The signs of brackets in IV differ from those in the book (helper), so one convention has to be fixed first.

### 2.3 Three additions on Toda brackets

- **The first one.** *Generalized Whitehead products and homotopy groups of spheres*, received in September 1952, p. 70 (read): (5.5) and (5.6) define $\{\alpha,\beta,\gamma\}$ by gluing two null homotopies and show what it depends on. The next line, Theorem (5.7), is $\{2,\alpha,2\}=\alpha\eta$ modulo 2 for $2\alpha=0$. It is the earliest place in the papers we read; `history` names only the book of 1962.
- **Odd $r$** (IV, Corollary 4.5, p. 305; read): if $r$ is odd and $r\alpha=0$, then $\{r\iota,\alpha,r\iota\}=r\pi_*$, the zero coset. The proof is two lines: by symmetry the bracket is its own negative, and $r$ is odd. Beside $\langle2,\eta,2\rangle=\eta^2$ this shows what is special about 2.
- **Ten brackets that give $\zeta$** (CM, Lemma 9.1, p. 91; read): $\langle\sigma,\eta^3,2\rangle$, $\langle\eta\varepsilon,\eta,2\rangle$, $\langle\varepsilon,\eta^2,2\rangle$, $\langle\eta,\eta\varepsilon,2\rangle$, $\langle\eta^2,\varepsilon,2\rangle$ and the five read backwards are all $\zeta$ modulo $2\pi_{11}$. The atlas has one bracket for $\zeta$.

Also (helper): the stable Jacobi identity for brackets, IV, Theorem 4.4, p. 304, and CM (3.9), p. 33. The essay has the symmetry but not the Jacobi identity.

### 2.4 Errors and misprints (all places read)

**Errors.**

1. *On unstable homotopy of spheres and classical groups* (1960), Corollary, p. 1105: the $p$-primary part of $\pi_{4n+2}(SO(j'))$ is not zero for $4n+2\ge j'\ge4l+4$, where $n=k(p-1)/2+l$. For $p=3$, $k=1$, $l=0$ this says that $\pi_6(SO(5))$ and $\pi_6(SO(6))$ have elements of order 3. Both groups are zero, since $SO(5)$ and $SO(6)$ are covered by $Sp(2)$ and $SU(4)$. The likely cause (ours): the proof goes through an isomorphism for $SO(4n+2)$ quoted from Kervaire, which we have not read. Our reference entry repeats the claim without its range and needs a remark.
2. *On Jacobi identity for Whitehead products* (Nakaoka–Toda, 1954), Remark i), p. 12: it may be proved that $[\iota_6,[\iota_6,\iota_6]]=0$. Toda's paper II, Corollary 2.13, p. 156, says the opposite: this product is not zero.
3. *Some relations in homotopy groups of spheres* (1952), table on p. 78: $E\colon\pi_n(S^r)\to\pi_{n+1}(S^{r+1})$ is not an isomorphism for $(n,r)=(8k+3,4k+1)$. For $k=1$ it is one: $\pi_{11}(S^5)$ and $\pi_{12}(S^6)$ are both $\mathbb{Z}/2$, generated by $\nu_5^2$ and $\nu_6^2$. The cases $k\ge2$ are not checked.

**Misprints**, each certain because the degrees do not fit otherwise.

| Place | Printed | Should be |
|---|---|---|
| CM, Prop. 5.1, p. 39 | $\Delta(\iota_5)=\pm2\eta_3$ | $\pm2\eta_2$ |
| CM, Lemma 5.14, p. 49 | $2E\sigma_8=E^2\sigma''$ | $E^2\sigma'$ |
| CM, Lemma 12.10, p. 143 | $\varepsilon_n\circ\varepsilon_{n+3}$ | $\varepsilon_n\circ\varepsilon_{n+8}$ |
| CM, Prop. 12.20 i), p. 161 | $\rho_n\circ\eta_{n+16}$ | $\rho_n\circ\eta_{n+15}$ |
| Mimura–Toda 1963, (16.16), p. 56 | 3-part of $G_{20}$ generated by $\beta_1\circ\beta_2$ | $\beta_1\circ\beta_1$ |
| Mimura–Toda, *Topology of Lie groups*, Cor. 6.3, p. 420 | $H^*(BG_2;\mathbb{Z}/2)=\mathbb{Z}/2[y_4,y_6,y_{10}]$ | $[y_4,y_6,y_7]$, as the same sentence defines $y_7$ |

A seventh is with the helper only: the 2003 paper, (6.4.1), p. 72, prints $3+69$ for $3+79$.

### 2.5 Generators for three Lie groups (theorem)

Mimura–Toda, *Homotopy groups of SU(3), SU(4) and Sp(2)* (1964). Theorem 4.1, p. 232 (read), names generators of the 2-primary part of $\pi_i(SU(3))$ for $i\le23$: for instance $[2\iota_5]$ for $i=5$, $i_*\nu'$ for $i=6$, $[2\iota_5]\circ\nu_5$ for $i=8$. Here $[\alpha]$ lifts $\alpha\in\pi_i(S^5)$ along $SU(3)\to S^5$, and $i_*$ comes from $S^3$. Theorems 5.1 (p. 238) and 6.1 (p. 245) do the same for $Sp(2)$ and $SU(4)$, with relations that decide the extensions (helper).

The atlas has the groups but no named generator for any Lie group. The tables can be tested: orders against the groups, and the exact sequence of the fibration with the boundary map $\Delta(E\alpha)=\eta_3\circ\alpha$ for $SU(3)$ and $\pm\nu'\circ\alpha$ for $Sp(2)$ (Lemma 3.1, p. 224; helper). Proposition 3.2 (pp. 226–227) lists 66 values of these maps (helper). The subscripts are small in the scan and have to be read at a higher resolution.

### 2.6 Homotopy modulo 3 (theorem)

*Extended p-th powers of complexes and applications to homotopy theory* (1968), Theorem 6, p. 202 (read). Let $q>1$ be odd and $M_q$ the Moore space. The product on $\pi_*(M_q)$ is associative if $3\nmid q$ or $9\mid q$. If $3\mid q$ and $9\nmid q$, then
$$x(yz)-(xy)z=\pm\alpha_1\,(\delta x)(\delta y)(\delta z),$$
where $\delta$ is the Bockstein map. Toda adds that $\pi_*(M_3)$ is in fact not associative, since $\alpha_1\beta_1^2\beta_2\ne0$. That product lies in stem 49, inside our 3-primary tables.

This continues what `odd-primes` tells about 3: the first element of the 3-primary stems is the obstruction. The same paper, p. 201 (helper), gives explicit nilpotence exponents: $\beta_1^{p^2+1}=0$; $\beta_s^{2p+1}=0$ for $p\ge5$ and $2\le s<p$; $\beta_2^{10}=0$ at 3. At $p=3$ the true answer $\beta_1^6=0$ is better.

### 2.7 Births of relations (theorem, stated; helper)

*Unstable 3-primary homotopy groups of spheres* (2003), p. 3: $\beta_1^3\beta_2=0$ holds first on $S^{15}$, and $\beta_1^2\varepsilon'=0$ first on $S^9$. *An important relation* (1967), p. 842, lists for every odd $p$ the sphere on which each new generator is born, with the proof deferred. An unpublished typescript of 2006 has a similar list that disagrees in one place: $\alpha_1\beta_1^r\beta_s$ is born on $S^3$ in 1967 and on $S^{2p-1}$ in 2006. At $p=3$ our tables of generators agree with 1967, in this place and in all others (`tests/test_three_primary_births.py`).

### 2.8 Triple Whitehead products and the Hopf invariant at an odd prime

II, p. 156 (read): $H_p$ is zero on $\pi_{2p^2}(S^{2p+1})$ (Corollary 2.12), and if $[\iota_{2t},[\iota_{2t},\iota_{2t}]]=0$, then the same product for $2pt$ is not zero (Corollary 2.13; for $p=3$). So Toda had part of the theorem on Hopf invariant one at odd primes in 1958. The full theorem is Liulevicius's and Shimada–Yamanoshita's; his memoir is still unread, and the section in `hopf-fibrations` cites his announcement of 1960 as one without proofs.

## 3. Smaller finds

- **Built already:** the effect of a map of degree $k$ on $\nu_4$ is Corollary (4.4) of *Some relations* (1952), p. 77 (read). Our essay had it as our own calculation; the credit is corrected.
- *On the double suspension $E^2$* (1956), p. 104 (helper): the bound for the exponent of $\pi_i(S^{2n+1})$ at $p$ was pointed out to Toda by James. `history` calls it Toda's bound.
- The table of 1952 leaves stem 6 open between $\mathbb{Z}/2$ and $(\mathbb{Z}/2)^2$ (helper). What was missing is the value of $\langle\eta,\nu,\eta\rangle$, which is $\nu^2$ (CM, Lemma 5.12, p. 47; helper).
- CM, Theorem 11.7, p. 121 (helper): the fibre of the iterated suspension is a stunted projective space in a range. This is the bridge from Toda's method to the picture in `mahowald-ideas.md`.
- Mimura–Toda 1970, Theorem 4.6, p. 335 (helper): a compact simple group $G$ is $p$-regular exactly for $p\ge\dim G/\operatorname{rank}G-1$. `exceptional-groups` has the table of primes but not this formula.

## 4. Questions the texts leave open

We have not looked up what became of these.

- Is $\beta_r\beta_s$ zero for $r,s\ge2$? (IV, p. 326; helper)
- How far does James periodicity hold for the fibres of $E^{2k}$ at odd primes? (*On iterated suspensions II*, p. 211; helper)
- Problems 7.1 and 7.2 of Mimura–Toda 1964, p. 249 (helper).

## 5. What was not read

The bibliography lists 66 works on topology, 61 from zbMATH and five more; 21 were obtained, the first two parts of *On iterated suspensions* counted as one. Missing are, among others, *Vector fields on spheres* (1961), *Order of the identity class of a suspension space* (1963), *Algebra of stable homotopy of $Z_p$-spaces* (1971), *On spectra realizing exterior parts of the Steenrod algebra* (1971) and *3-primary β-family in stable homotopy* (1975). They sit behind bot checks, paywalls or sites that do not allow automated access; by hand some of them should be free.
Within the texts obtained, large parts of *On iterated suspensions* I to III and of the 2003 paper, the proofs in CM from chapter VIII on, and most of the book on Lie groups were not read.
