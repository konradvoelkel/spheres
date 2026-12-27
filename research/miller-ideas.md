# Ideas for the atlas from the works of Haynes Miller

> 2026-12-26. The seventh of the ten mathematicians Konrad asked for, after Snaith, Mahowald, Adams, Sullivan, Toda and F. Cohen. **Ideas 1 to 7 are built** (see `CHANGELOG.md`); 8 to 10 are open. The list of works, with what was obtained and read, is [`miller-bibliography.md`](miller-bibliography.md).

The atlas already uses Miller–Ravenel–Wilson (1977), the Bourbaki talk on the Kervaire invariant and the survey with Ravenel on Mahowald. This note looks for what lies beside them.

How sure each statement is: **theorem** (proved, with the place), **stated** (claimed at the place, proof elsewhere or not given), **ours** (an argument or computation of this note, refereed by nobody). "Read" means that the main session saw the statement at the place named, not that it checked the proof. "Helper" means that only a cheaper model read it; read the place before anything is cited.

Short names: **Relations** = *On relations between Adams spectral sequences* (1981); **Sullivan** = *The Sullivan conjecture on maps from classifying spaces* (1984); **Bernoulli** = *Universal Bernoulli numbers and the $S^1$-transfer* (1982); **Hopf map** = *Inverting the Hopf map*, with Andrews (author's version of October 2017); **Jones** = *On Jones's Kahn–Priddy theorem* (1990); **Seminar 1965** = notes of the MIT topology seminar, summer 1965, handwritten, a scan on Miller's page.

## 1. The answer in short

No new value for a homotopy group of a sphere. The gain is three errors in the literature (and two misprints, one of them found in Ravenel while building), two theorems that our own Ext tables confirm, and four subjects that are missing: vector fields, maps out of $\mathbb{RP}^\infty$, the circle transfer, stable splittings.

| | Idea | Becomes | Sure? | First step | Size |
|---|---|---|---|---|---|
| 1 | **Three wrong statements and a misprint** in printed papers, and two early witnesses of 1965 | entries on the corrections page | read; two of the arguments ours | none | small |
| 2 | **Vector fields and Whitehead squares**: how far $[\iota_{n-1},\iota_{n-1}]$ desuspends | a section with a table in `from-unstable-to-stable`, a test | theorem of Adams and James; printed in Ravenel's book, Theorems 1.5.15 and 1.5.16 | none | small |
| 3 | **Ext over ℂ after inverting $h_1$** | a paragraph and a formula in `eta-is-not-nilpotent`, a test | theorem; confirmed on our table | none | small |
| 4 | **Maps out of $\mathbb{RP}^\infty$ and $\mathbb{CP}^\infty$**: the Sullivan conjecture, Serre's conjecture, phantom maps | a section in `segals-conjecture` | theorem; one example ours | read Zabrodsky's paper | small to medium |
| 5 | **The root invariant at least doubles the stem**, a theorem and not a pattern | one sentence in `the-root-invariant`, a test | theorem (Jones) | none | very small |
| 6 | **Which elements come from the circle**: the $S^1$-transfer and the image of $J$ | a section in `image-of-j` | theorem | none | small |
| 7 | **Edges of the odd charts**: vanishing line, and the double suspension above a line | a paragraph in `odd-primes`, a line in the charts, a test | theorem; the first confirmed on our tables | none | small |
| 8 | **Classical groups split stably** | a section on $\operatorname{SU}(3)$ and $\operatorname{Sp}(2)$ | theorem | choose the page | small |
| 9 | **One classifying space of $S^3$ at each prime** | a paragraph beside the odd spheres that are loop spaces | theorem | read Rector's paper | small |
| 10 | **The hand-drawn charts of 1974**, primes 3 and 5 | a line in the history, perhaps a test | read by a helper, typed once | a second typing | medium |

**Our recommendation: 1 to 7.** Idea 8 is sound but says nothing directly about unstable groups. Ideas 9 and 10 can wait.

## 2. The ideas in detail

### 2.1 Corrections (read; arguments partly ours)

1. **Relations, Corollary 4.10 (p. 294), range too large.** For the mod $p$ Moore spectrum $V$, $p>2$, it gives $E_\infty=\mathbb{F}_p[q_1]\otimes E[h_{1,0}]$ for $t-s\leq(p^2-p-1)(s+1)$. For $p=3$ the class $b_{1,0}$ lies at $s=2$, stem $10\leq15$. It detects the image of $\beta_1$, which is not zero in $\pi_{10}(V)$,
   because $\beta_1$ is not divisible by 3. In filtration 2 the corollary has only $q_1^2$ and $q_1h_{1,0}$, in the stems 8 and 7. With $s-1$ in place of $s+1$ a helper found no exception for $p=3$, $s<24$. Theorem 4.11, the point of the section, is not affected.
2. **Relations, Lemma 6.7.** Not correct as stated; Andrews and Miller say so themselves and give a replacement (Hopf map, §9.3, p. 18). A published correction by the author.
3. **Dwyer–Miller–Wilkerson, *Homotopical uniqueness of classifying spaces* (1992), Theorem 1.8 (p. 31).** It counts the spaces with cohomology $\mathbb{F}_p[x_{24},x_{48}]$, $p>3$: one for $p\equiv1$, three for $p\equiv25$, two for $p\equiv13,17$ modulo 48, otherwise none. By Theorem 1.5 of the same page one has to count reflection groups in
   $\operatorname{GL}_2(\mathbb{C})$ with degrees 12 and 24 whose character field embeds in $\mathbb{Q}_p$. The monomial group $G(12,1,2)$ has these degrees and is defined over the 12th roots of unity. So there is one for $p=37$, where the theorem says none. For $p\equiv1$ modulo 48 there are at least two,
   $\mathbb{Z}/12\times\mathbb{Z}/24$ and $G(12,1,2)$, where the theorem says one. Our full count: five for $p\equiv1$ modulo 24, two for $p\equiv13$ modulo 24, otherwise none. The groups are $G(12,1,2)$, the tenth of Shephard and Todd, and, if the 24th roots of unity are there too, $\mathbb{Z}/12\times\mathbb{Z}/24$, $G(24,4,2)$ and the fifteenth.
   The degrees of the exceptional groups are from memory; read the table before entering the full count. We did not search for an erratum.
4. **Misprint.** *Stable splittings of Stiefel manifolds* (1985), p. 411: for $k=1$ the Thom space is printed as $\Sigma^{d-1}\mathbb{F}P^{n-1}/\mathbb{F}P^{n-2}$. It has to be $\Sigma^{d-1}\mathbb{F}P^{n-1}/\mathbb{F}P^{n-q-1}$: the bundle is $n-q$ copies of a line bundle over $\mathbb{F}P^{q-1}$.
5. **Two witnesses for entries we have** (Seminar 1965). Page 44 of the scan says that Adams's $d_3(h_0^ih_2h_4)=h_0^ih_2d_0$ is incorrect: an early source for `adams_1964_lectures_d3_h2h4`. Pages 46 and 47 give the 2-primary 23-stem as $(\mathbb{Z}/2)^2\oplus\mathbb{Z}/4\oplus\mathbb{Z}/16$.
   The order 256 is right, the group is not ($\mathbb{Z}/16\oplus\mathbb{Z}/8\oplus\mathbb{Z}/2$); May's announcement of the same year has order 512 (`may_1965_stem_23`).

### 2.2 Vector fields and Whitehead squares (theorem; stated)

Write $n=2^{4b+c}\cdot\text{odd}$ with $0\leq c\leq3$ and $\rho(n)=8b+2^c$. Adams: $S^{n-1}$ has exactly $\rho(n)-1$ linearly independent vector fields (helper: *Vector fields*, typeset notes, Theorem 1.4). The lectures of 1989 add (read, second handwritten part, PDF p. 38): the Whitehead square $w_{n-1}\in\pi_{2n-3}(S^{n-1})$ comes from
$S^{n-\rho(n)}$ and from no smaller sphere. The page gives neither proof nor source, and $n=1,2,4,8$ have to be left out, because there $w_{n-1}=0$.

| $n$ | 6 | 10 | 12 | 16 |
|---|---|---|---|---|
| sphere of $w_{n-1}$ | $S^5$ | $S^9$ | $S^{11}$ | $S^{15}$ |
| comes from | $S^4$ | $S^8$ | $S^8$ | $S^7$ |

For $n=6$: $w_5=\nu_5\eta_8$ comes from $\nu_4\eta_7$ on $S^4$, and not from $S^3$, because $\nu'\eta_6$ dies on $S^5$ (Toda's formulas, from memory). The table on doubling in the essay on the branch `cohen-ideas` uses the same Whitehead squares. The essay has no vector fields today; the number $\rho$ is behind the image of $J$ as well.

### 2.3 Ext over ℂ after inverting $h_1$ (theorem; confirmed on our table)

Hopf map, Corollary 9.2.2 (p. 18), first proved by Guillou and Isaksen: $h_1^{-1}\operatorname{Ext}_{\mathbb{C}}=\mathbb{F}_2[h_1^{\pm1},v_1^4,v_2,v_3,\dots]$, with (stem, filtration, weight) equal to $(8,4,4)$ for $v_1^4$ and $(2^{n+1}-2,\,1,\,2^n-1)$ for $v_n$. We counted monomials against `motivic-c-large`:
**for stems 1 to 134 and filtration at least half the stem plus 1, the number of classes agrees in every stem, filtration and weight.** Below that line it fails, first at $(3,2,2)$. That the comparison is good exactly from this line on is our observation, not a theorem we read.
The theorem behind the essay: over ℂ, $\eta^{-1}\pi_{*,*}=\mathbb{F}_2[\eta^{\pm1},\sigma,\mu_9]/\sigma^2$ (helper: Theorem 8.1). The atlas quotes it through other papers; the paper itself is not among our references.
A further differential to look at in our tables: $d_2v_{n+1}=v_n^2h_1$ for $n\geq2$, after localization (read, Theorem 9.4.1, p. 25, where $h_1$ is called $h_0$).

### 2.4 Maps out of infinite projective spaces (theorem; one example ours)

- **Sullivan, Theorem A (p. 39, read).** If $G$ is locally finite and $X$ a connected finite-dimensional complex, the space of pointed maps $BG\to X$ is weakly contractible. So every pointed map from $\mathbb{RP}^\infty$, or a suspension of it, to a sphere is null. Beside it stands Segal's conjecture, where the same maps after stabilization are a completed Burnside ring.
- **Serre's conjecture** (McGibbon and Neisendorfer, from Miller's Theorem C; read in a lecture of 1983, typed p. 4). Let $X$ be nilpotent with bounded homology of finite type over $\mathbb{Z}_{(p)}$. Then $X$ is $p$-locally the classifying space of a torsion-free nilpotent group, or the $p$-torsion in $\pi_*X$ is unbounded. For the spheres this has to mean unbounded in degree, because the exponent is finite.
- **Phantom maps** (Zabrodsky, stated in the same lecture): if $W$ has $\pi_1$ finite, finitely generated homotopy groups and only finitely many of them, then $\pi_i\operatorname{map}_*(W,X)=\prod_n\operatorname{Ext}(H_n(W;\mathbb{Q}),\pi_{n+i+1}X)$. Ours: for $W=\mathbb{CP}^\infty$ and every sphere $S^m$ with $m\geq2$ this gives $[\mathbb{CP}^\infty,S^m]=\operatorname{Ext}(\mathbb{Q},\mathbb{Z})$.
  It is uncountable, and every one of these maps is null on each finite skeleton. The reason is Serre's finiteness: just one group $\pi_{n+1}(S^m)$ with $n>0$ even is infinite, namely $\pi_m$ for $m$ odd and $\pi_{2m-1}$ for $m$ even.
- **A curve in the unstable Adams spectral sequence** (Theorem 8.9, p. 78, read): it has a lower edge that depends on the dimension of $X$. A test against the Lambda algebra is possible; not worked out.

This is the idea 7 of [`sullivan-ideas.md`](sullivan-ideas.md), which waited for this reading.

### 2.5 The root invariant (theorem)

Jones, (1.5) to (1.8), pp. 211–212 (read): at $p=2$ one has $|R(\alpha)|\geq2|\alpha|$, by a theorem of Jones, and at every prime $|R(\alpha)|\geq2(pk-\epsilon)$ if $|\alpha|=2k-\epsilon$. Our essay says that the stem at least doubles in every row of its table, as a pattern. It is a theorem, and a test for every value we list. All rows of the present tables satisfy it.

### 2.6 The circle transfer (theorem)

Bernoulli, p. 448 (read). The transfer $t\colon\pi_*(\Sigma\mathbb{CP}^\infty_+)\to\pi_*^s$ sends a framed manifold with a free circle action on it back to that manifold.

- Theorem 4.6: on the 1-line of the Adams–Novikov spectral sequence the image has index 2, except in the degrees $2u=2$ and $4$, where it is everything.
- Theorem 4.7 (Becker and Schultz): for $k>0$ neither $\mu_{8k+1}$ nor the generator $j_{8k-1}$ of the image of $J$ is in the image of $t$. Remark 4.8: $2j_{8k-1}$ is.

So $\nu$ comes from the circle, and of $\sigma$ only the double. The numbers on the way are Bernoulli numbers for every formal group; $d_nB_n/n$ is integral for all of them, with one universal $d_n$ (Theorem 1.3, p. 438, helper; a helper's computation finds $d_n$ sharp for $n\leq10$). This would link `image-of-j` and `the-chromatic-picture`.

### 2.7 Edges of the odd charts (theorem)

- **Vanishing line** (Relations, Theorem 8.10, p. 306, helper; also in the thesis). For $p$ odd and $q=2(p-1)$, $\operatorname{Ext}^{s,t}_{BP_*BP}=0$ for $t<T(s)$, where $T(2r)=prq$ and $T(2r+1)=(pr+1)q$. We counted: no group of our eight tables `adams-novikov-3` to `-23` lies below, and in each table 51 to 82 lie on the line. They are the $\beta_1^r$ and $\alpha_1\beta_1^r$.
- **The double suspension** (Harper and Miller, 1982, pp. 319–320, read). Let $W(n)$ measure the difference between the unstable Adams $E_2$-terms of $S^{2n-1}$ and $S^{2n+1}$. Its homology agrees with the *stable* $E_2$-term of the mod $p$ Moore space for $\sigma<2(p^2-1)(s-2)+pqn-2p-2$, with $\sigma$ the stem. It is the odd-primary form of Mahowald's theorem on the metastable EHP sequence.
  The paper quotes the localization theorem with the range $\sigma\leq(p^2-p-1)(s+1)$. That is the range for $E_2$ and not the faulty one for $E_\infty$ in §2.1. Conjecture 3.22, *tertiary stability*, may be open; not looked up.

### 2.8 Stable splittings (theorem)

*Stable splittings of Stiefel manifolds*, Theorem C (p. 411, read): stably $\operatorname{SU}(n)\simeq\bigvee_{k=1}^{n-1}G_{n-1,k}^{ad_k\oplus can_k}$, a wedge of Thom spaces over complex Grassmannians, and likewise for $\operatorname{U}$, $\operatorname{Sp}$, $\operatorname{O}$, $\operatorname{SO}$ and the Stiefel manifolds. Smallest cases (ours, by the cells):
$\operatorname{SU}(3)\simeq\Sigma\mathbb{CP}^2\vee S^8$ and $\operatorname{Sp}(2)\simeq(S^3\cup_\nu e^7)\vee S^{10}$, stably. The top cell comes off stably. Unstably it does not, and the atlas has the groups that show it.

### 2.9 One classifying space of $S^3$ at each prime (theorem, helper)

Dwyer, Miller and Wilkerson (1987, Theorem 1.1, p. 90): a $p$-complete space with the mod $p$ cohomology of $BS^3$ is $BS^3$ completed at $p$. By a theorem of Rector, quoted there, there are uncountably many integral ones. This belongs beside the table of odd spheres that are loop spaces at a prime, in `odd-primes`.

### 2.10 The charts of 1974 (helper)

The thesis (Tables II and III, pp. 88–93) draws the Adams–Novikov $E_2$-term by hand, at $p=3$ to internal degree $23q$ and at $p=5$ to $59q$. A helper typed both once and compared them with our tables. At $p=3$ all 70 bidegrees agree. At $p=5$ there are two slips of the pen, classes above the edge of the page,
and one class $\epsilon_0\epsilon_3$ at $s=4$, $t=53q$ where our table has nothing. That is not an error of either side until somebody has checked it.

## 3. Smaller finds (helper, except where noted)

- **Kervaire invariant at odd primes** (Bourbaki talk, §3.2): for $p\geq5$ none of the $b_j$, $j\geq1$, survives; at $p=3$ the class $b_1$ dies and $b_2$ survives. State of 2010; now in the atlas as the problem `odd_primary_kervaire_classes`, with the claim of 2026 for $p=3$.
- **A conjecture of Belmont and Miller** on $b_{10}^{-1}\operatorname{Ext}$ at $p=3$ (slides of 2017, 47–49). Its fate was not looked up.
- **Miller–Ravenel–Wilson**, results no locator of ours names: Theorem 2.15 (which $\alpha_1\beta_{sp/j}$ are not zero) and Theorem 2.16 (which classes on the lines 1 and 2 of the classical Adams spectral sequence can survive at odd primes).
- **Anti-automorphism of the Steenrod algebra** (Barratt–Miller 1982, Giambalvo–Miller 2011): closed formulas, all but one checked by a helper's program for $p=2,3,5$.
- **Seminar 1965**: the basis of the Lambda algebra in a talk of Curtis in July, before the paper of the six authors; charts to stem 42.
- **A priority**: Miller says, as far as Miller knows, Andrews was the first to show Adams differentials $d_r$ on the sphere with $r$ arbitrarily large (talk, Princeton 2015).

## 4. What gave nothing

The papers on the Segal conjecture beyond what the atlas has, on fibrewise completion, on infinite loop spaces and their spectral sequences, on elliptic genera, on the Burnside bicategory, on commutative monoids, and the lectures on elliptic curves: nothing for the tables. The lecture for Fred Cohen (2025) is about graded rings.

## 5. Not read

Proofs almost everywhere. The handwritten notes on vector fields were leafed through, not read; they contain a chart of the image of $J$ in the EHP sequence (second part, PDF pp. 128–141) that deserves a second look. Of the thesis only the introduction, the tables and a few statements. The notes of Andy Baker on projective spaces (1981), on the same page, treat transfers and Bernoulli numbers and were only searched for tables.
