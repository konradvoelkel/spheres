At an odd prime $p$ the stable stems are thin. The first $p$-torsion waits until stem $2p-3$, the first that is not in the [image of J](/notes/image-of-j/) until stem $2p(p-1)-2$, and the
Adams–Novikov spectral sequence has no differential before stem $2p^2(p-1)-2$. We read off the answer for $p=3$ up to stem 40.

Throughout, $p$ is odd and $q=2p-2$, so $q=4$ at 3.

## Why nothing happens before stem $2p-3$

Let $F$ be the fibre of the map $S^3\to K(\mathbb{Z},3)$ that is an isomorphism on $\pi_3$. It has the homotopy groups of $S^3$ from $\pi_4$ on. A short computation with the cohomology of
$K(\mathbb{Z},2)=\mathbb{CP}^\infty$ gives $H_{2m}(F)=\mathbb{Z}/m$ for $m>1$, first divisible by $p$ at $m=p$, and zero in the other positive degrees [@Ravenel2003, Lemma 1.2.3]. By the [Hurewicz theorem](/techniques/hurewicz/) in Serre's form, which neglects finite groups of order prime to $p$ [@Serre1953, Chapter III, Theorem 1, p. 271], the first
$p$-torsion of $S^3$ is a $\mathbb{Z}/p$ in $\pi_{2p}(S^3)$ [@Ravenel2003, Corollary 1.2.4], and $2p=3+(2p-3)$.

Serre proved that the stem is the same on every sphere from $S^3$ on: for $n\ge3$ the $p$-primary torsion of $\pi_{n+k}(S^n)$ is zero for $0<k<2p-3$ and cyclic, not zero, for $k=2p-3$ [@Serre1951, Ch. V, Proposition 5]. [A note](/notes/serre_odd_primes_even_and_odd_spheres/)
compares the odd torsion of other spheres with that of $S^3$. From here on all stems are stable.

## Odd spheres that are loop spaces

At the prime 2 only $S^1$, $S^3$ and $S^7$ have a multiplication, and of these only $S^1$ and $S^3$ are loop spaces. This is where [Hopf invariant one](/notes/hopf-fibrations/) stops. At an odd prime the list never ends. Complete the spheres at $p$; then [@Sullivan2005Geometric, p. 103]

$$
S^{2n-1}\text{ is a loop space}\iff n\text{ divides }p-1 .
$$

| Sphere | is a loop space at the odd primes | the first ones |
|---|---|---|
| $S^3$ | all | 3, 5, 7, 11 |
| $S^5$ | $p\equiv1$ modulo 3 | 7, 13, 19, 31 |
| $S^7$ | $p\equiv1$ modulo 4 | 5, 13, 17, 29 |
| $S^9$ | $p\equiv1$ modulo 5 | 11, 31, 41, 61 |
| $S^{11}$ | $p\equiv1$ modulo 6 | 7, 13, 19, 31 |
| $S^{13}$ | $p\equiv1$ modulo 7 | 29, 43, 71, 113 |

The construction is short [@Sullivan2005Geometric, pp. 104–105]. If $n$ divides $p-1$, the $p$-adic integers contain the $n$-th roots of unity. These act on the space $K(\mathbb{Z}_p,2)$, the completion of $\mathbb{CP}^\infty$, whose cohomology modulo $p$ is a polynomial ring on a class $x$ of degree 2. The invariants are the polynomials in $x^n$. Since $n$ is prime to $p$, the completed quotient $B$ has
exactly these as its cohomology: a polynomial ring on one class of degree $2n$. So its loop space has the homology of $S^{2n-1}$, and is this sphere. For $n=2$, $B$ is the completion of $\mathbb{HP}^\infty$.

The homotopy groups move by one: the $p$-parts of $\pi_i(S^{2n-1})$ are those of $\pi_{i+1}(B)$, a space made from $\mathbb{CP}^\infty$ and a finite cyclic group. That no other $n$ works needs operations in cohomology, and for the last step the ones that Adams used for Hopf invariant one, at an odd prime.

## The page for $p=3$

The [Adams–Novikov spectral sequence](/techniques/adams_novikov_spectral_sequence/) starts from groups $E_2^{s,t}$ that algebra can compute. A class in $E_2^{s,t}$ lies in stem $t-s$, and $s$ is its line. They vanish unless $q$ divides $t$.
A differential $d_r$ lowers the stem by 1 and raises the line by $r$, so $r\equiv1$ modulo $q$, and the first possible one is $d_{2p-1}$ [@Ravenel2003, Proposition 4.4.2].

At $p=3$ this is the whole page in the stems 1 to 40, with the stems in brackets [@Ravenel2003, Theorem 4.4.20 and Figure 1.2.19]. [Our own computation](/ext/odd/3/), which covers the lines from 2 on, agrees.
The class $\beta_{m/j}$ on line 2 is made from the power $v_2^m$ modulo $p$ and $v_1^j$, where $v_1$ and $v_2$ are polynomial generators of degrees $q$ and $(p+1)q$. Its stem is $(m(p+1)-j)q-2$, and $\beta_m$ means $\beta_{m/1}$ [@Ravenel2003, Definitions 1.3.14 and 1.3.19].

| Line | Classes |
|---|---|
| 1 | one cyclic group in each stem $4t-1$: 3, 7, 11, …, 39 |
| 2 | $\beta_1$ (10), $\beta_2$ (26), $\beta_{3/3}$ (34), $\beta_{3/2}$ (38) |
| 3 | $\alpha_1\beta_1$ (13), $\alpha_1\beta_2$ (29), $\alpha_1\beta_{3/3}$ (37) |
| 4 | $\beta_1^2$ (20), $\beta_1\beta_2$ (36) |
| 5 | $\alpha_1\beta_1^2$ (23), $\alpha_1\beta_1\beta_2$ (39) |
| 6 | $\beta_1^3$ (30) |
| 7 | $\alpha_1\beta_1^3$ (33) |
| 8 | $\beta_1^4$ (40) |

Line 1 is the image of J. Its group in stem $qt-1$ has order $p$ times the power of $p$ in $t$, and all of it survives [@Ravenel2003, Theorems 5.2.6 and 5.3.7]. Every class on the
other lines generates a $\mathbb{Z}/3$.

## From the page to the groups

We follow Ravenel, who treats every odd $p$ up to stem $(p^2+p)q$ [@Ravenel2003, pp. 134–137]. Every differential starts on line 2 or higher. It climbs at least 5 lines, to line 7 or higher, where the table has only two classes. For $\beta_1^4$ the source would be
in stem 41, where lines 2 and higher are empty. For $\alpha_1\beta_1^3$ it would be in stem 34, where the only class is $\beta_{3/3}$.

Toda showed that $\alpha_1x^p=0$ for every stable element $x$ of order $p$. Hence $\alpha_1\beta_1^3=0$, so the class is hit [@Ravenel2003, Theorem 4.4.22 and p. 137]:

$$
d_5(\beta_{3/3})=\pm\alpha_1\beta_1^3.
$$

Everything else survives. Only the stems 23 and 39 hold two groups, and there the image of J is a direct summand [@Ravenel2003, p. 5]. So the 3-primary parts are:

| Stem | 3-primary part |
|---|---|
| 3, 7, 15, 19, 27, 31 | $\mathbb{Z}/3$, image of J |
| [11](/classical-stable/stem/11/) ($t=3$) | $\mathbb{Z}/9$, image of J |
| [35](/classical-stable/stem/35/) ($t=9$) | $\mathbb{Z}/27$, image of J |
| [10](/classical-stable/stem/10/), 13, 20, 26, 29, 30, 36, 37, 38, 40 | $\mathbb{Z}/3$, not in the image of J |
| [23](/classical-stable/stem/23/) | $\mathbb{Z}/9\oplus\mathbb{Z}/3$ |
| [39](/classical-stable/stem/39/) | $\mathbb{Z}/3\oplus\mathbb{Z}/3$ |
| all others from 1 to 40 | 0 |

They agree with [the atlas's table](/classical-stable/). Up to stem 45 the classical Adams spectral sequence has 31 differentials [@Ravenel2003, p. 10], against two here: the one above and its product with $\beta_1$, from stem 44.

The product with $\beta_1^2$ follows from stem 54, new differentials from stem 57 on [@Ravenel2003, pp. 278–280]. [A note](/notes/three_primary_classes_stems_31_80/) lists what survives to stem 80.

## A congruence behind each class

For $p\geq5$ the classes on line 2 can be read off from modular forms. Behrens showed that $\beta_{i/j,k}$ belongs to a modular form $f$ of weight $i(p^2-1)$ that is not zero modulo $p$ and has, for each prime $\ell\neq p$, a remarkable property [@Behrens2009Congruences, Theorem 1.3, p. 3]: the difference

$$
f(q^\ell)-f(q)
$$

should have the weight $i(p^2-1)$ like $f$. But modulo $p^k$, the order of the class, it agrees with a form of the lower weight $i(p^2-1)-j(p-1)$, for the group $\Gamma_0(\ell)$.

Take $p=5$ and $\beta_1$, the first class of order 5 that is not in the image of J. It lies in the [stem 38](/classical-stable/stem/38/). Its form is the square of the discriminant $\Delta=q\prod(1-q^n)^{24}$ [@BehrensLaures2009, §5, p. 14]:

$$
\Delta^2=q^2+2q^3+q^7+q^{12}+2q^{13}+\cdots\pmod5,
$$

of weight 24. We take $\ell=2$. The forms for $\Gamma_0(2)$ are the polynomials in two of them, at least if one may divide by 2:

$$
\delta=1+24q+24q^2+96q^3+\cdots,\qquad\varepsilon=q+8q^2+28q^3+64q^4+\cdots
$$

of weights 2 and 4. The computer finds

$$
\Delta(q^2)^2-\Delta(q)^2\equiv-\bigl(\delta\varepsilon(\delta^2+\varepsilon)\bigr)^2\pmod5.
$$

The right side has weight 20, four less than the left, as promised. That it is a square ($-1=2^2$ modulo 5) is a small bonus. (This form of the congruence is ours; both sides agree in their first 60 coefficients, and 7 are enough.) No form of a weight below 20 agrees with the left side.

The method also gives back the $\beta$-family itself: a form with these properties, which also vanishes to a high enough order at $q=0$ and is not congruent modulo $p^k$ to a form of lower weight, comes from a class, if $i$ is not a power of $p$ [@Behrens2009Congruences, Theorem 1.4, p. 4]. (As stated, this leaves out $\beta_1$ itself.) So a question about spheres in dimension 38 becomes one about the coefficients of a power series.

## Where a class appears, and where a relation begins

A stable class comes from some first sphere. Toda listed these spheres in 1967 for the classes that were new then, for every odd $p$, and deferred the proof [@Toda1967, Proposition 2 and the list on p. 842]. For $p=3$ our [tables of generators](/classical-unstable/) give the same spheres:

| Class | $\beta_1^4$, $\beta_1^5$ | $\beta_1\beta_2$, $\beta_1^2\beta_2$ | $\alpha_1\beta_1\beta_2$, $\alpha_1\beta_1^2\beta_2$ | $\varepsilon'$ | $\varphi$ | $\varepsilon_2$ | $\varepsilon_1$ |
|---|---|---|---|---|---|---|---|
| Stem | 40, 50 | 36, 46 | 39, 49 | 37 | 45 | 42 | 38 |
| First sphere, $p=3$ | $S^3$ | $S^5$ | $S^3$ | $S^7$ | $S^9$ | $S^{11}$ | $S^{15}$ |

A power can appear earlier than its factors: $\beta_1$ itself comes from $S^5$.

A relation has a first sphere too. A product that is zero stably can be nonzero on the small spheres, and it stays there until the suspension kills it. Three such products, at $p=3$:

| Product | Stem | Nonzero up to | Zero from |
|---|---|---|---|
| $\alpha_1\beta_1^3$ | 33 | $S^{14}$ | $S^{15}$ |
| $\beta_1^2\varepsilon'$ | 57 | $S^8$ | $S^9$ |
| $\beta_1^3\beta_2$ | 56 | $S^{14}$ | $S^{15}$ |

The first is Toda's relation from the section before. For the other two Toda names the sphere himself [@Toda2003, p. 3]. We read all three off our tables, following each element from sphere to sphere.

## The families, and their conditions on $p$

The families $\alpha$, $\beta$, $\gamma$ lie on the lines 1, 2 and 3. Whether a class survives to give a stable element depends on $p$.

| Class, for $t\ge1$ | Stem | Survives |
|---|---|---|
| $\alpha_t$ | $tq-1$ | for all odd $p$ and all $t$ [@Ravenel2003, Theorem 1.3.11] |
| $\beta_t$ | $t(p+1)q-q-2$ | for $p\ge5$ and all $t$ [@Ravenel2003, Theorem 1.3.15] |
| $\beta_t$ at $p=3$ | $16t-6$ | exactly for $t\equiv0,1,2,3,5,6$ modulo 9 [@BelmontShimomura2022, pp. 1–2] |
| $\gamma_t$ | $t(p^2+p+1)q-(p+2)q-3$ | for $p\ge7$ and all $t$; at $p=5$ not for $t=3$ [@Ravenel2003, Theorems 1.3.18 and 7.6.1] |

All have order $p$.

At $p=3$ the $\beta_t$ should come every 16 stems: 10, 26, 42, 58, 74, 90. All but 58 are in Ravenel's list [@Ravenel2003, Table A3.4]: $\beta_4$ supports a $d_5$
[@Ravenel2003, p. 280], and [stem 58](/classical-stable/stem/58/) has no 3-torsion.

The condition comes from a finite complex with four cells, $V(1)$. Its homotopy contains a class $v_2$. For $p\ge5$ it has a multiplication, so multiplying by $v_2$ is a self-map, whose $t$-th power gives $\beta_t$. At 3 there is no such multiplication
[@Ravenel2003, pp. 178–180]. But a self-map plays the part of the ninth power [@Ravenel2003, Theorem 5.5.3]. It gives $t\equiv0,1,2,5,6$ modulo 9. The case $t\equiv3$, and that $t\equiv4,7,8$ fail, are separate results
[@BelmontShimomura2022, p. 2]. More on periods is in [the chromatic picture](/notes/the-chromatic-picture/).

## Brackets that count

All products $\alpha_s\alpha_t$ with $s+t\le p^2$ are zero [@Toda1959, Proposition 4.17 i), p. 323]. But [Toda brackets](/notes/toda-brackets/) of these elements are not zero, and they remember the indices. Choose $\alpha_1$, and then each $\alpha_t$ in $\langle\alpha_{t-1},p,\alpha_1\rangle$. Then [@Toda1959, Propositions 4.16 and 4.17, pp. 322–324]
$$
\langle\alpha_s,p,\alpha_t\rangle=\alpha_{s+t},\qquad
\langle\alpha_t,\alpha_s,p\rangle=\frac{t}{s+t}\,\alpha_{s+t}\ \text{ modulo } p .
$$
The first holds for $s+t\le p^2$; if $\{s,t\}=\{1,p^2-p-1\}$, the bracket is $\alpha_{s+t}$ only up to multiples of $\alpha_1\beta_1^{p-1}$. The second holds for $s+t<p^2$ if $p$ does not divide $s+t$. The fraction is a number modulo $p$. For $p=5$:

| Bracket | Stem | $\frac{t}{s+t}$ | Value modulo 5 |
|---|---|---|---|
| $\langle\alpha_1,\alpha_1,5\rangle$ | 15 | $\frac12$ | $3\alpha_2$ |
| $\langle\alpha_1,\alpha_2,5\rangle$ | 23 | $\frac13$ | $2\alpha_3$ |
| $\langle\alpha_2,\alpha_1,5\rangle$ | 23 | $\frac23$ | $4\alpha_3$ |
| $\langle\alpha_1,\alpha_3,5\rangle$ | 31 | $\frac14$ | $4\alpha_4$ |
| $\langle\alpha_2,\alpha_2,5\rangle$ | 31 | $\frac12$ | $3\alpha_4$ |
| $\langle\alpha_3,\alpha_1,5\rangle$ | 31 | $\frac34$ | $2\alpha_4$ |

**Where the fraction comes from.** The Jacobi identity for brackets, with $\alpha_t$, $\alpha_s$ and $p$, reads
$$
\langle\alpha_t,\alpha_s,p\rangle+\langle\alpha_s,\alpha_t,p\rangle=\langle\alpha_s,p,\alpha_t\rangle=\alpha_{s+t},
$$
because both $\alpha$ lie in odd stems. For $s=t$ this alone gives $\frac12\alpha_{2t}$. In general the two fractions $\frac t{s+t}$ and $\frac s{s+t}$ add up to 1, as they must. (This check is ours; Toda's proof is an induction on $s$.)

**If $p$ divides the sum,** the fraction has no meaning, and the bracket reaches further. Let $s+t=rp$ with $r<p$. There is an element $\alpha'_{rp}$ of order $p^2$ with $p\alpha'_{rp}=\alpha_{rp}$, and $\langle\alpha_t,\alpha_s,p\rangle$ contains $\frac tr\alpha'_{rp}$. The first case is $p=3$ in [stem 11](/classical-stable/stem/11/): the bracket $\langle\alpha_1,\alpha_2,3\rangle$ contains a generator of the $\mathbb{Z}/9$, although all three of its entries are killed by 3.

At $p=3$ there is one more, $\langle\alpha_1,\alpha_1,\alpha_1\rangle=\beta_1$ in [stem 10](/classical-stable/stem/10/). Toda defines $\beta_1$ on $S^5$ by this bracket [@Toda1962, Lemma 13.8, p. 180]. So the first element outside the image of J is made from the first one inside.

## All products, for a while

For $p\geq5$ the whole ring of $p$-primary stems is known in a range. Oka gives generators and all relations below stem $(2p^2+p)q-3$ [@Oka1975III, Theorem 23.3, p. 436]. For $p=5$ this is stem 437. Three kinds of relations do most of the work:

- An element of the image of J is almost blind. Any product of two such elements is zero, and the product of one with any $\beta_s$ is zero, unless it is $\alpha_1$ [@Oka1975III, (23.1) and (23.2), p. 434].
- Products of $\beta$'s all come from $\beta_1$ and $\beta_2$ [@Oka1975III, (23.6), p. 435, after Toda]:

$$
\beta_r\beta_s=\frac{rs}{r+s-1}\,\beta_1\beta_{r+s-1}\quad\text{if }p\nmid r+s-1,\qquad \beta_r\beta_{sp-r+1}=\frac{r(r-1)}2\,\beta_2\beta_{sp-1}.
$$

- Powers of $\beta_1$ run out: $\alpha_1\beta_1^p=0$, and $\beta_1^p\beta_s=0$ for $s\geq2$ [@Oka1975III, (23.10), p. 436].

For $p=5$, up to stem 126, where our [grid](/classical-stable/) ends, this leaves outside the image of J only

| Element | $\beta_1$ | $\alpha_1\beta_1$ | $\beta_1^2$ | $\alpha_1\beta_1^2$ | $\beta_2$ | $\alpha_1\beta_2$ | $\beta_1^3$ | $\alpha_1\beta_1^3$ | $\beta_1\beta_2$ |
|---|---|---|---|---|---|---|---|---|---|
| Stem | 38 | 45 | 76 | 83 | 86 | 93 | 114 | 121 | 124 |

and every other product of generators is zero. Further out there are more generators. Oka calls them $\varepsilon'$, $\varepsilon_i$, $\varphi$, $\kappa_s$, $\lambda'$, $\lambda_1$ and $\mu$; by its stem, $\varepsilon_i$ is the $\beta_{p/(p-i)}$ of [our tables](/ext/odd/5/). We compared his additive basis with these tables for $p=5$ up to stem 404: it has the right order in every stem.

## Modulo 3, multiplication is not associative

The homotopy groups modulo $p$ are those of the Moore spectrum $\mathbb{S}/p$, the cofibre of multiplication by $p$. For odd $p$ they have a product, like the stable stems, and a map $\delta$ that lowers the stem by 1: it sends a class modulo $p$ to the element of order $p$ on which it sits. For $p\ge5$ the product is associative. For $p=3$ it is not [@Toda1968PJA, Theorem 6, p. 202]:
$$
x(yz)-(xy)z=\pm\alpha_1\,\delta(x)\,\delta(y)\,\delta(z).
$$

So the first 3-torsion in the stable stems is the obstruction. An example with numbers: take $x$ and $y$ in stem 11 with $\delta(x)=\delta(y)=\beta_1$, and $z$ in stem 27 with $\delta(z)=\beta_2$. The two ways to multiply differ by
$$
\pm\alpha_1\beta_1^2\beta_2
$$
in stem $11+11+27=49=3+20+26$. This product generates the 3-primary part of [stem 49](/classical-stable/stem/49/) and is not divisible by 3, so it is not zero modulo 3 either.

The theorem covers all odd $q$ in place of 3. The product modulo $q$ is associative exactly if 3 does not divide $q$ or 9 does: so modulo 9 it is associative again. ("Exactly" uses the same example, for $q$ divisible by 3 and not by 9; Toda states it for $q=3$.)

## The same pattern for $\operatorname{SL}_2(\mathbb{Z})$

Behind the [exponent theorem](/notes/exponents/) stands a fibration. For an odd prime $p$, and after localizing at $p$, there is a space $T_p(2n+1)$ with

$$
S^{2n-1}\to T_p(2n+1)\to\Omega S^{2n+1},
$$

first found by Anick [@GrayTheriault2010, Theorem 1.1]. Its cohomology is a divided power algebra on a class of degree $2n$, cut down so that everything is torsion: in degree $2ni$ there is one cyclic group, of order $p$ times the power of $p$ in $i$, and nothing in the other positive degrees [@CallegaroCohenSalvetti2013, Theorem 8.1, p. 38].

The same algebra comes up in arithmetic. Let $\operatorname{SL}_2(\mathbb{Z})$ act on the polynomials in $x,y$ with integer coefficients, and let $M_m$ be those of degree $m$. The rational part of $H^1(\operatorname{SL}_2(\mathbb{Z});M_m)$ comes from modular forms. For $p>3$ the $p$-torsion is a product of two such cut-down algebras, on the classes [@CallegaroCohenSalvetti2013, Theorem 3.7, p. 8]

$$
P=xy\,(x^{p-1}-y^{p-1})\ \text{ of degree }p+1,\qquad Q\ \text{ of degree }p(p-1).
$$

So for $p=5$ there are cyclic groups in the polynomial degrees $6i+20j$, with $(i,j)\neq(0,0)$:

| Degree $m$ | 6 | 12 | 18 | 20 | 24 | 26 | 30 | 32 | 36 | 38 | 40 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 5-torsion of $H^1(\operatorname{SL}_2(\mathbb{Z});M_m)$ | 5 | 5 | 5 | 5 | 5 | 5 | 25 | 5 | 5 | 5 | 5 |

We computed this row again from the group itself, and it agrees. The degrees are the ones of $T_p(2p+3)$ and $T_p(2p^2-2p+1)$, if $x$ and $y$ are given degree 2. Whether $\operatorname{SL}_2(\mathbb{Z})$ knows something about homotopy groups of spheres is a hope of the authors, not a result. The theorem they state for the product of the two spaces is [wrong as printed](/corrections/callegaro_cohen_salvetti_2013_product/).

## The upper edge

The page is empty above a certain line. Write $T(2r)=pr$ and $T(2r+1)=pr+1$. For odd $p$ nothing lives on line $s\geq1$ in internal degree below $T(s)\,q$ [@Miller1981Relations, Theorem 8.10, p. 306]. Exactly there lie the classes $\beta_1^r$ and $\alpha_1\beta_1^r$:

| Line $s$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| Class | $\alpha_1$ | $\beta_1$ | $\alpha_1\beta_1$ | $\beta_1^2$ | $\alpha_1\beta_1^2$ | $\beta_1^3$ | $\alpha_1\beta_1^3$ |
| first stem, $p=3$ | 3 | 10 | 13 | 20 | 23 | 30 | 33 |
| first stem, $p=5$ | 7 | 38 | 45 | 76 | 83 | 114 | 121 |
| first stem, $p=7$ | 11 | 82 | 93 | 164 | 175 | 246 | 257 |

So the edge has slope $1/(p^2-p-1)$: 1/5 at 3, 1/19 at 5, 1/41 at 7. In [our tables](/ext/odd/) for the primes 3 to 23 no group lies above it, and on each line from 2 on there is one at its foot, as far as the tables go. The page is thin because $p$ is large. On the page no power of $\beta_1$ is zero. In the stems one is, by [Nishida's theorem](/notes/nilpotence/), so differentials have to reach the edge.

There is a similar line for spheres. Harper and Miller compared the unstable Adams $E_2$-pages of $S^{2n-1}$ and $S^{2n+1}$. Above a line of slope $1/2(p^2-1)$ the difference is *stable*: it is the page of the Moore spectrum $S^0\cup_pe^1$ [@HarperMiller1982, Metastability Theorem, p. 320]. This is the odd counterpart of a theorem of Mahowald at 2.

## Easier for longer

For every odd $p$, a differential ends on line $2p+1$ or higher, and the first class there is $\alpha_1\beta_1^p$, in stem $p^2q-3$. We read this off Theorem 4.4.20 and checked it in [our tables](/ext/odd/) for the primes 3 to 23. It is
hit by $\beta_{p/p}$, one stem higher.

| $p$ | First torsion, $\alpha_1$ | First outside J, $\beta_1$ | First differential, from $\beta_{p/p}$ |
|---|---|---|---|
| 3 | 3 | 10 | 34 |
| 5 | 7 | 38 | 198 |
| 7 | 11 | 82 | 586 |

In the positive stems below $p^2q-3$ no differential is possible, and each stem holds at most one class off line 1 (our check, same primes). So the answer is the image of J, and a $\mathbb{Z}/p$ for each class $\beta_1^j\beta_i$ and $\alpha_1\beta_1^j\beta_i$ with $i\le p-1$. [A note](/notes/odd_torsion_outside_image_of_j/) lists the first of them.

Ravenel's tables end at stem 108 for $p=3$ and 999 for $p=5$ [@Ravenel2003, Tables A3.4 and A3.5]. At 3 [from stem 109 on](/ext/odd/3/#stem-109) the atlas has mostly upper bounds.
