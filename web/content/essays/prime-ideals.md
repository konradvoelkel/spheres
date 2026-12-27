Every whole number is made of primes. What are finite complexes made of? The question can be asked so that the answer is again a list of primes. For each prime number there is not one of them but an infinite ladder. This essay draws the picture for the stable stems, then with a symmetry, then over a field.

## What is a prime here?

In the ring $\mathbb{Z}$ a prime ideal is a set $P$ of numbers, not all of $\mathbb{Z}$, with three properties: sums of elements of $P$ are in $P$, multiples of elements of $P$ are in $P$, and if $ab$ is in $P$ then $a$ or $b$ is. There are the ideals $(p)$, and the ideal $(0)$, which lies inside all of them.

Now take finite spectra in place of numbers. These are finite complexes, up to suspension. The product is the smash product $X\wedge Y$, with the sphere $S$ as the unit. In place of the sum we have the cofibre: if two of $X$, $Y$ and the cofibre of a map $X\to Y$ are in $P$, then so is the third. Direct summands of elements of $P$ are also in $P$. A *prime ideal* is a set $P$ of this kind, not everything, such that $X\wedge Y\in P$ only if $X\in P$ or $Y\in P$. The definition is Balmer's and makes sense in many places [@BalmerSanders2017, p. 2].

A cohomology theory with a Künneth formula gives a prime ideal: the $X$ on which it is zero. For rational homology this is the ideal of all torsion spectra. For the [Morava K-theory](/notes/the-chromatic-picture/) $K(n)$ at $p$ we call the ideal $P_{p,n}$. For $n=\infty$ take the homology with coefficients $\mathbb{F}_p$. The theorem of Hopkins and Smith says that there are no others [@BalmerSanders2017, p. 2; @Balmer2020Guide, Theorem 3.3, p. 6]:

$$
\begin{array}{cccc}
P_{2,\infty}&P_{3,\infty}&P_{5,\infty}&\cdots\\
\vdots&\vdots&\vdots&\\
P_{2,2}&P_{3,2}&P_{5,2}&\cdots\\
|&|&|&\\
P_{2,1}&P_{3,1}&P_{5,1}&\cdots\\
\diagdown&|&\diagup&\\
&P_0&&
\end{array}
$$

(The sources count from 1 where we count from 0, so our $P_{p,n}$ is $\mathcal{C}_{p,n+1}$ there.) Going up, the ideals become *smaller*. This is the reverse of $\mathbb{Z}$, where $(p)$ is larger than $(0)$: there an ideal collects the numbers that vanish, here it collects the objects.

To each prime $P$ of the picture belongs a prime of $\mathbb{Z}$: the numbers $k$ such that the cofibre $S/k$ is *not* in $P$. It is $(0)$ for $P_0$, and $(p)$ for the whole ladder over $p$ [@BalmerSanders2017, pp. 2–3]. So the ladder is what homotopy theory sees between the numbers modulo $p$ and the rational numbers.

## Which primes divide a complex?

A number $k\neq0$ has the prime divisors $p$ with $k\in(p)$. For a finite spectrum $X$ one takes the primes that do *not* contain $X$, its *support*:

| $X$ | support |
|---|---|
| $S$, or $\mathbb{CP}^2$ | everything |
| $S/2$ | the ladder over 2, from $P_{2,1}$ up |
| $S/6$ | the ladders over 2 and 3, from the first step up |
| $V(1)$ at $p=5$ | the ladder over 5, from $P_{5,2}$ up |
| a point | nothing |

The support is always closed upwards: a complex that $K(n)$ sees is seen by $K(n+1)$ too. The support of $X\wedge Y$ is the intersection of the supports. So $S/2\wedge S/3$ is zero, and $X\wedge X$ is never zero for $X\neq0$. And the support says exactly what one can build: $Y$ can be made from $X$ by suspensions, cofibres, summands and smash products with other finite spectra if and only if the support of $Y$ lies in that of $X$. This is the unique factorization of finite complexes, without the exponents. For the exponents there is no theorem; $S/2$ and $S/4$ have the same support.

## With a symmetry

Let a finite group $G$ act. A finite $G$-spectrum $X$ has for every subgroup $H$ a spectrum of *geometric* fixed points $\Phi^HX$, which is an ordinary finite spectrum. So every prime of the picture above gives a prime for each $H$, by asking its question about $\Phi^HX$. Balmer and Sanders proved that these are all primes, and that two of them are equal only if the subgroups are conjugate [@BalmerSanders2017, Theorems 4.9 and 4.14, stated on p. 3].

For $G=C_p$ we get the picture twice, once for $H=1$ and once for $H=C_p$. The two halves are not independent. The ladders over $p$ are joined by diagonal lines, each going up one step [@BalmerSanders2017, p. 4 and diagram (1.3), p. 5]. In words, with the *type* of a $p$-local spectrum, the first $n$ with $K(n)_*X\neq0$:

$$
\operatorname{type}(\Phi^{C_p}X)\geq\operatorname{type}(X)-1.
$$

An example of our own shows that the loss of one happens. The free set $C_p$ with $p$ points has $p$ points and no fixed point. So it gives a map $S\to S$ of [degrees](/notes/degrees-with-symmetry/) $d_1=p$ and $d_G=0$. The cofibre has the underlying spectrum $S/p$, of type 1, and the fixed points $S\vee S^1$, of type 0.

At the limit the rule contains an old theorem of P. A. Smith: if $X$ has no homology modulo $p$, then neither have the fixed points.

How large can the loss be for other groups? Balmer and Sanders knew that it is at most $r$ if the index is $p^r$, and guessed that $r$ occurs. For abelian $p$-groups the answer is known [@BarthelHausmannNaumannNikolausNoelStapleton2019, Theorems 2.1–2.3, p. 5]: the loss is at most the *rank*, the number of cyclic factors, and this is best possible. So the guess holds for $C_2\times C_2$, where the loss can be 2, and fails for $C_4$, where it is at most 1.

**The circle.** For infinite groups one can at least look at the rational picture. Greenlees found that for a compact Lie group $G$ the rational primes are the closed subgroups up to conjugacy, and that one lies in another exactly if the smaller group is normal in the larger and the quotient is a torus [@Greenlees2019Balmer, Theorem 1.3, p. 4]. For the circle these are the groups $C_1,C_2,C_3,\dots$ and the circle itself, and the prime of every $C_n$ is contained in that of the circle. In our way of drawing the circle is at the bottom, like $P_0$, and the $C_n$ stand above it. So the picture has one generic point and countably many closed points, like that of the prime numbers, with every whole number $n\geq1$ in the role of a prime.

## Over the real numbers

Over a field $k$ the endomorphisms of the sphere are not $\mathbb{Z}$ but the quadratic forms $\mathrm{GW}(k)$, and [with weights](/notes/why-quadratic-forms/) the Milnor–Witt K-theory $K^{MW}_*(k)$. Its homogeneous prime ideals were found by Thornton. For $k=\mathbb{R}$ they are [@HellerOrmsby2018Primes, Theorem 2.1, pp. 5–6]:

| ideal | what is counted | does $\eta$ vanish? |
|---|---|---|
| $([\mathbb{R}^\times],\eta)$ | the rank | yes |
| $([\mathbb{R}^\times],\eta,p)$ | the rank modulo $p$ | yes |
| $([\mathbb{R}_{>0}],h)$ | the signature | no |
| $([\mathbb{R}_{>0}],h,p)$, $p$ odd | the signature modulo $p$ | no |
| $([\mathbb{R}^\times],2)$ | the rank modulo 2 | no |
| $([\mathbb{R}_{>0}],\eta,2)$ | the rank modulo 2, with $\rho=[-1]$ not zero | yes |

(The middle column is our reading.) So there are two copies of the primes of $\mathbb{Z}$, one for the complex points and one for the real points. In $\mathrm{GW}(\mathbb{R})$ the two copies meet at 2, since the rank and the signature of a form are congruent modulo 2; the two degrees of a $C_2$-map behave in the same way. In $K^{MW}_*(\mathbb{R})$ the two primes over 2 with $\eta$ stay different, but one lies inside the other. The pictures for [$C_2$ and for $\mathbb{R}$](/notes/c2-and-real-motivic/) are close relatives. For $k=\mathbb{C}$ only the lines without $\mathbb{R}_{>0}$ remain: the primes of $\mathbb{Z}$, and one more, over 2, in which $\eta$ is not zero.

This last prime has no counterpart in topology. There $\eta$ is nilpotent, and a nilpotent element lies in every prime ideal of a ring. Heller and Ormsby show for every field of characteristic other than 2 that each of these ideals comes from at least one prime ideal of finite motivic spectra [@HellerOrmsby2018Primes, Theorem 1.1, p. 2]. Over $\mathbb{R}$ the primes over all of them but one can be found by looking at real and complex points. The exception is $([\mathbb{R}^\times],2)$ [@HellerOrmsby2018Primes, Remark 5.6, p. 16]. Over it there is a prime that belongs to [the powers of $\eta$](/notes/eta-is-not-nilpotent/), and neither the real nor the complex points see it. How many such primes are there? The paper ends with a list of open questions (§ 7, pp. 20–22), and the full picture is not known to us for any field.

## Six points

If one replaces spectra by motives, the picture can be complete. Take the motives over $\mathbb{R}$ with coefficients $\mathbb{Z}/2$ that can be built from $\mathbb{R}$, $\mathbb{C}$ and the weights. Balmer and Gallauer found exactly six primes [@BalmerGallauer2022, Theorem 1.1, p. 2]:

$$
\begin{array}{ccccc}
\mathcal{L}_1&&&&\mathcal{N}_1\\
|&\diagdown&&\diagup&|\\
\mathcal{L}_0&&\mathcal{M}_1&&\mathcal{N}_0\\
&\diagdown&|&\diagup&\\
&&\mathcal{M}_0&&
\end{array}
$$

The points $\mathcal{N}_0$ and $\mathcal{N}_1$ are what remains over $\mathbb{C}$. One of them asks for the étale cohomology, the other for the motivic one, and what lies between them is [the element $\tau$](/notes/what-tau-is/). The supports are the sets that are closed upwards, and one can count them: there are 14 (Corollary 1.4, p. 3). So up to building there are only 14 real motives of this kind, among them 0 and the motive of a point.

## A question of Freyd

Primes tell which complexes are zero for which theory. They do not tell when a *map* is zero. Freyd asked in 1966 whether the homotopy groups can: if $f\colon X\to Y$ is a map of finite spectra and $f_*\colon\pi_*X\to\pi_*Y$ is zero, is $f$ zero? This is the *generating hypothesis*. In 2013 there was "still no hint" of an answer in either direction [@SheppersonStrickland2012, p. 2]. If the answer is yes, then the stable stems are a very strange ring: every map from an ideal of $\pi_*$, completed at $p$, to $\pi_*$ would be multiplication by an element, and the only ideals with a finite presentation would be 0 and everything [@SheppersonStrickland2012, Theorem 1.3, p. 2].

For the stems the [question](/open/#problem-freyd_generating_hypothesis) is still open. In September 2026 several of its relatives were settled, each with the answer no. These are preprints, and we did not check the proofs.

- **With a symmetry.** For every nontrivial finite group $G$ there are maps of finite $G$-spectra that are not zero and induce zero on all homotopy groups, for all subgroups and all representations. One can even take a map $f\colon X\to X$ of this kind with as many nonzero powers as one likes [@MaShiXuZhang2026, abstract and p. 1].
- **In algebra.** Replace finite spectra by the algebra from which the Adams–Novikov spectral sequence starts, that is comodules over $BP_*BP$, and homotopy groups by the Ext groups. The answer is no at every prime [@MaXu2026Generating, Theorem 1.2, p. 3].
- **Over $\mathbb{C}$.** Cellular motivic spectra modulo [$\tau$](/notes/what-tau-is/) are this algebra, after completion at $p$. So the counterexamples become counterexamples for motivic spectra over $\mathbb{C}$ [@MaXu2026Generating, abstract, p. 1].

The simplest of their examples in algebra has two generators, $e_0$ in degree 0 and $e_1$ in degree $2(p-1)$, over $BP_*/p$. The map sends $e_1$ to $v_1e_0$ and $e_0$ to 0 [@MaXu2026Generating, p. 3]. It comes from a symmetry: multiplication by $1+p$ on the formal group changes nothing in Ext, but it moves $e_1$. None of these maps is a map of ordinary spectra.
