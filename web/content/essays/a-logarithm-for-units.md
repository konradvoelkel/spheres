The logarithm turns multiplication into addition. Homotopy theory has one too, and it can be computed. On K-theory it multiplies by $1-p^{k-1}$, the factor at $p$ that is missing in the $p$-adic zeta function. One level higher it acts on modular forms. It sends every Eisenstein series of even weight to zero and the discriminant $\Delta$ to $2073\,\Delta$.

## Two ways to add maps of spheres

For $k\geq1$ the group $\pi_k^s$ can be written additively, as we always do. One can also multiply. Maps of a sphere to itself can be composed, and those of degree 1 form a group under composition. A family of such maps, with parameters in $S^k$, is an element $1+x$ with $x$ in $\pi_k^s$. As $x^2=0$ on a sphere of parameters, $(1+x)(1+y)=1+x+y$. So the homotopy groups are the same.

The spectra behind them are not the same. The additive one is the sphere spectrum $S$, the multiplicative one is its *spectrum of units* $\mathrm{gl}_1S$. The isomorphism $x\mapsto1+x$ on homotopy groups does not in general come from a map of spectra [@Rezk2006, §1.5, p. 3]. The difference matters for bundles: the units decide whether a vector bundle has an orientation in a given cohomology theory. This was the reason to look for a logarithm.

Every commutative ring spectrum $R$ (in the strict sense: a commutative $S$-algebra) has a spectrum of units with $\pi_k(\mathrm{gl}_1R)=\pi_kR$ for $k\geq1$. Charles Rezk studied a natural map from it to a completion of $R$, for each prime $p$ and each [height](/notes/the-chromatic-picture/) $n$. The formula below is their theorem.

## Height one: K-theory

Let $\psi$ be the Adams operation $\psi^p$ on $p$-adic K-theory. Then

$$
\ell(x)=\frac1p\log\frac{x^p}{\psi(x)},\qquad\text{so}\quad\ell(1+\varepsilon)=\varepsilon-\frac1p\psi(\varepsilon)\quad\text{if }\varepsilon^2=0
$$

[@Rezk2006, Theorem 1.9, p. 5]. On the sphere $S^{2k}$ the operation $\psi$ is multiplication by $p^k$. So on $\pi_{2k}$ the logarithm is multiplication by $1-p^{k-1}$:

| $k$ | $p=2$ | $p=3$ | $p=5$ |
|---|---|---|---|
| 1 | $0$ | $0$ | $0$ |
| 2 | $-1$ | $-2$ | $-4$ |
| 3 | $-3$ | $-8$ | $-24$ |
| 4 | $-7$ | $-26$ | $-124$ |
| 5 | $-15$ | $-80$ | $-624$ |

From $k=2$ on these numbers are prime to $p$, so $\ell$ is an isomorphism there. For even $k$ the product $(1-p^{k-1})\zeta(1-k)$ is a value of the $p$-adic zeta function. The denominators of $\zeta(1-k)/2$ are the orders in the [image of J](/notes/image-of-j/).

## Height two: modular forms

At height 2 the place of K-theory is taken by a theory made from an elliptic curve. Rezk worked out the prime 2 with the curve $y^2+axy+y=x^3$ [@Rezk2008Power, pp. 1–8]. The rules fit into three lines.

- An element of $\pi_{2k}$ is written $g(a)u^k$ with a power series $g$. Among these are the modular forms of weight $k$ for the group $\Gamma_1(3)$, with $a$ of weight one (our remark).
- The curve has three subgroups of order 2. They belong to the three roots $d$ of $d^3=ad+2$.
- Dividing the curve by such a subgroup replaces $a$ by $a'=a^2+3d-ad^2$ and $u$ by $u'=-du$.

Now take $f=g(a)u^k$, replace $a$ and $u$ in this way, and add the results over the three roots. Half of this sum is the classical Hecke operator $T_2$ applied to $f$. For even $k$ the logarithm is

$$
\ell(1+f)=\bigl(1-T_2+2^{k-1}\bigr)f
$$

(for odd $k$ the last sign is a minus, which we read as the character of $\Gamma_1(3)$; see [@Rezk2006, §1.12, p. 6] and [@Rezk2008Power, §§2.3–2.8, pp. 2–4]; the numbers from here on are our own computation).

**An example by hand.** Take $f=a^2u^2$, of weight 2. First,

$$
d\,a'=a^2d+3d^2-a(ad+2)=3d^2-2a.
$$

Hence $f$ is replaced by $(d\,a')^2u^2$, and with $d^4=ad^2+2d$

$$
(3d^2-2a)^2=9d^4-12ad^2+4a^2=-3ad^2+18d+4a^2.
$$

The three roots have sum $0$, and their squares have sum $2a$. So the sum over the roots is $-6a^2+0+12a^2=6a^2$. This gives $T_2f=3f$, and

$$
\ell(1+f)=(1-3+2)f=0.
$$

**The rule behind it.** An Eisenstein series of even weight $k$ satisfies $T_2E=(1+2^{k-1})E$. So the logarithm of $1+E$ is zero. A cusp form of even weight with $T_2f=a_2f$ is multiplied by $1-a_2+2^{k-1}$. The same calculation gives

| form | weight $k$ | $g(a)$ | $T_2$ | $\ell$ multiplies by |
|---|---|---|---|---|
| Eisenstein, level 3 | 1 | $a$ | 0 | 0 |
| Eisenstein, level 3 | 2 | $a^2$ | 3 | 0 |
| $E_4$ | 4 | $a^4-24a$ | 9 | 0 |
| $E_6$ | 6 | $a^6-36a^3+216$ | 33 | 0 |
| $\eta(z)^6\eta(3z)^6$ | 6 | $a^3-27$ | $-6$ | 39 |
| $\Delta$ | 12 | $a^3-27$ | $-24$ | 2073 |

(Here $\eta(z)$ is Dedekind's function, not the Hopf map.) The last line contains Ramanujan's $\tau(2)=-24$, as $2073=1+24+2^{11}$. It has been read off from the three roots of $d^3=ad+2$.

## Why this is remarkable

The factor $1-a_2+2^{k-1}$ is the reciprocal of the factor at 2 in the L-function of $f$, taken at $s=0$. Number theorists meet it in the theory of automorphic forms. Here nobody put it in. It comes out of the question how multiplication of maps differs from addition. Rezk remarks that the appearance came as a surprise and that they have no good explanation [@Rezk2006, §1.12, p. 6].

The zeros are useful. The characteristic classes of orientations are often made from Eisenstein series, and it fits that the logarithm sends these to zero. The constant terms of Eisenstein series are $\zeta(1-k)/2$ up to normalization, the same numbers that measure the [image of J](/notes/image-of-j/). Rezk names the application on p. 3: with Ando and Hopkins they used the logarithm to orient topological modular forms, the theory that [sees more of the stable stems](/notes/the-chromatic-picture/) than K-theory does.
