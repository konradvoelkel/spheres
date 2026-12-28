In motivic homotopy theory the degree of a map between spheres is not an integer but a quadratic form. The short reason: a degree is a sum over preimages, each preimage counts with an orientation, and an
orientation is a unit. Topology keeps only the sign of that unit. Algebra keeps the unit up to squares, and a sum of units up to squares is a diagonal quadratic form.

Here $k$ is a perfect field, and "form" means a nondegenerate symmetric bilinear form. Outside characteristic 2 this is the same as a quadratic form. We write $\langle u\rangle$ for the form $(x,y)\mapsto uxy$ on $k$, and
$\mathrm{GW}(k)$ for the Grothendieck–Witt group, the formal differences of forms. In the atlas this is the group at the origin of the [motivic stable stems](/motivic-stable/).

## A unit is an orientation

There are two circles, the usual $S^1$ and the punctured line $\mathbb{G}_m$, and $\mathbb{P}^1$ is the sphere $S^1\wedge\mathbb{G}_m$. The number of factors $\mathbb{G}_m$ in a sphere is its weight. Take the map $x\mapsto ux$ on $\mathbb{P}^1$, with $u\in k^\times$. In topology, a path from $u$ to 1 in $\mathbb{C}^\times$ shows that it is homotopic to the identity. In $\mathbb{R}^\times$ there is such a path only for $u>0$, and for
$u<0$ the degree is $-1$.

In $\mathbb{A}^1$-homotopy theory a path is a map from the affine line. A path of units is a unit of the polynomial ring $k[t]$, and these are constants. So no path of units leads from $u$ to 1, and the map may have a class of its
own. We call it $\langle u\rangle$ as well.

## Why modulo squares

The map $[x:y]\mapsto[u^2x:y]$ is the same as $[x:y]\mapsto[ux:u^{-1}y]$. This one comes from a matrix of determinant 1, which is a product of elementary matrices, and each of these is joined to the identity by scaling its entry off
the diagonal. This homotopy moves the base point, which does not matter for the degree. Therefore $\langle u^2\rangle=1$, and $\langle uv^2\rangle=\langle u\rangle$.

Topology follows the same rule: modulo squares $\mathbb{R}^\times$ is $\{\pm1\}$ and $\mathbb{C}^\times$ is trivial.

## Why forms

Degrees add up over the preimages of a point, and a simple preimage $p$ with coordinates in $k$ contributes $\langle f'(p)\rangle$ ([Kass–Wickelgren 2019](/refs/#ref-KassWickelgren2019), Propositions 14 and 15, for polynomial maps; for $\mathbb{P}^1$ they refer to Morel). Now count one map twice. Let

$$
f(x)=ax-\frac bx,\qquad a,\;b,\;a+b\neq0.
$$

| Value | Preimages | Contributions |
|---|---|---|
| $a-b$ | $1$ and $-b/a$ | $\langle a+b\rangle$ and $\langle ab(a+b)\rangle$ |
| $\infty$ | $\infty$ and $0$ | $\langle a\rangle$ and $\langle b\rangle$ |

(Near $\infty$ the coordinate is $-1/x$, because $x\mapsto-1/x$ has determinant 1.) The sum does not depend on the value, as in topology, so

$$
\langle a\rangle+\langle b\rangle=\langle a+b\rangle+\langle ab(a+b)\rangle.
$$

This is an identity between forms: $ax^2+by^2$ takes the value $a+b$ at $(1,1)$, and the determinant $ab$ fixes the second coefficient up to squares. Together with $\langle uv^2\rangle=\langle u\rangle$ it is the only relation needed
to define $\mathrm{GW}(k)$ ([Elman–Karpenko–Merkurjev 2008](/refs/#ref-ElmanKarpenkoMerkurjev2008), Theorem 4.7). The relation appears without forms being put in: all fibres of a map must give the same count.

Two things are not shown here: that every class is a combination of such $\langle u\rangle$, and that no further relation holds. Both are part of a theorem of Morel. For $n\geq2$ the homotopy classes of maps from
$(\mathbb{P}^1)^{\wedge n}$ to itself are $\mathrm{GW}(k)$ ([Morel 2012](/refs/#ref-Morel2012), Introduction, Corollary 24). On $\mathbb{P}^1$ itself the class remembers slightly more,
[a unit that represents the determinant of the form](/motivic-unstable/e/pi_2_1_of_s_2_1_sections/). There a symmetric matrix that Bézout attached to $f$ gives the class
([Cazanave 2012](/refs/#ref-Cazanave2012), Theorems 3.6 and 3.22). For our $f$ this matrix is again $\langle a\rangle+\langle b\rangle$, which confirms the count.

## The form on a fibre

The form can be seen without coordinates. A fibre of $f$ is a finite scheme, given by a finite-dimensional algebra $A$. In outline, the map $f$ trivializes its normal directions, and by duality this gives a linear function
$\varphi\colon A\to k$ for which $\varphi(xy)$ is nondegenerate, and this form is symmetric because $A$ is commutative. Eisenbud, Levine and Khimshiashvili found this form over $\mathbb{R}$, and over every field it is the local degree at a preimage
with coordinates in $k$ ([Kass–Wickelgren 2019](/refs/#ref-KassWickelgren2019), Main Theorem). At a simple preimage $p$ with residue field $L$ separable over $k$ it is $\operatorname{Tr}_{L/k}(f'(p)\,xy)$, up to isomorphism (Lemma 33 there).

For example, let $f(x)=x+1/x$ over $\mathbb{R}$. The fibre over 0 is one point, $\pm i$, with residue field $\mathbb{C}$. Here $f'(\pm i)=2$, and in the basis $1,i$ the form $\operatorname{Tr}(2xy)$ is
$\langle4\rangle+\langle-4\rangle=\langle1\rangle+\langle-1\rangle$, the same as that of the two real points over $\infty$. The rank
2 counts the complex preimages, and the signature 0 counts the real ones with their signs.

This is the general picture. In topology the infinite loop space of the sphere spectrum is the group completion of finite sets. Over a field it is, up to motivic localization, the group completion of finite syntomic schemes whose cotangent complex is trivialized
in K-theory ([Elmanto–Hoyois–Khan–Sosnilo–Yakerson 2021](/refs/#ref-ElmantoHoyoisKhanSosniloYakerson2021), Theorem 3.5.18 and the remark after it). An algebra with only its form gives hermitian K-theory, outside characteristic 2.
Without the trivialization one gets algebraic cobordism and algebraic K-theory ([Hoyois–Jelisiejew–Nardin–Yakerson 2022](/refs/#ref-HoyoisJelisiejewNardinYakerson2022), Theorem 10.1), and these do not see the
unit: there $\langle u\rangle=1$.

In our opinion this is the real reason: in algebra a finite set of oriented points is a commutative algebra that is its own dual, and such a duality is a symmetric form.

## Counting lines

The degree is a form, so everything that is counted with degrees can be counted with forms. The most famous count in geometry is that of Cayley and Salmon: on a smooth cubic surface over $\mathbb{C}$ there are 27 lines. Over $\mathbb{R}$ some of them may be missing; a real cubic surface has 3, 7, 15 or 27 real lines.

Kass and Wickelgren gave each line a form [@KassWickelgren2021, Theorem 2, p. 3]. A plane through a line $\ell$ cuts the surface in $\ell$ and a conic, and the conic meets $\ell$ in two points. The map of $\ell$ to itself that exchanges these two points has two fixed points, defined over $L(\sqrt D)$ if $\ell$ is defined over $L$. The line counts as the form $\operatorname{Tr}_{L/k}\langle D\rangle$. Then for every smooth cubic surface over a field of characteristic $\neq2$

$$
\sum_{\text{lines}}\operatorname{Tr}_{L/k}\langle D\rangle=15\,\langle1\rangle+12\,\langle-1\rangle.
$$

The rank is $15+12=27$, the number over $\mathbb{C}$. The signature is $15-12=3$, and this is a law for the real lines: those with $D=1$ minus those with $D=-1$ are always 3, while pairs of complex lines contribute $\langle1\rangle+\langle-1\rangle$. Over a finite field one can read off the discriminant and gets a rule modulo 2.

Take the surface $x^3+y^3+z^3+w^3=0$ over $\mathbb{Q}$. Three lines are rational, such as $x+y=z+w=0$. The other 24 come in 12 pairs over $\mathbb{Q}(\sqrt{-3})$. All of them have $D=1$. To see this, take the line $x=-uy$, $z=-vw$ with $u^3=v^3=1$, and $(y:w)$ as coordinates on it. The plane $b(x+uy)=a(z+vw)$ cuts out a conic which meets the line where $au^2y^2+bv^2w^2=0$. So the two points are exchanged by $(y:w)\mapsto(-y:w)$, and the fixed points $(1:0)$ and $(0:1)$ are defined wherever the line is. The sum is therefore

$$
3\,\langle1\rangle+12\,\bigl(\langle2\rangle+\langle-6\rangle\bigr).
$$

This is the form of the theorem in disguise. The numbers 2 and 6 are sums of four squares, so $4\langle2\rangle=4\langle1\rangle$ and $4\langle-6\rangle=4\langle-1\rangle$. (The example is worked out by us; the paper has it over finite fields, p. 2.)

The form can forbid what the numbers allow. No cubic surface over $\mathbb{Q}$ has 27 rational lines of which 13 have $D=1$, 12 have $D=-1$ and two have $D=3$. Rank, signature and discriminant would be right, but at the prime 3 the forms $\langle3\rangle+\langle3\rangle$ and $\langle1\rangle+\langle1\rangle$ differ [@KassWickelgren2021, p. 3].

The cubic surfaces belong to a series. A hypersurface of degree $2d-1$ in $\mathbb{P}^{d+1}$ is expected to contain finitely many lines. Levine computed the form for all of them, over a perfect field whose characteristic does not divide $2(2d-1)$: up to hyperbolic planes it is $(2d-1)!!\,\langle1\rangle$, where $(2d-1)!!=1\cdot3\cdot5\cdots(2d-1)$ [@Levine2019Euler, Example 8.2, pp. 39–40]. With the number $N$ of lines over an algebraically closed field this gives the whole form, $\frac{N+s}2\langle1\rangle+\frac{N-s}2\langle-1\rangle$ with $s=(2d-1)!!$ (we computed the $N$ from the usual formula on the Grassmannian):

| degree, in | $N$ | $s$ |
|---|---|---|
| 1 in $\mathbb{P}^2$ | 1 | 1 |
| 3 in $\mathbb{P}^3$ | 27 | 3 |
| 5 in $\mathbb{P}^4$ | 2875 | 15 |
| 7 in $\mathbb{P}^5$ | 698005 | 105 |
| 9 in $\mathbb{P}^6$ | 305093061 | 945 |

So a real quintic threefold with 2875 different complex lines has at least 15 real ones, since each of these counts for $+1$ or $-1$.

For twisted cubics, curves of degree 3, Levine and Pauli have no closed formula, but a table. For the quintic threefold $N=317206375$ and $s=765$ [@LevinePauli2022, table on p. 2]. The numbers $N$ and $s$ give the form over $\mathbb{R}$, and over every field of characteristic other than 2 and 3 in which 2 and 3 are squares.

A smaller count of the same kind: four lines in space in general position are met by exactly two lines, if the field is algebraically closed. Over another field the two may be a conjugate pair. If each of the four lines is defined over $k$, and the characteristic is not 2, the answer as a form is $\langle1\rangle+\langle-1\rangle$ [@SrinivasanWickelgren2021, Theorem 1, p. 2]. The form of a line is $\langle\lambda-\mu\rangle$, the difference of two cross-ratios: of its four points on the given lines, and of the four planes that it spans with them. So if both lines are real, they have opposite signs.

## Why Milnor–Witt K-theory

Since $\mathbb{G}_m$ is itself a sphere, there is more than the degree. A unit $u$ is a point of $\mathbb{G}_m$ and gives a map $[u]\colon S^0\to\mathbb{G}_m$. Over $\mathbb{C}$ topology does not see it, since $\mathbb{C}^\times$ is connected. The relations between these
maps come from the geometry of $\mathbb{G}_m$ ([Morel 2012](/refs/#ref-Morel2012), §2.3 of the manuscript, to Lemma 2.43):

- **Multiplication is not addition.** After one suspension $\mathbb{G}_m\times\mathbb{G}_m$ splits into two copies of $\mathbb{G}_m$ and $\mathbb{G}_m\wedge\mathbb{G}_m$. On the third piece multiplication is the Hopf map $\eta$. Hence
  $[uv]=[u]+[v]+\eta[u][v]$, and $\langle u\rangle=1+\eta[u]$.
- **Multiplication is commutative.** So $\eta$ does not change when the two factors are exchanged. The exchange is not $-1$, as for two circles, but $-\langle-1\rangle$. Hence $\eta(1+\langle-1\rangle)=0$. Over $\mathbb{C}$ this
  says $2\eta=0$.
- **Steinberg relation.** The map $x\mapsto(x,1-x)$ from $\mathbb{P}^1\smallsetminus\{0,1,\infty\}$ to $\mathbb{G}_m\wedge\mathbb{G}_m$ becomes trivial after one suspension, and it stays so if the curve first gets an extra point as base point, whose image is the base point. This second form is what we need: a unit $u\neq1$ then gives a map from $S^0$, and hence $[u][1-u]=0$. The first form alone does not give the conclusion; Hoyois points out that two early written proofs argue only for that one [@Hoyois2024MotivicSphere, Remark 4.8, p. 9]. For symbols without $\eta$, [two curves](#two-curves) prove it by hand.

These relations, and that $\eta$ commutes with the $[u]$, define [Milnor–Witt K-theory](/techniques/milnor_witt_k_theory/). Morel's theorem says again that there are no others: $K^{MW}_n(k)$ is the group of stable maps from $S^0$ to
$\mathbb{G}_m^{\wedge n}$, for every integer $n$ ([Morel 2012](/refs/#ref-Morel2012), Introduction, Corollary 25). These groups are [the zero line of the motivic stable stems](/motivic-stable/f/morel_stable_zero_line/).

Outside characteristic 2 such a group consists of pairs. One part lies in Milnor K-theory $K^M_n(k)$, which has the relations above with $\eta=0$. The other lies in $I^n(k)$, a power of the ideal of forms of even rank in the Witt ring
$W(k)=\mathrm{GW}(k)/(\langle1\rangle+\langle-1\rangle)$. Both must agree in $I^n/I^{n+1}$ ([Morel 2004](/refs/#ref-Morel2004Witt), Theorem 5.3; for $n<0$ one puts $K^M_n=0$ and $I^n=W(k)$). Inverting $\eta$ leaves
[the Witt ring](/notes/eta_inverted_sphere/), the start of the [η-periodic atlas](/eta-periodic/).

## Two curves

If one forgets $\eta$, the symbols become those of Milnor K-theory, and they live in motivic cohomology. There a finite set of points may move along a line, as the roots of a polynomial whose coefficients depend on $t$. What one has at $t=0$ equals what one has at $t=1$. Suslin and Voevodsky prove both rules for symbols in this way [@SuslinVoevodsky2000, Proposition 3.4.3, pp. 25–26].

**The rule $[ab]=[a]+[b]$.** Look at the roots of

$$
x^2-\bigl(t(a+b)+(1-t)(1+ab)\bigr)x+ab=0.
$$

At $t=1$ they are $a$ and $b$, at $t=0$ they are $ab$ and $1$. Their product is always $ab$, so no root ever becomes 0. Hence $[a]+[b]=[ab]+[1]$, and $[1]=0$.

**The rule $[a][1-a]=0$.** Now take

$$
x^3-t(a^3+1)x^2+t(a^3+1)x-a^3=0,
$$

and for each root $x$ the pair $(x,1-x)$. For $x=0$ the left side is $-a^3$, for $x=1$ it is $1-a^3$, whatever $t$ is. So the roots avoid 0 and 1 (if $a^3\neq1$). At $t=0$ the roots are the three cube roots of $a^3$, namely $a,\xi a,\xi^2a$ with $\xi^3=1$. The product of the three numbers $1-x$ is $1-a^3$, so up to elements killed by 3 the sum of the three symbols is $[a][1-a^3]$. At $t=1$ the polynomial is $(x-a^3)(x^2-x+1)$. One root gives $[a^3][1-a^3]$, which is $3\,[a][1-a^3]$; the other two are sixth roots of unity and cancel each other. Compare both ends and multiply by 3: twice the symbol $[a^3][1-a^3]$ is zero. Take $a^3$ as the new $a$, and remove the factor by passing to field extensions and back.

## Is motivic = classical + quadratic forms + Galois?

Over $\mathbb{R}$ this is a good description of the degree: a form is given by its rank and its signature, the degrees on complex and on real points. In general the formula has two faults.

**It counts something twice.** Outside characteristic 2 the forms can be built from Galois theory. For a nonsquare $a$ the trace form of $k(\sqrt a)$ is $\langle2\rangle+\langle2a\rangle$, so trace forms of field
extensions generate $\mathrm{GW}(k)$ as a group; in homotopy theory the trace form is the Euler characteristic of the extension ([Hoyois 2014](/refs/#ref-Hoyois2014Trace), Theorem 1.9). By the Milnor conjecture the quotients $I^n/I^{n+1}$ are the Galois cohomology groups $H^n(k,\mathbb{Z}/2)$
([Elman–Karpenko–Merkurjev 2008](/refs/#ref-ElmanKarpenkoMerkurjev2008), Fact 16.2, quoted there from Voevodsky and from Orlov, Vishik and Voevodsky). A recent preprint builds all of stem 0 from finite separable extensions decorated with units, where two combinations give the same map exactly when their trace forms agree
([Ormsby 2026](/refs/#ref-Ormsby2026Pi0), Theorem 1.2, for infinite perfect fields of characteristic $\neq2$).

The Galois group alone is not enough. $\mathbb{F}_3$ and $\mathbb{F}_5$ have the same one, but [their Witt rings differ](/notes/witt_ring_of_finite_fields/). One also needs its action on roots of unity, here whether $-1$ is a square.

**It leaves something out.** Over $\mathbb{C}$ there is no Galois group, and a form is only its rank. Still, motivic homotopy theory differs from topology:

- The weights remain. Every power of $\eta$ is nonzero over $\mathbb{C}$, since $K^{MW}_{-n}(\mathbb{C})=W(\mathbb{C})=\mathbb{Z}/2$, while $\eta^4=0$ in [topology](/classical-stable/stem/4/). After completion at 2 there is a
  class [$\tau$](/techniques/cofiber_of_tau/), and topology is what one gets by inverting it.
- The units remain: $K^{MW}_1(\mathbb{C})=\mathbb{C}^\times$. They are the simplest algebraic cycles, since $K^M_n(k)$ is the motivic cohomology group $H^{n,n}(k,\mathbb{Z})$, which is made of cycles on affine spaces over $k$
  ([Mazza–Voevodsky–Weibel 2006](/refs/#ref-MazzaVoevodskyWeibel2006), Theorem 5.1 and Example 19.7).

How much the cycles add depends on whether one completes.

*After completion* at a prime $\ell$ different from the characteristic, they add only weights. The group $H^{p,q}(k,\mathbb{Z}/\ell)$ is the Galois cohomology group $H^p(k,\mu_\ell^{\otimes q})$ for $p\leq q$
([Voevodsky 2011](/refs/#ref-Voevodsky2011BlochKato), Theorem 6.17, with [Mazza–Voevodsky–Weibel 2006](/refs/#ref-MazzaVoevodskyWeibel2006), Theorem 10.2), and it is zero for $p>q$ (Theorem 3.6 there). For the stems one also
completes at $\eta$. Let $k$ contain all $\ell$-power roots of unity. Then the completed stems are those of $\mathbb{C}$ tensored with $K^{MW}_*(k)$ over $K^{MW}_*(\mathbb{C})$, everything
completed, and [those of $\mathbb{C}$](/notes/bbx_alg_closed_as_over_c/) are topology with weights: the weight comes from the Adams–Novikov filtration
([Bachmann–Burklund–Xu 2025](/refs/#ref-BachmannBurklundXu2025), §1.1, Theorem 1.1 and Remark 1.2).

*Without completion* they add more. Rationally the sphere splits into motivic cohomology and the rational Witt ring ([Ananyevskiy–Levine–Panin 2017](/refs/#ref-AnanyevskiyLevinePanin2017), p. 2 and Theorem 5). The latter vanishes when
$-1$ is a sum of squares, as in $\mathbb{Q}(i)$ ([Ormsby–Østvær 2014](/refs/#ref-OrmsbyOstvaer2014), Theorem 6.2). In topology every stem except 0 is finite. But over $\mathbb{Q}(i)$ the stable maps from $S^1$ to $\mathbb{G}_m^{\wedge2}$ are
rationally $H^{1,2}(k,\mathbb{Q})$, of dimension 1, the number of pairs of complex embeddings (§8.5 there; Ananyevskiy–Levine–Panin, Remark 5; in the atlas [a family](/motivic-stable/f/dfjk_rational_stems_fields/) and a [note](/notes/motivic_serre_finiteness/)).

We would therefore write, for spheres over a field $k$:

- completed at $\ell$ and $\eta$, for fields with enough roots of unity: **motivic = topology with weights + Galois**,
- without completion: **motivic = topology with weights + Galois + motivic cohomology of $k$**.

The forms belong to the Galois term. In the second line the last two terms overlap: a unit up to squares belongs to both. These are slogans and our opinion, not theorems. They do not say how the parts are glued, and they say
nothing about unstable groups or about completion at the characteristic of $k$.
