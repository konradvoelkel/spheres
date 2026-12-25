In motivic homotopy theory the degree of a map between spheres is not an integer but a quadratic form. The short reason: a degree is a sum over preimages, each preimage counts with an orientation, and an
orientation is a unit. Topology keeps only the sign of that unit. Algebra keeps the unit up to squares, and a sum of units up to squares is a diagonal quadratic form.

Here $k$ is a perfect field, and "form" means a nondegenerate symmetric bilinear form. Outside characteristic 2 this is the same as a quadratic form. In characteristic 2 every unit of $k$ is a square and only the rank is left. We write $\langle u\rangle$ for the form $(x,y)\mapsto uxy$ on $k$, and
$\mathrm{GW}(k)$ for the Grothendieck–Witt group, the formal differences of forms.

## A unit is an orientation

There are two circles, the usual $S^1$ and the punctured line $\mathbb{G}_m$, and $\mathbb{P}^1$ is the sphere $S^1\wedge\mathbb{G}_m$. Take the map $x\mapsto ux$ on $\mathbb{P}^1$, with $u\in k^\times$. In topology, a path from $u$ to 1 in $\mathbb{C}^\times$ shows that it is homotopic to the identity. In $\mathbb{R}^\times$ there is such a path only for $u>0$, and for
$u<0$ the degree is $-1$.

In $\mathbb{A}^1$-homotopy theory a path is a map from the affine line. A path of units is a unit of the polynomial ring $k[t]$, and these are constants. So no path of units leads from $u$ to 1, and the map may have a class of its
own. We call it $\langle u\rangle$ as well.

## Why modulo squares

The map $[x:y]\mapsto[u^2x:y]$ is the same as $[x:y]\mapsto[ux:u^{-1}y]$. This one comes from a matrix of determinant 1, which is a product of elementary matrices, and each of these is joined to the identity by scaling its entry off
the diagonal. Therefore $\langle u^2\rangle=1$, and $\langle uv^2\rangle=\langle u\rangle$.

Topology follows the same rule. Modulo squares $\mathbb{R}^\times$ is $\{\pm1\}$ and $\mathbb{C}^\times$ is trivial. The sign in the classical degree was a class modulo squares all along.

## Why forms

Degrees add up over the preimages of a point. A simple preimage $p$ with coordinates in $k$ contributes $\langle f'(p)\rangle$ ([Kass–Wickelgren 2019](/refs/#ref-KassWickelgren2019), p. 2). Now count one map twice. Let

$$
f(x)=ax-\frac bx,\qquad a,\;b,\;a+b\neq0.
$$

| Value | Preimages | Contributions |
|---|---|---|
| $a-b$ | $1$ and $-b/a$ | $\langle a+b\rangle$ and $\langle ab(a+b)\rangle$ |
| $\infty$ | $\infty$ and $0$ | $\langle a\rangle$ and $\langle b\rangle$ |

(Near $\infty$ the coordinate is $-1/x$, because $x\mapsto-1/x$ has determinant 1.) The sum does not depend on the value, as in topology. It is the class of $f$, which Cazanave reads off from a symmetric matrix that Bézout attached to $f$ ([Cazanave 2012](/refs/#ref-Cazanave2012), Theorem 3.6). So

$$
\langle a\rangle+\langle b\rangle=\langle a+b\rangle+\langle ab(a+b)\rangle.
$$

This is an identity between forms: $ax^2+by^2$ takes the value $a+b$ at $(1,1)$, and the determinant $ab$ fixes the second coefficient up to squares. Together with $\langle uv^2\rangle=\langle u\rangle$ it is the only relation needed to define $\mathrm{GW}(k)$
([Elman–Karpenko–Merkurjev 2008](/refs/#ref-ElmanKarpenkoMerkurjev2008), Theorem 4.7). So the relation between forms appears without forms being put in: all fibres of a map must give the same count.

Two things are not shown here: that every class is a combination of such $\langle u\rangle$, and that no further relation holds. Both are part of a theorem of Morel. For $n\geq2$ the homotopy classes of maps from $(\mathbb{P}^1)^{\wedge n}$ to
itself are $\mathrm{GW}(k)$ ([Morel 2012](/refs/#ref-Morel2012), ms Corollary 5.43 with Lemmas 2.9 and 2.10).
On $\mathbb{P}^1$ itself, with a base point, the class remembers slightly more: a form together with a unit that represents its determinant (ms Theorem 6.36 and Remark 6.37). There the maps $x\mapsto u^2x$ and $x\mapsto x$
have the determinants $u^2$ and 1, so they differ unless $u=\pm1$. The homotopy above does not help, since it moves the base point.

## The form on a fibre

The form can be seen without coordinates. A fibre of $f$ is a finite scheme, given by a finite-dimensional algebra $A$. The map $f$ trivializes its normal directions. By duality this gives a linear function $\varphi\colon A\to k$ for
which $\varphi(xy)$ is nondegenerate, and this form is symmetric because $A$ is commutative.
At a simple preimage $p$ with residue field $L$ separable over $k$ it is $\operatorname{Tr}_{L/k}(f'(p)\,xy)$, up to isomorphism.

For example, let $f(x)=x+1/x$ over $\mathbb{R}$. The fibre over 0 is one point, $\pm i$, with residue field $\mathbb{C}$. Here $f'(\pm i)=2$, and in the basis $1,i$ the form $\operatorname{Tr}(2xy)$ is
$\langle4\rangle+\langle-4\rangle=\langle1\rangle+\langle-1\rangle$, the same as that of the two real points over $\infty$. The rank
2 counts the complex preimages, and the signature 0 counts the real ones with their signs.

This is the general picture. Classically, the sphere spectrum is the group completion of finite sets. Over a field it is, up to motivic localization, the group completion of finite syntomic schemes whose cotangent complex is trivialized
in K-theory ([Elmanto–Hoyois–Khan–Sosnilo–Yakerson 2021](/refs/#ref-ElmantoHoyoisKhanSosniloYakerson2021), Theorem 3.5.18). If one keeps only an algebra with its form, one gets hermitian K-theory, outside characteristic 2. If one forgets the
trivialization, one gets algebraic cobordism, and from all finite flat schemes algebraic K-theory
([Hoyois–Jelisiejew–Nardin–Yakerson 2022](/refs/#ref-HoyoisJelisiejewNardinYakerson2022), Theorem 10.1). In these two $\langle u\rangle=1$, and of a form only the rank is left.

In our opinion this is the real reason: in algebra a finite set of oriented points is a commutative algebra that is its own dual, and such a duality is a symmetric form.

## Why Milnor–Witt K-theory

Since $\mathbb{G}_m$ is itself a sphere, there is more than the degree. A unit $u$ is a point of $\mathbb{G}_m$ and gives a map $[u]\colon S^0\to\mathbb{G}_m$. Over $\mathbb{C}$ topology does not see it, since $\mathbb{C}^\times$ is connected. The relations between these
maps come from the geometry of $\mathbb{G}_m$ ([Morel 2012](/refs/#ref-Morel2012), ms Lemmas 2.40 to 2.43):

- **Multiplication is not addition.** After one suspension $\mathbb{G}_m\times\mathbb{G}_m$ splits into two copies of $\mathbb{G}_m$ and $\mathbb{G}_m\wedge\mathbb{G}_m$. On the third piece multiplication is the Hopf map $\eta$. Hence
  $[uv]=[u]+[v]+\eta[u][v]$, and $\langle u\rangle=1+\eta[u]$.
- **Multiplication is commutative.** So $\eta$ does not change when the two factors are exchanged. The exchange is not $-1$, as for two circles, but $-\langle-1\rangle$. Hence $\eta(1+\langle-1\rangle)=0$. Over $\mathbb{C}$ this
  says $2\eta=0$.
- **Steinberg relation.** The map $x\mapsto(x,1-x)$ from $\mathbb{P}^1\smallsetminus\{0,1,\infty\}$ to $\mathbb{G}_m\wedge\mathbb{G}_m$ becomes trivial after one suspension. Hence $[u][1-u]=0$.

These relations, and that $\eta$ commutes with the $[u]$, define [Milnor–Witt K-theory](/techniques/milnor_witt_k_theory/). Morel's theorem says again that there are no others: $K^{MW}_n(k)$ is the group of stable maps from $S^0$ to
$\mathbb{G}_m^{\wedge n}$, for every integer $n$.

Outside characteristic 2 this group consists of pairs. One part lies in Milnor K-theory $K^M_n(k)$, which has the relations above with $\eta=0$. The other lies in $I^n(k)$, a power of the ideal of forms of even rank in the Witt ring
$W(k)=\mathrm{GW}(k)/(\langle1\rangle+\langle-1\rangle)$. Both must agree in $I^n/I^{n+1}$ ([Morel 2004](/refs/#ref-Morel2004Witt), Theorem 5.3; for $n<0$ one puts $K^M_n=0$ and $I^n=W(k)$). Inverting $\eta$ leaves
[the Witt ring](/notes/eta_inverted_sphere/). Morel sees complex geometry behind the first part and real geometry behind the second (p. 690).

## Is motivic = classical + quadratic forms + Galois?

Over $\mathbb{R}$ this is a good description of the degree. A form is given by its rank and its signature, which are the degrees on complex and on real points. In general the formula has two faults.

**It counts something twice.** Outside characteristic 2 the forms come from Galois theory. For a nonsquare $a$ the trace form of $k(\sqrt a)$ is $\langle2\rangle+\langle2a\rangle$, and for $a=2$ it is $\langle2\rangle+\langle1\rangle$ (if 2 is a square, $\langle2\rangle=\langle1\rangle$ anyway). So trace forms of field
extensions generate $\mathrm{GW}(k)$. The quotients $I^n/I^{n+1}$ of the Witt ring are the Galois cohomology groups $H^n(k,\mathbb{Z}/2)$
([Elman–Karpenko–Merkurjev 2008](/refs/#ref-ElmanKarpenkoMerkurjev2008), Fact 16.2, proved by Voevodsky and by Orlov, Vishik and Voevodsky). In homotopy theory the trace form is the Euler characteristic of the extension ([Hoyois 2014](/refs/#ref-Hoyois2014Trace), Theorem 1.9).

For a finite group $G$, Segal showed that the equivariant stable stem 0 is the Burnside ring of finite $G$-sets. A recent preprint proves the motivic analogue. Every stable map from the sphere to itself comes from finite separable extensions
decorated with units, and two combinations of these give the same map exactly when their trace forms agree ([Ormsby 2026](/refs/#ref-Ormsby2026Pi0), Theorem 1.2, for infinite perfect fields of characteristic $\neq2$).

The Galois group alone is not enough. $\mathbb{F}_3$ and $\mathbb{F}_5$ have the same one, but [their Witt rings differ](/notes/witt_ring_of_finite_fields/). One also needs its action on roots of unity, here whether $-1$ is a square.

**It leaves something out.** Over $\mathbb{C}$ there is no Galois group, and a form is only its rank. Still, motivic homotopy theory differs from topology:

- The units remain. The group of stable maps from $S^0$ to $\mathbb{G}_m$ is [$K^{MW}_1(\mathbb{C})=\mathbb{C}^\times$](/motivic-stable/f/morel_stable_zero_line/). Galois cohomology sees Milnor K-theory only modulo a prime $\ell$ different from the
  characteristic ([Voevodsky 2011](/refs/#ref-Voevodsky2011BlochKato), Theorem 6.16).
- The weights remain. Every power of $\eta$ is nonzero over $\mathbb{C}$, while $\eta^4=0$ in topology. After completion at 2 there is a class [$\tau$](/techniques/cofiber_of_tau/), and topology is what one gets by inverting it.

**What cycles add.** The units are the simplest algebraic cycles: $K^M_n(k)$ is the motivic cohomology group $H^{n,n}(k,\mathbb{Z})$
([Mazza–Voevodsky–Weibel 2006](/refs/#ref-MazzaVoevodskyWeibel2006), Theorem 5.1). The groups $H^{p,q}(k)$ are made of cycles on affine spaces over $k$
(Example 19.7 there). As a rule of thumb, maps between spheres see these cycles and not those on other varieties. How much they add depends on whether one completes.

*After completion* at a prime $\ell$ different from the characteristic, they add only weights. The group $H^{p,q}(k,\mathbb{Z}/\ell)$ is the Galois cohomology group $H^p(k,\mu_\ell^{\otimes q})$ for $p\leq q$
([Voevodsky 2011](/refs/#ref-Voevodsky2011BlochKato), Theorem 6.17, with [Mazza–Voevodsky–Weibel 2006](/refs/#ref-MazzaVoevodskyWeibel2006), Theorem 10.2) and zero for $p>q$ (Theorem 3.6 there). For the stems themselves one also
completes at $\eta$, and then there is a theorem in many cases. Let $k$ contain all $\ell$-power roots of unity. Then the completed stems are those of $\mathbb{C}$ tensored with $K^{MW}_*(k)$ over $K^{MW}_*(\mathbb{C})$, everything
completed. Those of $\mathbb{C}$ are topology with weights: the weight comes from the Adams–Novikov filtration ([Bachmann–Burklund–Xu 2025](/refs/#ref-BachmannBurklundXu2025), Theorem 1.1 and Remark 1.2). For fields of small
cohomological dimension, for instance at most 2, the Galois group with its action on roots of unity is enough for the completed stems (§1.3 there).

*Without completion* they add more. Rationally the sphere splits into motivic cohomology and the rational Witt ring. The latter is about the orderings of the field, and $\mathbb{Q}(i)$ has none
([Ananyevskiy–Levine–Panin 2017](/refs/#ref-AnanyevskiyLevinePanin2017), p. 2 and Theorem 5). In topology every stem except 0 is finite. But over $\mathbb{Q}(i)$ the stable maps from $S^1$ to $\mathbb{G}_m^{\wedge2}$ are
rationally $H^{1,2}(k,\mathbb{Q})$, which has dimension 1, the number of pairs of complex embeddings ([Ormsby–Østvær 2014](/refs/#ref-OrmsbyOstvaer2014), §8.5; Ananyevskiy–Levine–Panin, Remark 5). Over a finite field nothing is left rationally except
$\mathbb{Q}$ in degree 0 ([Röndigs–Spitzweck–Østvær 2019](/refs/#ref-RondigsSpitzweckOstvaer2019), Corollary 3.53).

We would therefore write, for spheres over a field $k$,

$$
\begin{aligned}
\text{motivic, completed at }\ell\text{ and }\eta&=\text{topology with weights}+\text{Galois},\\
\text{motivic}&=\text{topology with weights}+\text{Galois}+\text{motivic cohomology of }k.
\end{aligned}
$$

The forms belong to the Galois term. The last two terms overlap: a unit up to squares belongs to both. These are slogans and our opinion, not theorems. They do not say how the parts are glued. They are about
spheres and what is built from them, not about all varieties, and they say nothing about unstable groups or about completion at the characteristic of $k$.
