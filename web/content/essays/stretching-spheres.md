An element of $\pi_m(S^n)$ is a map up to deformation. A deformation may stretch the sphere as much as it likes, so the group forgets all sizes. We can ask for them again: how much must a map stretch the sphere $S^m$ if it belongs to a given class? Gromov began to ask this in 1978. Some answers are simple, and some are open for groups as small as $\pi_6(S^3)=\mathbb{Z}/12$.

All spheres here have radius 1. A map is *$L$-Lipschitz* if it makes no distance more than $L$ times longer.

## Degree and Hopf invariant

A map $S^m\to S^m$ of degree $d$ covers the sphere $|d|$ times. If it is $L$-Lipschitz, volumes grow at most by $L^m$. Hence $|d|\leq L^m$.

For the Hopf invariant the exponent is not the dimension of the sphere, but one more. If $n$ is even and $f\colon S^{2n-1}\to S^n$ is $L$-Lipschitz, then

$$
|H(f)|\leq C_n\,L^{2n},
$$

and up to the constant nothing better is true. This is a theorem of Gromov [@Guth2013Areas, p. 2].

One can see where the $2n$ comes from (this is our example). Take the Hopf map $\eta\colon S^3\to S^2$ and then a map of degree $d$ from $S^2$ to itself. The second map can be chosen with a constant of about $\sqrt d$. But the Hopf invariant is quadratic: the composite has Hopf invariant $d^2$, so $L\approx\sqrt d$ gives $L^4$. Thus the Hopf invariant $10\,000$ costs only a stretching by a factor of the order of 10.

In $\pi_3(S^2)=\mathbb{Z}$ the number of elements with an $L$-Lipschitz map therefore grows like $L^4$, and in $\pi_2(S^2)=\mathbb{Z}$ like $L^2$. Gromov proved that for every simply connected compact manifold the growth is at most polynomial [@BerdnikovManin2022, p. 2].

## Shrinking volumes

The elements of finite order leave no trace in this growth. For them another measure is better. The *$k$-dilation* of a map is the largest factor by which it stretches $k$-dimensional volumes. For $k=1$ it is the Lipschitz constant. A map can stretch strongly in one direction and shrink in the others; then its 1-dilation is large and its 3-dilation may be tiny.

If the 1-dilation is less than 1, the map is not onto, and so it can be contracted. Tsui and Wang proved that also a 2-dilation less than 1 makes a map $S^m\to S^n$ contractible, if $m,n\geq2$. For 3 this is false: there are maps $S^4\to S^3$ in the class of $\eta$ whose 3-dilation is as small as one likes [@Guth2013Areas, p. 1].

**Theorem** (Guth) [@Guth2013Areas, Main Theorem, p. 1]. Let $m\geq4$. The nonzero element $\eta$ of $\pi_m(S^{m-1})=\mathbb{Z}/2$ has maps with arbitrarily small $k$-dilation if and only if $k>\frac{m+1}2$.

One half is a construction, and it works for every class in $\pi_m(S^n)$ with $m>n$ and every $k>\frac{m+1}2$. The other half needs something that recognizes $\eta$, and here the [Steenrod squares](/notes/hopf-fibrations/) come in: if a square is nonzero on the space $S^n\cup_fD^{m+1}$, then the $k$-dilation of $f$ has a positive lower bound for every $k\leq\frac{m+1}2$. So $\eta$, $\nu$ and $\sigma$ resist being shrunk in these dimensions, for the same reason for which one can prove that they are not zero.

## Small groups

Suspensions can be shrunk further than other maps: if $\alpha$ in $\pi_m(S^n)$, $m>n$, is a suspension, there are maps with arbitrarily small $n$-dilation [@Guth2013Areas, Proposition 1.1, p. 3]. Together with the theorem this decides some small groups. In the table *yes* means that arbitrarily small $k$-dilation is possible, *no* that it is not [@Guth2013Areas, pp. 67–68]. For $k=2$ the answer is always *no*, and for $k>n$ there is nothing to ask.

| group | elements | $k=3$ | $k=4$ | $k=5$ |
|---|---|---|---|---|
| $\pi_4(S^3)=\mathbb{Z}/2$ | $\eta$ | yes | – | – |
| $\pi_5(S^3)=\mathbb{Z}/2$ | $\eta^2$ | yes | – | – |
| $\pi_6(S^3)=\mathbb{Z}/12$ | the element of order 2 | yes | – | – |
| $\pi_6(S^3)=\mathbb{Z}/12$ | the 10 others | **open** | – | – |
| $\pi_5(S^4)=\mathbb{Z}/2$ | $\eta$ | no | yes | – |
| $\pi_6(S^4)=\mathbb{Z}/2$ | $\eta^2$ | **open** | yes | – |
| $\pi_7(S^4)=\mathbb{Z}\oplus\mathbb{Z}/12$ | infinite order | no | no | – |
| $\pi_7(S^4)=\mathbb{Z}\oplus\mathbb{Z}/12$ | the element of order 2 | yes | yes | – |
| $\pi_7(S^4)=\mathbb{Z}\oplus\mathbb{Z}/12$ | the 10 other elements of finite order $>1$ | **open** | yes | – |
| $\pi_6(S^5)=\mathbb{Z}/2$ | $\eta$ | no | yes | yes |
| $\pi_7(S^5)=\mathbb{Z}/2$ | $\eta^2$ | **open** | yes | yes |
| $\pi_8(S^5)=\mathbb{Z}/24$ | $12\nu=\eta^3$ | **open** | yes | yes |
| $\pi_8(S^5)=\mathbb{Z}/24$ | other nonzero even multiples of $\nu$ | **open** | **open** | yes |
| $\pi_8(S^5)=\mathbb{Z}/24$ | odd multiples of $\nu$ | no | no | yes |

The classes that can be shrunk in dimension $k$ form a subgroup $V_k$ of $\pi_m(S^n)$, and $V_2\subseteq V_3\subseteq\dots\subseteq V_n$ is a filtration of the homotopy group [@Guth2013Areas, p. 68]. It does not depend on the metrics. Like the filtrations by the [Adams spectral sequence](/notes/reading-an-ext-chart/) and by the [sphere of origin](/notes/from-unstable-to-stable/) it puts the elements in an order from simple to complicated, but it comes from geometry. Whether it is related to the others beyond the cases above is not known to us. The open entries are [an open problem of the atlas](/open/#problem-small_dilation_of_homotopy_classes).

## How long does a contraction take?

Now let $f\colon S^m\to S^n$ be a map that can be contracted, and $L$-Lipschitz. The contraction is a map from the ball $D^{m+1}$. How much must it stretch? The usual construction step by step gives a tower of exponentials, as Gromov pointed out [@ChambersManinWeinberger2018, p. 3]. Chambers, Manin and Weinberger found a contraction for which the bound is quadratic in $L$ [@ChambersManinWeinberger2018, Theorem 1.2 and the text after it, p. 2]. Berdnikov and Manin made it linear: there is a contraction with constant at most $C(L+1)$, where $C$ depends only on $m$ and $n$ [@BerdnikovManin2022, Theorem A (iii), p. 3, and the list of examples after it].

So a contractible map can be contracted without much more stretching than it has already. Neither paper gives an estimate for its constant. For the one in the quadratic bound Chambers, Manin and Weinberger expect that this needs a geometric understanding of the homotopy groups of spheres [@ChambersManinWeinberger2018, p. 3].
