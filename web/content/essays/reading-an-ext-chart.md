An Ext chart is a list of candidates. Each circle in a stem $n>0$ can contribute one factor 2 to the order of the 2-primary part of $\pi^s_n$, and the lines show part of the multiplication. To get the group one does three
things: remove the circles that cancel by differentials, read what is left along the vertical lines, and ask whether a product is hidden. Here we do this on [the classical chart](/ext/classical/#chart-0) for the stems 0 to 20.
Another page explains [spectral sequences in plain words](/ext/explainer/).

## The signs

- **Position.** The stem $n$ runs across, the Adams filtration $f$ upwards. A map has filtration at least $f$ if it is a composite of $f$ maps that are zero in mod 2 cohomology.
- **Circles.** The circles at one place are a basis of an $\mathbb{F}_2$-vector space. Several stand side by side, as at stem 15, filtration 5.
- **Lines.** Upright: multiplication by $h_0$. One stem on and one up: by $h_1$. Three stems on and one up, thin: by $h_2$. These classes stand for $2$, $\eta$ and $\nu$. Products with other
  classes, such as $h_3\cdot h_3=h_3^2$, are not drawn.
- **Two lines of one kind from a circle** mean that the product is a sum.
- **The grey steps** are [the edge](/ext/classical/#edge): above them there is nothing.
- **The arrow over stem 0** says that the column goes on without end. It is the 2-completion of $\pi^s_0=\mathbb{Z}$.

The classical chart shows the $E_2$ page only, without differentials. These are drawn on the chart of [the cofibre of $\tau$](/ext/mod-tau/#chart-0), where $d_2$ is orange, $d_3$ blue and dashed, $d_4$ black and dotted: a $d_r$ goes one stem back and $r$ up.
That chart belongs to a different spectrum, and what it says about the sphere needs an argument.

## Up to stem 13: count the circles

In the stems 1 to 13 no circle cancels: the number of circles is the exponent of 2 in [the known order](/classical-stable/). A circle $x$ that survives stands for ("detects") elements of the stem, and $h_0x$, if it survives too, detects twice such an element [@Ravenel2003, Lemma 3.1.3]. So a
column of circles is read as a cyclic group. Stem 7 is a column of four, from $h_3$ to $h_0^3h_3$, and the 2-primary part of $\pi^s_7=\mathbb{Z}/240$ is $\mathbb{Z}/16$. Stem 8 has two circles without a vertical line, $h_1h_3$ and $c_0$, and the
group is $(\mathbb{Z}/2)^2$.

## Stems 14 and 15: a differential that has to be there

Stem 14 has five circles: $h_3^2$ and $h_0h_3^2$, and the column $d_0$, $h_0d_0$, $h_0^2d_0$. The class $h_3$ detects the Hopf map $\sigma\in\pi^s_7$, so $h_3^2$ detects $\sigma^2$, and $h_0h_3^2$, if it survived, would detect $2\sigma^2$. But the product
of stable stems is graded commutative [@Hatcher2002, Proposition 4.56]. As 7 is odd, $\sigma^2=-\sigma^2$, so $2\sigma^2=0$. Thus $h_0h_3^2$ does not survive. It supports no differential, being $h_0$ times a class that
survives [@Ravenel2003, Lemma 3.1.3]. So it is hit, by a differential from stem 15 and at least two rows further down, that is, filtration at most 1. The
only circle there is $h_4$. Hence
$$
d_2(h_4)=h_0h_3^2 .
$$
This short argument is well known; Ravenel argues differently [@Ravenel2003, p. 144].

The other differentials come from the literature. The first four rows are listed by Ravenel [@Ravenel2003, Corollary 4.4.50] and Isaksen [@Isaksen2019StableStems, Tables 8 and 20]. The last two follow by
multiplying with $h_0$ and $h_1$.

| Differential | From stem | To stem |
|---|---|---|
| $d_2(h_4)=h_0h_3^2$ | 15 | 14 |
| $d_3(h_0h_4)=h_0d_0$ | 15 | 14 |
| $d_2(e_0)=h_1^2d_0$ | 17 | 16 |
| $d_2(f_0)=h_0^2e_0$ | 18 | 17 |
| $d_3(h_0^2h_4)=h_0^2d_0$ | 15 | 14 |
| $d_2(h_1e_0)=h_1^3d_0$ | 18 | 17 |

Each differential removes the circles at both ends. What is left:

| Stem | Circles | Removed | Left | 2-primary part |
|---|---|---|---|---|
| [14](/classical-stable/stem/14/) | 5 | 3 | $h_3^2$; $d_0$ | $(\mathbb{Z}/2)^2$ |
| [15](/classical-stable/stem/15/) | 9 | 3 | column of five from $h_0^3h_4$; $h_1d_0$ | $\mathbb{Z}/32\oplus\mathbb{Z}/2$ |
| [16](/classical-stable/stem/16/) | 3 | 1 | $h_1h_4$; $Pc_0$ | $(\mathbb{Z}/2)^2$ |
| [17](/classical-stable/stem/17/) | 7 | 3 | $h_1^2h_4$; $h_0e_0$; $Ph_1c_0$; $P^2h_1$ | $(\mathbb{Z}/2)^4$ |
| [18](/classical-stable/stem/18/) | 6 | 2 | column of three from $h_2h_4$; $P^2h_1^2$ | $\mathbb{Z}/8\oplus\mathbb{Z}/2$ |
| [19](/classical-stable/stem/19/) | 4 | 0 | $c_1$; column of three from $P^2h_2$ | $\mathbb{Z}/2\oplus\mathbb{Z}/8$ |
| [20](/classical-stable/stem/20/) | 3 | 0 | column of three from $g$ | $\mathbb{Z}/8$ |

The count agrees with the known orders, so no further differential is possible here. The groups also use that no multiplication by 2 is hidden here (see below). Note $h_0e_0$ in stem 17: it lies in the middle of a column, but the circles above it are hit and the one below it supports a differential.

## A circle is not an element

An element is determined by its circle only up to elements of higher filtration. In stem 14 the circle $h_3^2$ stands for both $\sigma^2$ and $\sigma^2+\kappa$, where $\kappa$ is detected by $d_0$. The first is killed by $\eta$ and the second is not [@Isaksen2019StableStems, §4.1.1].

Names are ambiguous where circles share a place. In stem 15 two vertical lines leave [$h_0^3h_4$](/ext/classical/#c-15-4), to $h_1d_0$ and to the circle labelled $h_0^4h_4$. So the product $h_0\cdot h_0^3h_4$ is the
sum of the two, and the second circle is, strictly, $h_0^4h_4+h_1d_0$. This is why an $h_1$-line leaves it, although $h_0h_1=0$. See [how far a name can be trusted](/ext/classical/#names).

## A product the chart does not show

Take a generator $\rho$ of the $\mathbb{Z}/32$ in stem 15, detected by $h_0^3h_4$. No $h_1$-line leaves this circle, since $h_1h_0=0$. But $\eta\rho$ is nonzero,
detected by $Pc_0$ [@Ravenel2003, Corollary 4.4.50; @Isaksen2019StableStems, Table 29], in filtration 7 and not 5. This is a *hidden extension*: a zero product of circles says only that the product of the elements lies in higher filtration than expected.

The product $\eta(\sigma^2+\kappa)$ above is not counted as one, since the line from $d_0$ to $h_1d_0$ already shows it. If elements of several circles have products with the same target, only the circle of highest filtration
counts [@Isaksen2019StableStems, Definition 4.1.2].

In this sense, and over $\mathbb{C}$, $\eta\rho$ is the only hidden multiplication by $2$, $\eta$ or $\nu$ that begins and ends in the stems 0 to 20 [@Isaksen2019StableStems, Propositions 4.1.14, 4.1.19 and 4.1.24]. Ravenel's list for the classical stems has the same
single entry in this range [@Ravenel2003, Corollary 4.4.50]. The first hidden multiplication by 2 is in [stem 23](/classical-stable/stem/23/) [@Isaksen2019StableStems, Proposition 4.1.14 and Table 27; @Ravenel2003, Corollary 4.4.50].
There $h_2g$ and $h_0h_2g$ look like a $\mathbb{Z}/4$, but $\nu\bar\kappa$ has order 8, because
$4\nu\bar\kappa=\eta^3\bar\kappa\neq0$.

## What to take from a chart

- The number of circles in a stem $n>0$ bounds the order.
- A vertical line between surviving circles is a multiplication by 2. A missing line alone proves nothing.
- The page of each stem names [its elements, circles and sources](/classical-stable/stem/18/#generators).
