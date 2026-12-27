How can one compute a motivic stable stem over a general field $k$? The [slice filtration](/techniques/slice_spectral_sequence/) cuts the sphere into pieces whose homotopy groups are motivic cohomology groups of $k$, with
coefficients taken from topology. If we sort the groups $\pi_{s,w}$ by the *line* $r=s-w$, line $r$ sees only a small part of these coefficients. The differentials are given by the same operations over every field. So the first lines can be computed for all fields of characteristic 0 at once.

We write $H^{i,j}(k;A)$ for motivic cohomology, $h^{i,j}$ for $A=\mathbb{Z}/2$, and $K^M_n$ for Milnor K-theory. Here $H^{n,n}(k;\mathbb{Z}/m)=K^M_n(k)/m$, and $H^{i,j}=0$ for $i>j$
[@MazzaVoevodskyWeibel2006, Theorems 3.6 and 5.1]. In characteristic $p>0$ all statements about slices and
about lines 1 and 2 are about the sphere with $p$ inverted.

## What a slice of the sphere is

The slice tower is a Postnikov tower that counts suspensions by $\mathbb{P}^1$ only. Take the $q$-fold $\mathbb{P}^1$-suspensions of the suspension spectra of smooth schemes, and
everything that can be built from them by cofibre sequences and sums. Let $f_qE\to E$ be the best approximation of $E$ by such a spectrum. The slice $s_qE$ is the cofibre of $f_{q+1}E\to f_qE$ [@Voevodsky2002, §2, Theorem 2.2].

The [zeroth slice of the sphere](/open/#problem-voevodsky_zero_slice) is the spectrum $\mathbf{M}\mathbb{Z}$ of motivic cohomology, and every other slice is a module over it [@RondigsSpitzweckOstvaer2019, Theorem 2.7]. Bachmann and Elmanto have a proof that says why it is the integers [@BachmannElmanto2019, Theorem 4.1, p. 6]. The sphere is [made of finite sets of points](/notes/why-quadratic-forms/#the-form-on-a-fibre) with a framing. The sets of $d$ points form a space, a Hilbert scheme, for each $d$, and each of these spaces is rational: up to smaller pieces it is an affine space. The zeroth slice does not see smaller pieces, and an affine space is a point. So of a set of points only the number $d$ is left. The other slices were
[conjectured by Voevodsky](/open/#problem-voevodsky_slices_of_the_sphere). Levine wrote out a proof [@Levine2014, §8]; over all fields

$$
s_q(\mathbb{1})\simeq\bigvee_{f\geq0}\Sigma^{2q-f,q}\,\mathbf{M}\big(\mathrm{Ext}^{f,2q}_{MU_*MU}(MU_*,MU_*)\big)
$$

[@RondigsSpitzweckOstvaer2019, Theorem 2.12]. The Ext groups are the $E_2$ page of the classical Adams–Novikov spectral sequence, with filtration $f$ and stem $2q-f$. The field enters
only through its motivic cohomology.

## What a line sees

A group $A=\mathrm{Ext}^{f,2q}$ contributes $H^{i,j}(k;A)$ to $\pi_{s,w}$, with $i=2q-f-s$ and $j=q-w$. So

$$
j-i=(s-w)-(q-f).
$$

This is negative if $q-f>r$. So line $r$ sees only the groups with $q-f\leq r$ (our reading of the formula). The first ones are, by [@RondigsSpitzweckOstvaer2024, proof of Lemma 5.2],

| $q-f$ | generators | classical stems |
|---|---|---|
| 0 | $1,\ \alpha_1,\ \alpha_1^2,\ \dots$, of order 2 except for $1$ | $0,1,2,\dots$ |
| 1 | $\alpha_2$, of order 12 | 3 |
| 2 | $\alpha_3,\ \alpha_1\alpha_3,\ \dots$ and $\beta_{2/2}$, of order 2 | $5,6,\dots$ and 6 |

(At the prime 3 the class $\alpha_2$ is usually called $\alpha_1$.) Here $\alpha_1$ detects $\eta$, $\alpha_2$ detects $\nu$ and $\beta_{2/2}$ detects $\nu^2$.

## Line 0: forms, slice by slice

Line 0 sees only the powers of $\alpha_1$. In $\pi_{0,0}$ they give

$$
\mathbb{Z},\quad K^M_1(k)/2,\quad K^M_2(k)/2,\quad\dots
$$

and no differential changes this if the characteristic is not 2 [@RondigsSpitzweckOstvaer2019, Theorem 4.7]. The [group $\pi_{0,0}$ itself](/notes/why-quadratic-forms/) is $\mathrm{GW}(k)$, and for perfect $k$ of characteristic $\neq2$ the image of $f_q$ in it is $I^q$, the power of the
augmentation ideal $I$ [@Levine2013, Theorem 2]. So the slices sort a quadratic form by its rank, its discriminant, and so on.

Over $\mathbb{R}$ one sees what can go wrong. There $\mathrm{GW}(\mathbb{R})=\mathbb{Z}\oplus I$ with $I\cong\mathbb{Z}$ and $I^q=2^{q-1}I$ for $q\geq1$ [@Levine2013, Remarks 1, item 2]. The slices give $\mathbb{Z},\mathbb{Z}/2,\mathbb{Z}/2,\dots$ and put together they give $\mathbb{Z}\oplus\mathbb{Z}_2$, with
the 2-adic integers, and not $\mathbb{Z}\oplus\mathbb{Z}$ (our own step: this is the limit of the groups $\mathrm{GW}(\mathbb{R})/I^q$, and there is no $\lim^1$ term, because each slice contributes a finite group to $\pi_{1,0}$).

## What the slices converge to

- **Every field.** The slices converge, conditionally in the sense of Boardman, to the completion $\mathbb{1}^\wedge_\eta$ of the sphere at $\eta$ [@RondigsSpitzweckOstvaer2019, Theorem 3.50 and (1.3)].
- **Perfect fields of finite cohomological dimension.** The filtration on each group $\pi_{s,w}(\mathbb{1})(k)$ is finite [@Levine2013, Theorem 4]. This covers $\mathbb{C}$ and the finite fields of odd characteristic, but not $\mathbb{R}$ and $\mathbb{Q}$. See also
  [Voevodsky's conjecture](/open/#problem-voevodsky_slice_convergence).
- **Lines 1 and 2.** In characteristic $\neq2$ the map $\pi_{s,w}(\mathbb{1})\to\pi_{s,w}(\mathbb{1}^\wedge_\eta)$ is an isomorphism for $s-w=1$
  [@RondigsSpitzweckOstvaer2019, Corollary 5.2] and for $s-w=2$ [@RondigsSpitzweckOstvaer2024, Theorem 5.7].

One reason for the last point: the [sphere with $\eta$ inverted](/notes/eta-is-not-nilpotent/) has no homotopy on these two lines [@RondigsSpitzweckOstvaer2019, Theorem 5.1].

## Line 1: how 24 is put together

From here on the characteristic is not 2. Line 1 sees the powers of $\alpha_1$ once more, now with $i=j-1$, and the class $\alpha_2$ with $i=j$. The first differential takes $\alpha_1^{q-3}\alpha_3$ to $\tau\alpha_1^{q+1}$ for $q\geq3$, plus other terms
[@RondigsSpitzweckOstvaer2019, Lemma 4.1]. Here $\tau$ is the generator of $h^{0,1}=\mu_2(k)$, and multiplication by it is an isomorphism $h^{j,j}\to h^{j,j+1}$ (Remark 4.5 there). So on line 1 everything in the slices $q\geq4$ is hit [@RondigsSpitzweckOstvaer2019, p. 45, after Remark 4.9]. On line 0, where $i=j$, nothing
is hit [@RondigsSpitzweckOstvaer2019, Lemma 4.4 and Theorem 4.7]: $\eta^4$ survives, but $\tau\alpha_1^4$ does not. This is the motivic form of [$\eta^4=0$ in topology](/notes/what-tau-is/).

What survives comes from the slices 0 to 3 [@RondigsSpitzweckOstvaer2019, proof of Theorem 5.5]. Slice 0 contributes $H^{-1-w,-w}(k;\mathbb{Z})$, which is zero for $w\geq-1$. The others give, for two groups in characteristic 0:

| slice | detected there | $\pi_{3,2}$ | $\pi_{1,0}$ | $\pi_{1,0}$ over $\mathbb{R}$ |
|---|---|---|---|---|
| 1 | $\eta_{\mathrm{top}}$ | 0 | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ |
| 2 | $\nu$ | $\mathbb{Z}/12$ | $K^M_2/12$ | $\mathbb{Z}/2$ |
| 2 | $\eta\eta_{\mathrm{top}}$ | 0 | $K^M_1/2$ | $\mathbb{Z}/2$ |
| 3 | $12\nu=\eta^2\eta_{\mathrm{top}}$ | $\mathbb{Z}/2$ | $12K^M_2/24K^M_2$ | 0 |

(The values and the form of the last row are our evaluation of the general formulas.) The rows for $\nu$ and $12\nu$ together form $K^M_{2-w}/24$. The other rows, with slice 0, form the image in [hermitian K-theory](/techniques/hermitian_k_theory/). This is the exact
sequence of [the first stem](/motivic-stable/f/rso_first_stem/); [another essay](/notes/the-base-field/) follows it through several fields. Over $\mathbb{R}$ we get 8 elements, as in [the atlas](/motivic-stable/e/motivic_stable_pi_1_0_r/).

So the 24 appears as $12\cdot2$. In topology it is the same: $\pi^s_3=\mathbb{Z}/24$ has $\mathbb{Z}/12$ in Adams–Novikov filtration 1 and $\mathbb{Z}/2$, generated by $\eta^3$, in filtration 3
[@RondigsSpitzweckOstvaer2024, proof of Lemma 5.9]. The slices do not say whether
[$\pi_{3,2}$](/motivic-stable/e/motivic_stable_pi_3_2/) is $\mathbb{Z}/24$ or $\mathbb{Z}/12\oplus\mathbb{Z}/2$. The proof decides this by complex or étale realization, comparing with the known $\pi^s_3$. So the [classical 24](/notes/why-24/) is an input of the theorem.

## Line 2

In slice 4, $\beta_{2/2}$ gives $K^M_{4-w}/2$, the multiples of $\nu^2$. And $\alpha_2$ now contributes with $i=j-1$. In characteristic 0 the kernel of the map to hermitian K-theory is
$H^{1-w,2-w}(k)/24\oplus K^M_{4-w}(k)/2$ [@RondigsSpitzweckOstvaer2024, Theorem 1.2].

In weight 1 the first summand is zero, since $H^{0,1}(k;\mathbb{Z})=0$. The 24 is now in the image: [$\pi_{3,1}$](/motivic-stable/e/motivic_stable_pi_3_1/) maps to the group $k^\times$ of hermitian K-theory, and the image
consists of the 24th roots of unity. The sequence splits:

$$
\pi_{3,1}(\mathbb{1})\cong K^M_3(k)/2\oplus\mu_{24}(k)
$$

[@RondigsSpitzweckOstvaer2024, §1, after Theorem 1.2]. Why $\mathbb{Z}/24$ in weight 2 becomes $\mu_{24}$ in weight 1 is discussed in [What a weight is](/notes/what-a-weight-is/).

## Seventeen conjectures

The slices were introduced in a lecture of 1998 that was printed in 2002 under the title *Open problems* [@Voevodsky2002]. It contains seventeen numbered conjectures. A list of what became of those we have followed up:

| No. | Statement (p.) | Today |
|---|---|---|
| 5 | $s_q(\mathrm{MGL})=\Sigma^q_TH_{MU_{2q}}$ (10) | proved over fields, with the characteristic inverted [@Hoyois2015, (8.6), p. 34]; over every scheme in a recent preprint [@BachmannHopkins2026Characteristic, Theorem 7.3] |
| 7 | $s_0(\mathrm{KGL})=H\mathbb{Z}$ (11) | Levine: the layers of K-theory over a perfect field are motivic cohomology [@Levine2008, Theorem 6.4.2] |
| 9 | the slices of the sphere (12) | [proved over fields](/open/#problem-voevodsky_slices_of_the_sphere), with the characteristic inverted; without that by a recent preprint and a step of ours |
| 10 | $s_0(\mathbb{1})=H\mathbb{Z}$ (12) | [proved](/open/#problem-voevodsky_zero_slice) |
| 12, 17 | weight 0 of $H\mathbb{Z}$, and change of the base (16, 32) | proved, if $H\mathbb{Z}$ is defined as $s_0(\mathrm{KGL})$ [@BachmannElmantoMorrow2025, Remark 1.7] |
| 13 | the slices converge for finite spectra (23) | [false as stated](/open/#problem-voevodsky_slice_convergence), true over many fields |
| 15 | the slices of $\mathrm{MGL}$ converge (26) | proved in finite dimension, false in infinite dimension, by a recent preprint [@Chen2026RigidHomotopy, Theorem 1.5] |
| 16 | desuspension by $\mathbb{G}_m$ respects the filtration (31) | proved over infinite perfect fields [@Levine2008, Theorem 7.4.2] |

(That Levine's statements are the Conjectures 7 and 16 is our reading.) For the others, 1 to 4, 6, 8, 11 and 14, we have not looked up the state of today. One remark of the lecture needs a [correction](/corrections/voevodsky_2002_filtration_of_gw/): the powers that filter $\mathrm{GW}(k)$ are those of the ideal of rank 0.

## Where the method stops

The slices of the sphere contain the whole Adams–Novikov $E_2$ page, which nobody knows completely. On a single line the work lies in the differentials and the extensions. Over $\mathbb{C}$, after completion, other methods reach [much further](/notes/what-tau-is/).
