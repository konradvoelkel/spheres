Complex points with conjugation turn a motivic sphere over $\mathbb{R}$ into a $C_2$-equivariant sphere $S^{s,w}$ with the same two [indices](/notes/what-a-weight-is/). After completion the map $\pi_{s,w}(\mathbb{1}_{\mathbb{R}})\to\pi^{C_2}_{s,w}$ is an isomorphism in low weights, for
$2w-s<5$ with one exception. In higher weights there are equivariant classes that do not come from $\mathbb{R}$. They stem from a part of equivariant cohomology that varieties do not have, the *negative cone*.

## The stem 0

The integral [$C_2$-equivariant](/c2-stable/) groups are those of Araki and Iriye [@ArakiIriye1982, Theorem 7.6]. The [motivic](/motivic-stable/?base=R) ones are completed at 2 (see below). Those in the weights $-2$ to $0$ are due to Dugger and Isaksen
[@DuggerIsaksen2017MW, §8.2 to §8.6 and Figure 4]; $\mathbb{Z}_2$ denotes the 2-adic integers.

| $w$ | $\pi_{0,w}$ over $\mathbb{R}$, completed | $\pi^{C_2}_{0,w}$ | generator of infinite order |
|---|---|---|---|
| $-2$ | [$\mathbb{Z}_2\oplus\mathbb{Z}/2$](/motivic-stable/?base=R#cell=_.0.-2) | [$\mathbb{Z}\oplus\pi^s_2$](/c2-stable/#cell=_.0.-2) | $\omega_1$ |
| $-1$ | [$(\mathbb{Z}/2)^2$](/motivic-stable/?base=R#cell=_.0.-1) | [$\mathbb{Z}/2\oplus\pi^s_1$](/c2-stable/#cell=_.0.-1) | |
| $0$ | [$\mathbb{Z}_2^2$](/motivic-stable/e/motivic_stable_pi_0_0_r/) | [$\mathbb{Z}\oplus\pi^s_0$](/c2-stable/#cell=_.0.0) | $1$ and $\omega_0$ |
| $1$ | $0$ | [$0$](/c2-stable/#cell=_.0.1) | |
| $2$ | $0$ | [$\mathbb{Z}$](/c2-stable/#cell=_.0.2) | $\omega_{-1}$ |
| $3$ | $0$ | [$\mathbb{Z}/2$](/c2-stable/#cell=_.0.3) | |

Here $\omega_n$ has weight $-2n$ and underlying degree 2, and $\omega_0$ is the class of the $C_2$-set $C_2$ in the Burnside ring. The columns agree up to weight 1. The motivic groups end there, since $\pi_{s,w}=0$ [for $s<w$](/motivic-stable/r/motivic_stable_vanishing/). The equivariant ones go on, and apart from the summand $\pi^s_{-w}$ and the cell $w=1$ they alternate between $\mathbb{Z}$ and $\mathbb{Z}/2$.

The class $\omega_{-1}$ is a familiar map. Let $C_2$ act on $S^{2,2}=\mathbb{C}\cup\{\infty\}$ by $z\mapsto-z$. The quotient is the sphere $S^{2,0}$ with trivial action, and the quotient map is $z\mapsto z^2$. It represents $\omega_{-1}$ and has underlying degree 2
[@BelmontXuZhang2022, proof of Lemma 3.9].

## What happened to τ

[Over $\mathbb{C}$](/notes/what-tau-is/) the completed $\pi_{0,-1}$ contains $\tau$, which becomes the identity in topology. A class of this kind would have underlying degree 1. In both columns the groups of weight $-1$ are finite, so there is none. In every even weight $w\neq0$ the classes of infinite order
have even degree, and $\omega_{-w/2}$ has degree 2 [@BelmontXuZhang2022, Theorem 1.1 and Propositions 3.6 and 3.8]. So $\omega_1$ behaves like "$2\tau^2$", although there is no $\tau^2$.

The [ρ-Bockstein spectral sequence](/techniques/rho_bockstein_spectral_sequence/) shows the same algebraically. Here $\rho\in\pi_{-1,-1}$ is the inclusion $\{\pm1\}\to\mathbb{G}_m$, equivariantly the inclusion of the fixed points $S^{0,0}\to S^{1,1}$. The first differentials are

$$
d_1(\tau)=\rho h_0,\qquad d_2(\tau^2)=\rho^2\tau h_1
$$

[@DuggerIsaksen2017MW, Proposition 3.2]. So $\tau$ and $\tau^2$ do not survive, but $\tau^2h_0$ does, and it detects $\omega_1$ [@BelmontXuZhang2022, Proposition 3.6].

Dividing by $\rho$ brings $\tau$ back. After completion the cofibre of $\rho$ over $\mathbb{R}$ has the homotopy groups of the sphere [over $\mathbb{C}$](/motivic-stable/?base=C) [@BelmontIsaksen2022, Theorem 3.4]. The equivariant cofibre of $\rho$ has the classical stems instead, which one gets from those groups by inverting $\tau$ [@BehrensShah2020, Corollary 1.9 and the lines after it]. If one inverts $\rho$, both
sides become the classical stems $\pi^s_{s-w}$ [@BehrensShah2020, Theorems 1.2 and 1.5]. In short, the theories agree where $\rho$ is inverted. Where $\rho$ is completed, the equivariant one arises by inverting powers of $\tau$, which exist on the cofibres of the powers of $\rho$ [@BehrensShah2020, Theorems 1.5, 1.10 and 1.11].

## The range

**Theorem** (Belmont, Guillou, Isaksen). *Complete the motivic groups at $2$ and $\eta$, and the equivariant ones correspondingly at $2$. Then $\pi_{s,w}(\mathbb{1}_{\mathbb{R}})\to\pi^{C_2}_{s,w}$ is an isomorphism for $2w-s<5$, except in the cell $(0,2)$, and injective for $2w-s=5$*
[@BelmontGuillouIsaksen2020, Theorem 1.1].

Over $\mathbb{R}$ this is simply the 2-completion; completing at $\eta$ adds nothing [@HuKrizOrmsby2011, Theorem 1 and p. 575]. It can change a group a lot: $\pi_{-1,-1}$ is uncountable [@DuggerIsaksen2017, §1 and §1.3], while its completion is $\mathbb{Z}_2$.

Where does the 5 come from? The mod 2 homology of a point is $\mathbb{F}_2[\tau,\rho]$ over $\mathbb{R}$. Equivariantly there is also a dual copy, the negative cone, with degrees negated and shifted by $(0,2)$. It lies in the degrees with $s\geq0$ and $w\geq s+2$ [@DuggerIsaksen2017, §2]. Therefore Ext over $C_2$ is Ext
over $\mathbb{R}$ plus a second summand. This summand is built from Ext over $\mathbb{C}$ in two ways [@BelmontGuillouIsaksen2020, Proposition 2.2 and Lemma 3.1]:

- A class in $(s,w)$ that is not divisible by $\tau$ and not $\tau$-torsion gives new classes, the first in $(s,w+2)$. The class $1$ gives $\omega_{-1}$ in $(0,2)$, the exception in the theorem. All others, apart from the powers of $h_0$, have $2w-s\geq1$, so the new ones have $2w-s\geq5$.
- A class in $(s,w)$ killed by $\tau$ has $2w-s\geq4$. It gives new classes, the first in $(s+1,w+1)$, again with $2w-s\geq5$.

The second kind appears in the cell $(5,5)$. Over $\mathbb{C}$ the class $\eta^4$ is killed by $\tau$, and its representative $h_1^4$ gives a new class in $(5,5)$ [@BelmontGuillouIsaksen2020, Figure 1]. Now compare the groups. Over $\mathbb{R}$ we have
[$\pi_{5,5}=W(\mathbb{R})\cong\mathbb{Z}$](/motivic-stable/?base=R#cell=_.5.5), generated by $\eta^5$ ([Morel's theorem](/motivic-stable/f/morel_stable_zero_line/)). The group [$\pi^{C_2}_{5,5}$](/c2-stable/#cell=_.5.5) is $\mathbb{Z}$ too [@ArakiIriye1982, Theorem 12.4], but there $\eta^5$ is twice a generator [@BelmontXuZhang2022, Theorem 1.1]. So the map is injective, as the theorem says, and its image has index 2 (our conclusion). For $w\geq5$ all powers $\eta^w$ are divisible by 2 modulo torsion, and
[this note](/notes/c2_stems_modulo_nilpotents/) says by which power of 2.

## How values pass

**From $C_2$ to $\mathbb{R}$, without completion.** For $w\geq0$ and $s\geq3w-5$ the map is an isomorphism of integral groups [@HellerOrmsby2018, Theorem 1.2]. The atlas uses this for [$\pi_{7,4}$](/motivic-stable/?base=R#cell=_.7.4), which is
$\mathbb{Z}/480\oplus\mathbb{Z}/12\oplus\mathbb{Z}/4$ [@ArakiIriye1982, Theorem 14.18]. In weight 0 the equivariant groups
[split](/notes/segal_c2_weight_zero_splitting/) into two copies of $\pi^s_n$ and the stable homotopy of $\mathbb{RP}^\infty$; [Segal's conjecture](/notes/segals-conjecture/) reads the same groups in another way.

**From $\mathbb{R}$ to $C_2$.** Guillou and Isaksen take the motivic result for $2w-s\leq4$ and compute equivariantly only outside [@GuillouIsaksen2024, §1].

**From low to high weights.** After completion at 2 and for fixed $s\geq0$, the equivariant classes killed by a power of $\rho$ repeat in $w$, for $w\geq s+2$ and also for $w\leq\frac12(s+1)$, and a multiple of the period carries the second region into the first. In stem 0 a period is 2, as in the table; in the stems 1 to 7 it is 4, 4, 8, 8, 8, 8, 16 [@GuillouIsaksen2024, Notation 3.8 to Proposition 3.11]. Bredon announced the period, without completion and without proof [@Bredon1967, Theorem on p. 270]. [A note](/notes/beyond_c2_a_torsion_period/) compares this period with the tables. So the groups on the far side, where nothing motivic is left, can still be read off motivic ones.

**Neither way.** What remains is the strip $\frac12(s+5)\leq w\leq s+1$, where Guillou and Isaksen computed the 2-completed groups, all of them up to stem 20 [@GuillouIsaksen2024, p. 3]. An integral example is [$\pi^{C_2}_{7,6}=\mathbb{Z}/240$](/c2-stable/#cell=_.7.6) [@ArakiIriye1982, Theorem 14.18]. The motivic group in this cell is [zero](/motivic-stable/?base=R#cell=_.7.6).

When you compare two cells, compute $2w-s$ first. If it is at most 4, and the cell is not $(0,2)$, the 2-completed groups are the same. If it is 5, the motivic group is a subgroup. Beyond that, a motivic value alone does not give the equivariant one. [Another essay](/notes/maps-between-the-atlases/) shows what a map proves about single elements.
