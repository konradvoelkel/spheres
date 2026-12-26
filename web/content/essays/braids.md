A braid is a motion of points in a surface: they start at $n$ marked places, never meet, and end at the same places, perhaps exchanged. Two motions count as the same if one can be deformed into the other. Braids can be written down, multiplied and compared by a computer. The homotopy groups of $S^2$ are quotients of groups of braids.

## Braids that need all their strands

A braid is *Brunnian* if it becomes trivial as soon as any one of its strands is taken away. The Brunnian braids with $n$ strands on a surface $S$ form a group $\mathrm{Brun}_n(S)$.

For two strands in the plane this says little. For three it is a real condition: any two strands must be unentangled, while all three are not.

## The theorem

A braid in the plane is also a braid on the sphere, because the plane is the sphere without a point. So the Brunnian braids of the plane map to those of the sphere. Both what this map kills and what it misses is known: for $k\geq4$ there is an exact sequence [@CohenWu2008, Theorem 6.4, p. 184]

$$
1\to\mathrm{Brun}_{k+2}(S^2)\to\mathrm{Brun}_{k+1}(\mathbb{R}^2)\to\mathrm{Brun}_{k+1}(S^2)\to\pi_k(S^2)\to1 .
$$

In words: an element of $\pi_k(S^2)$ is a Brunnian braid with $k+1$ strands on the sphere, and it is zero exactly if the braid can be drawn in the plane as a Brunnian braid. The theorem is by Berrick, Cohen, Wong and Wu; we read it in the survey by Cohen and Wu, not the proof.

The [Hopf fibration](/notes/hopf-fibrations/) gives $\pi_k(S^2)=\pi_k(S^3)$ for $k\geq3$, so these are the groups of $S^3$ as well. From [our table](/classical-unstable/):

| Strands, $k+1$ | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---|---|---|---|---|---|---|
| Braids of the sphere modulo those of the plane | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/12$ | $\mathbb{Z}/2$ | $\mathbb{Z}/2$ | $\mathbb{Z}/3$ | $\mathbb{Z}/15$ |

The groups of braids on the left are infinite: for four strands or more, $\mathrm{Brun}_n(S^2)$ is a free group [@CohenWu2008, Lemma 6.5, p. 184]. The table says for instance that every Brunnian braid with ten strands on the sphere becomes planar when it is repeated three times.

Nobody computes homotopy groups this way. Cohen and Wu write themselves that the connection is not yet useful for direct computations [@CohenWu2008, p. 169]. It is a translation between two subjects.

**Four strands** lie just outside the theorem, and there the group is known by another name. $\mathrm{Brun}_4(S^2)$ is the group of integer matrices of determinant 1 that are the unit matrix modulo 4, up to sign [@CohenWu2008, Example 6.6, p. 184]. It is free on 5 generators. (The number is our count: this subgroup has index 24 in $\operatorname{PSL}_2(\mathbb{Z})$ and no torsion, and $1+24/6=5$.)

## The Hopf map is the Borromean rings

A second description uses braids in the plane only. Cohen and Wu find $\pi_k(\Omega S^2)=\pi_{k+1}(S^2)$ inside the pure braids with $k+1$ strands, as cycles modulo boundaries of a simplicial group [@CohenWu2008, Theorem 5.1, p. 182]. For $k=2$ there are three strands. Let $A_{ij}$ be the braid in which the strands $i$ and $j$ go once around each other, and

$$
x_1=A_{13}A_{23},\qquad x_2=A_{12}A_{13} .
$$

The commutator $[x_1,x_2]$ is the Hopf map $\eta$, and if one joins the ends of this braid, one gets the Borromean rings. Cohen and Wu state this and leave it as an exercise [@CohenWu2011, p. 10]. We did the exercise. Write $\sigma_1$, $\sigma_2$ for the two elementary crossings, with $A_{12}=\sigma_1^2$, $A_{23}=\sigma_2^2$ and $A_{13}=\sigma_2\sigma_1^2\sigma_2^{-1}$. Then

$$
x_2x_1x_2^{-1}x_1^{-1}=(\sigma_2^{-1}\sigma_1)^3 .
$$

This is the plait that everybody knows, done until each strand is back at its place:

{{etabraid}}

It is Brunnian. Take one strand away: of the six crossings two are left, in opposite directions, and the two other strands come apart. So the rule "no two rings are linked, but the three are" is a picture of the generator of $\pi_3(S^2)=\mathbb{Z}$.

Most of the homotopy groups is invisible to coarser invariants of links. If each strand may pass through itself, the same construction keeps $\pi_1$ and $\pi_2$ of $\Omega S^2$, that is the degree and $\eta$, and loses everything above [@CohenWu2011, p. 10].

## Building $\mathbb{F}_2$ from braids

Braids meet the stable world too. As the number of strands grows, the classifying space of the braid group has the same homology as $\Omega^2S^3$. A braid permutes its strands, a permutation is an orthogonal matrix, and so the infinite braid group carries a vector bundle. Its Thom spectrum is the Eilenberg–MacLane spectrum $H\mathbb{F}_2$ [@CohenMayTaylor1981, Theorem 2, p. 99, and p. 104]. That a map $\Omega^2S^3\to BO$ does this is a theorem of Mahowald.

At the level of dimensions one can see it. The mod 2 homology of $\Omega^2S^3$ is a polynomial ring with one generator in each of the degrees 1, 3, 7, 15, … [@CohenMayTaylor1981, Proposition 6, pp. 101–102]. By Milnor's theorem the dual of the Steenrod algebra, which is the homology of $H\mathbb{F}_2$, is a polynomial ring on generators of the same degrees.

For a braid group with $r$ strands one keeps the monomials that fit into $r$ strands [@CohenLadaMay1976, III, Theorem A.1, p. 347]. It comes down to a rule one can count with (our reformulation): the dimension of $H_q(B_r;\mathbb{F}_2)$ is the number of ways to write $r$ as a sum of $r-q$ powers of 2.

| Degree $q$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| $B_2$ | 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| $B_4$ | 1 | 1 | 1 | 1 | 0 | 0 | 0 | 0 |
| $B_6$ | 1 | 1 | 1 | 2 | 1 | 0 | 0 | 0 |
| $B_8$ | 1 | 1 | 1 | 2 | 2 | 1 | 1 | 1 |
| $\Omega^2S^3$ | 1 | 1 | 1 | 2 | 2 | 2 | 3 | 4 |

For instance, $8$ is a sum of three powers of 2 in one way only, $4+2+2$, so $H_5(B_8;\mathbb{F}_2)$ has dimension 1.

The integers arise in a similar way. Over the universal cover of $\Omega^2S^3$ there is a spherical fibration whose Thom spectrum is $H\mathbb{Z}$ [@CohenMayTaylor1981, Theorem 1, p. 99].

## Torsion without powers

Homology and homotopy of $\Omega^2S^{2n+1}$ behave differently. In the integral homology all $p$-torsion has order exactly $p$ [@CohenLadaMay1976, III, Corollary 3.13, p. 235], and the same holds for the braid groups [@CohenLadaMay1976, III, Corollary A.4, p. 348]. In the homotopy groups of $S^{2n+1}$ the order $p^n$ occurs, for odd $p$; see [Exponents](/notes/exponents/).

For $S^3$ this means: no element of odd order $p^2$, and at 2 none of order 8. Cohen and Wu ask for a reason that can be seen in the braids [@CohenWu2008, § 8, question (2)(a), p. 188]. As far as we know there is none yet.
