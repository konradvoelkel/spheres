Four spheres are the unit spheres of a division algebra: $S^0$, $S^1$, $S^3$ and $S^7$. Each gives a fibration of spheres, and three of these maps
generate the stable stems 1, 3 and 7.

## The four bundles

| Algebra | Unit sphere | Bundle | Element | Complex built from it |
|---|---|---|---|---|
| $\mathbb{R}$ | $S^0$, a group | $S^0\to S^1\to S^1$ | $2$ | $\mathbb{RP}^2$ |
| $\mathbb{C}$ | $S^1$, a group | $S^1\to S^3\to S^2$ | $\eta$ | $\mathbb{CP}^2$ |
| $\mathbb{H}$ | $S^3$, a group | $S^3\to S^7\to S^4$ | $\nu$ | $\mathbb{HP}^2$ |
| $\mathbb{O}$ | $S^7$, an H-space | $S^7\to S^{15}\to S^8$ | $\sigma$ | $\mathbb{OP}^2$ |

In each algebra $|ab|=|a||b|$, so multiplication restricts to the unit sphere. On pairs of elements the map $(z_0,z_1)\mapsto z_0z_1^{-1}$ sends the unit sphere of the plane to the projective line, which is the
algebra with a point at infinity ([Hatcher 2002](/refs/#ref-Hatcher2002), Examples 4.45–4.47). For $\mathbb{C}$ and $\mathbb{H}$ the fibres are the orbits of a group. The octonions are not associative, so $S^7$ is not a group, and the
last bundle needs its own argument.

## Linked circles

Any two fibres of $S^3\to S^2$ are circles in $S^3$ that are linked once. Hopf used this in 1931 to show that the map is not homotopic to a constant. For any map $f\colon S^3\to S^2$ the linking number of two fibres is an integer
$H(f)$, the Hopf invariant, and it identifies $\pi_3(S^2)$ with $\mathbb{Z}$. (Hopf's paper itself was not read for the atlas.)

The modern definition uses cup products. Attach a $2n$-cell to $S^n$ along $f\colon S^{2n-1}\to S^n$. The square of the generator in degree $n$ is $H(f)$ times the generator in degree $2n$
([Hatcher 2002](/refs/#ref-Hatcher2002), §4.B). For the Hopf maps the resulting complexes are projective planes, and $H=1$.

## Why there are no more

Adams proved that a map $S^{2n-1}\to S^n$ of Hopf invariant one exists only for $n=2,4,8$ ([Adams 1960](/refs/#ref-Adams1960)). It follows that $S^0,S^1,S^3,S^7$ are the only spheres that are H-spaces, and that the bundles in the table are the only fibre
bundles in which fibre, total space and base are all spheres ([Hatcher 2002](/refs/#ref-Hatcher2002), §3.C and §4.B). For even $n$ a map of Hopf invariant two always exists, namely the Whitehead square of the identity.

## What they do to the table

The bundles have long exact sequences, and these split. For $m=2,4,8$ and $i\ge1$

$$
\pi_{i+1}(S^m)\cong\pi_i(S^{m-1})\oplus\pi_{i+1}(S^{2m-1}).
$$

The first summand is embedded by suspension and the second by composition with the Hopf map ([Mimura–Toda 1991](/refs/#ref-MimuraToda1991), Ch. IV, Theorem 6.5).

- For $m=2$ this says $\pi_i(S^2)\cong\pi_i(S^3)$ for $i\ge3$. The rows of $S^2$ and $S^3$ agree from there on.
- For $m=4$ it gives $\pi_7(S^4)\cong\pi_6(S^3)\oplus\pi_7(S^7)\cong\mathbb{Z}/12\oplus\mathbb{Z}$.
- For $m=8$ it gives $\pi_{15}(S^8)\cong\pi_{14}(S^7)\oplus\pi_{15}(S^{15})\cong\mathbb{Z}/120\oplus\mathbb{Z}$.

On other even spheres this fails at the prime 2 but holds after 2 is inverted, with the Whitehead square in place of the Hopf map ([Serre 1953](/refs/#ref-Serre1953), Ch. IV, Corollaries to Proposition 5).

## Stably

The suspensions of the last three maps generate the stems 1, 3 and 7, which are $\mathbb{Z}/2$, $\mathbb{Z}/24$ and $\mathbb{Z}/240$. All of them lie in the [image of J](/notes/image-of-j/), which is the whole stem in these three cases
([Freed 2012](/refs/#ref-Freed2012Bordism), (5.56)). The first bundle gives multiplication by 2 in stem 0.
