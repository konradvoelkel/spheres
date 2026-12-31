# The stabilizer in F_4 of a point of the octonionic plane: what is missing for Spin_9

A plan; what has no Lean name here is not proved in Lean.

## What Lean has, over every base scheme

- The group $F_4(R)$ of the linear automorphisms of the split Albert algebra over $R$ that preserve $1$ and the adjoint $x\mapsto x^\#$, functorial in $R$ (`SplitAlbertAutomorphisms.lean`). The definition does not divide by $2$ or $3$.
- Its action on the plane is transitive Zariski-locally (`near` in `AlbertTransitive.lean`).
- The plane is the Nisnevich sheaf quotient of $F_4$ by the stabilizer $H$ of a point (`existsUnique_orbitPts`), and the presheaf of cosets is $\mathbb A^1$-equivalent to it (`isA1Equiv_orbitMap`).

## What is missing

1. **$F_4$ as a group scheme.** The functor is given by polynomial equations in the entries of a matrix of size $27$ and its inverse, so it should be represented by an affine scheme of finite type over $\mathbb Z$. That it is smooth and connected with split fibres of type $F_4$ needs more: the dimension of the Lie algebra in every characteristic, and connectedness. A computation outside Lean gave the dimension $52$ modulo $2$, $3$, $5$ and $10007$.
2. **The spin group.** mathlib's `spinGroup` is a group of units of a Clifford algebra, for one ring at a time. Needed is the spin group of a quadratic form of rank nine as a group functor that is right in characteristic $2$.
3. **The comparison.** $H$ should act on the matrices of size two polar to the point, a quadratic space of rank ten with a fixed vector, and on the two other octonion entries, which should be the spin representation. Needed: the action on both together is faithful and its image is the spin group; on the first alone it should have the kernel $\mu_2$.

Until 2 and 3 are done the Lean files say "stabilizer".
