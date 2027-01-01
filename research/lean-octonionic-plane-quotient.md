# The split octonionic plane as $F_4/\operatorname{Spin}_9$: what is missing

A plan; what has no Lean name here is not proved in Lean.

## What Lean has, over every base scheme

- The group $F_4(R)$ of the linear automorphisms of the split Albert algebra over $R$ that preserve $1$ and the adjoint $x\mapsto x^\#$, functorial in $R$ (`SplitAlbertAutomorphisms.lean`). The definition does not divide by $2$ or $3$.
- It is the atlas's `f4Functor`, TauCeti's Chevalley group of type $F_4$, naturally over every commutative ring (`f4FunctorIso` in `AlbertChevalley.lean`). TauCeti proves that the group scheme of this functor is smooth over $\mathbb Z$.
- Its action on the plane is transitive Zariski-locally (`near` in `AlbertTransitive.lean`).
- The stabilizer of a point is $\operatorname{Spin}_9$: the points of TauCeti's group scheme $\operatorname{Spin}(q)$ over $\mathbb Z$, $q$ the split form of rank nine, naturally in the ring (`spinSchemeEquiv` in `SpinNineGroup.lean`). It is also the atlas's own $\operatorname{Spin}_9$, `spinFunctor 9` (`spinFunctorIsoStab` in `SpinNineAtlas.lean`).
- The plane is the Nisnevich sheaf quotient of $F_4$ by $\operatorname{Spin}_9$ (`existsUnique_of_spin_invariant`), and the presheaf of cosets is $\mathbb A^1$-equivalent to it (`isA1Equiv_orbitMap`).

## What is missing

1. **Connected fibres, and the type.** TauCeti defines the group scheme as a closure in $\operatorname{GL}_n$ and proves that it is smooth, with an open big cell and a closed split torus. That its fibres are connected and semisimple with the root system $F_4$ is not proved there. The big cell and its translates by the Weyl group cover the group, which should give connectedness.
2. **The fibre sequence.** $\operatorname{Spin}_9\to F_4\to\mathbb{OP}^2$ as an $\mathbb A^1$-fibre sequence, so that the atlas's sheaves of $F_4$ and $\operatorname{Spin}_9$ are compared through the plane.
