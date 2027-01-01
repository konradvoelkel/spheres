# The split octonionic plane as $F_4/\operatorname{Spin}_9$: what is missing for the group $F_4$

A plan; what has no Lean name here is not proved in Lean.

## What Lean has, over every base scheme

- The group $F_4(R)$ of the linear automorphisms of the split Albert algebra over $R$ that preserve $1$ and the adjoint $x\mapsto x^\#$, functorial in $R$ (`SplitAlbertAutomorphisms.lean`). The definition does not divide by $2$ or $3$.
- Its action on the plane is transitive Zariski-locally (`near` in `AlbertTransitive.lean`).
- The stabilizer of a point is $\operatorname{Spin}_9$: the points of TauCeti's group scheme $\operatorname{Spin}(q)$ over $\mathbb Z$, $q$ the split form of rank nine, naturally in the ring (`spinSchemeEquiv` in `SpinNineGroup.lean`). It is also the atlas's own $\operatorname{Spin}_9$, `spinFunctor 9` (`spinFunctorIsoStab` in `SpinNineAtlas.lean`).
- The plane is the Nisnevich sheaf quotient of $F_4$ by $\operatorname{Spin}_9$ (`existsUnique_of_spin_invariant`), and the presheaf of cosets is $\mathbb A^1$-equivalent to it (`isA1Equiv_orbitMap`).

## What is missing

1. **$F_4$ as a group scheme.** The functor is given by polynomial equations in the entries of a matrix of size $27$ and its inverse, so it should be represented by an affine scheme of finite type over $\mathbb Z$.
2. **Smooth and connected, split of type $F_4$.** The plane is smooth, and $F_4$ is a torsor over it under $\operatorname{Spin}_9$, so once item 1 is done, smoothness follows from that of $\operatorname{Spin}_9$, and connected fibres from those of $\operatorname{Spin}_9$ and of the plane; TauCeti does not have them for $\operatorname{Spin}_9$ yet. The type then follows from a split maximal torus of rank four and its roots. A computation outside Lean gave a Lie algebra of dimension $52$ modulo $2$, $3$, $5$ and $10007$; its script is not in the repository.
3. **The atlas's own $F_4$.** The statements of the atlas on $F_4$ are about `f4Functor` in `MotivicExceptional.lean`, the simply connected Chevalley group of TauCeti. That it is isomorphic to the automorphisms of the split Albert algebra, as a functor over $\mathbb Z$, is not proved.
