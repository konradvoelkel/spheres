# The split octonionic plane as F_4/Spin_9, in Lean

A plan; what has no Lean name here is not proved in Lean. "Ours" as in [`README.md`](README.md).

## What Lean has

- The plane as a presheaf of points, `op2Space S`: the elements of rank one and trace one of the split Albert algebra, over every scheme $S$ (`SplitCayleyPlaneSpaces.lean`).
- Over $\operatorname{Spec}k$, for every commutative ring $k$, it is represented by the smooth affine scheme `OP2.plane k` (`OP2.planeIso`). For a base that is not affine the scheme would be glued from these; this is not done, and if $S$ is not separated the result does not lie in the site of `SmFtSite S`.
- Its cells and its attaching map, over every $S$ (`octonionicPlane_hopf`).

No group acts in these files.

## Which quotient

Let $F_4$ be the group of the linear automorphisms of the split Albert algebra that preserve $1$ and the adjoint $x\mapsto x^\#$ (without $\tfrac12$ the product is not available), and $H\subset F_4$ the stabilizer of $E=\operatorname{diag}(1,0,0)$. The orbit map $F_4/H\to\mathbb{OP}^2$ is an isomorphism of étale sheaves if points of the plane are étale-locally conjugate, and of Nisnevich sheaves if over every field $K$ all $K$-points of the plane are conjugate under $F_4(K)$.

We expect the second, stronger statement over every base. The reason (ours, not checked in detail): if $H$ is smooth, $F_4\to\mathbb{OP}^2$ is an $H$-torsor, so it has sections Nisnevich-locally when its fibre over each point has a rational point; for the split form the points over a field should form one orbit, because the Peirce spaces of a point carry split quadratic forms. Characteristic 2 needs its own check.

## Steps

1. **The group.** Define $F_4(R)$ as above, functorial in $R$, and its action on the points of the plane. `IsRankOne` is trace one and $x^\#=0$; that the trace is preserved has to follow from $1$ and $\#$, or be added to the definition. Moderate; no new theory.
2. **Transitivity, locally.** For a point $A$ over a local ring an explicit $g\in F_4$ with $gE=A$. The symplectic coordinates `toAlbert` give an action of $\operatorname{Sp}_6\times\operatorname{SL}_2$ by formulas; the three diagonal points are exchanged by `rot`; one more family, the unipotent elements that move $E$ along the cell `cell8`, should be enough. Work with coordinates, of the kind already done; it also gives the claim over fields without a classification.
3. **The quotient.** From 2, the map from the presheaf quotient $F_4/H$ to the plane is locally bijective, for the Zariski topology already if 2 holds over all local rings; `nisnevichLocal` then makes it an $\mathbb A^1$-equivalence.
4. **$H=\operatorname{Spin}_9$.** Here large parts are missing. mathlib's `spinGroup` is a group of units of a Clifford algebra, for one ring at a time. Needed are the spin group of a quadratic form of rank nine as a group functor that is right in characteristic 2, its spin representation on the two off-diagonal octonions, and the proof that $H$ acts faithfully with image that group. The smoothness of $F_4$ and $H$ as group schemes over $\mathbb Z$ is a further question, needed only to call them reductive.

Steps 1 to 3 can be done with what is there and give "$\mathbb{OP}^2=F_4/\operatorname{Stab}(E)$" as a theorem. Step 4 is a project of its own, and until it is done the Lean files should say "stabilizer", not $\operatorname{Spin}_9$.
