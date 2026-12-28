# Which definition for the motivic cohomology sheaves in Lean?

112 items name the Nisnevich sheaves $\mathbf{H}^{s,w}$ of motivic cohomology, with coefficients $\mathbb{Z}$, $\mathbb{Z}/3$, $\mathbb{Z}/5$ or $\mathbb{Z}/7$, or the group over the base field, and four more need them for
$\mathbf{K}^{\mathrm{low}}_n$ (`lean-missing-statements.md`, packages 7 and 8). This note compares three definitions. **Decided on 2026-12-28: C, Grayson's complexes** (Konrad); built in `lean/AtlasOfSpheres/Theory/Motivic/GraysonComplex.lean`.
"MVW" is Mazza–Voevodsky–Weibel, *Lecture notes on motivic cohomology*; "GP" is Garkusha–Panin, *On the motivic spectral sequence* (arXiv:1210.2242v2). Both were read at the places named.
Grayson's paper was not read, and of Suslin's only the abstract.

## The three definitions

**A. Suslin–Voevodsky: finite correspondences.** $\mathbb{Z}(w)=C_*\mathbb{Z}_{tr}(\mathbb{G}_m^{\wedge w})[-w]$, where $\mathbb{Z}_{tr}(Y)(U)$ is the free group on the integral closed
subschemes of $U\times Y$ that are finite and surjective over a component of $U$ (MVW, Lectures 1–3). This is what the sources of the atlas mean.

**B. Higher Chow groups, in the cubical form.** Cycles on $U\times\mathbb{A}^n$ that meet the faces properly, modulo degenerate ones. Bloch's own definition, and the one in MVW (17.1), uses simplices; TauCeti has the cubes.

**C. Grayson: commuting automorphisms.** For a ring $R$ let $G_w(R)$ be the group of isomorphism classes $[P;\theta_1,\dots,\theta_w]$ of finitely generated projective $R$-modules with $w$ commuting
automorphisms, where the direct sum is the sum, modulo the classes with some $\theta_i=1$. The groups $G_w(R[\Delta^n])$, $n\ge0$, form a simplicial group; $\mathbf{H}^{s,w}$ is the sheaf associated to its homotopy in degree $w-s$.
These are the finite correspondences of A with a module on $U\times\mathbb{G}_m^w$, finite and flat over $U$, in place of a cycle.

## Comparison

| | A | B | C |
|---|---|---|---|
| Is it the sources' definition? | yes | no | no |
| What identifies it with A | – | two theorems: cubical and simplicial cycles give the same groups (Levine, from memory, not looked up), then MVW, Theorem 19.1: smooth separated schemes over a perfect field | Suslin 2003 (GP, Theorem 7.1): $\mathbb{Z}^{Gr}(w)\to\mathbb{Z}(w)$ is a quasi-isomorphism of complexes of Nisnevich sheaves, for every $w$ |
| Restriction along a morphism $V\to U$ | needs intersection multiplicities (alternating sums of Tor, MVW 1A.14) and their transitivity | only for flat morphisms (MVW, after 17.3); for all morphisms it is a theorem with a moving lemma (17.6, 17.21) | base change $P\mapsto R'\otimes_R P$ |
| Where the sheaf lives | all smooth schemes | smooth schemes with the flat morphisms | all smooth schemes |
| Consequence for the statements | as the entries say | compare sheaves on flat morphisms only, which says less | as the entries say |
| What TauCeti has (pin of 2026-12-26) | cycles, flat pullback; no finite correspondences, no intersection product | cycles, faces, degeneracies, flat pullback (`AlgebraicGeometry/Chow/Cubical/`); not the complex | $K_0$ of projective modules with base change; the atlas has $R[\Delta^n]$ (`AlgebraicSimplices.lean`) |
| Still to build | the multiplicities: several thousand lines, with a real risk | the complex, the change of the dimension grading, the sheaf on the flat site | the functor $G_w$, the complex, the sheaf: some hundred lines |

## What can be checked for C in Lean

- $\mathbf{H}^{s,w}=0$ for $s>w$: immediate, the complex is zero there (done, `motivicCohomologyFunctor_isZero`). (B does not give this for free.)
- $\mathbf{H}^{s,0}$: $G_0=K_0$, so the claim $\mathbf{H}^{0,0}=\mathbb{Z}$ needs only $K_0(R[\Delta^n])$ for regular local $R$.
- A map $\mathbb{G}_m\to\mathbf{H}^{1,1}$, $a\mapsto[R;a]$ (done: the homotopy behind its additivity, `unit_mul_homotopy`), and symbols $\mathbb{G}_m^{\times w}\to\mathbf{H}^{w,w}$. That $[R;ab]=[R;a]+[R;b]$ holds in the homotopy is one explicit matrix over $R[\Delta^1]$, a good first lemma. That
  $\mathbf{H}^{1,1}=\mathbb{G}_m$ needs more.
- Finite coefficients: tensor the complex with $\mathbb{Z}/\ell$; $G_w$ may have torsion, so either derived, or by the cone of $\ell$. (Done by the cone.)

## Why C

C is the only one that gives sheaves on all smooth schemes at a cost we can carry, and it is a definition from the literature, not one of ours. The price is that every statement then means the entry only through Suslin's theorem.
That theorem has to be named in the header of the file, in SPEC and in `lean-weaker-statements.md`; it is not assumed in Lean, and a statement `GraysonIsSuslinVoevodsky` can be written only when A exists.
B needs two theorems of the same kind, says less, and costs more. A is the definition one would want in the end. If TauCeti gets finite correspondences, the sheaves can be replaced behind the same name.

One argument against C: the plan excludes definitions that hide a theorem (slices, homotopy of a spectrum, étale cohomology). By that rule in its strict form B and C would both be out, and the items would wait for A.
