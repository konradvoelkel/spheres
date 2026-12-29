# Which definition for the motivic cohomology sheaves in Lean?

112 items name the Nisnevich sheaves $\mathbf{H}^{s,w}$ of motivic cohomology, with coefficients $\mathbb{Z}$, $\mathbb{Z}/3$, $\mathbb{Z}/5$ or $\mathbb{Z}/7$, or the group over the base field, and four more need them for
$\mathbf{K}^{\mathrm{low}}_n$ (`lean-missing-statements.md`, packages 7 and 8). This note compares three definitions. **Decided on 2026-12-28: C, Grayson's complexes** (Konrad); built in `lean/AtlasOfSpheres/Theory/Motivic/GraysonComplex.lean`.
"MVW" is Mazza–Voevodsky–Weibel, *Lecture notes on motivic cohomology*; "GP" is Garkusha–Panin, *On the motivic spectral sequence* (arXiv:1210.2242v2). Both were read at the places named.
Of Grayson, *Weight filtrations via commuting automorphisms*, and Suslin, *On the Grayson spectral sequence*, the preprints were read (K-theory archive 0003 and 0588), at the places named in the last section; the published versions were not compared.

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
| What identifies it with A | – | two theorems: cubical and simplicial cycles give the same groups (Levine, from memory, not looked up), then MVW, Theorem 19.1: smooth separated schemes over a perfect field | Suslin 2003, Theorem 6.1 (quoted as GP, Theorem 7.1): $\mathbb{Z}^{Gr}(w)\to\mathbb{Z}(w)$ is a quasi-isomorphism of complexes of Nisnevich sheaves, for every $w\ge0$, on the smooth separated schemes of finite type over any field |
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

## The definition against Grayson's and Suslin's papers

Compared on 2026-12-28. No difference was found that changes a group or a sheaf.

| | Grayson | Suslin | Lean |
|---|---|---|---|
| The group | $K_0^\oplus(R,\mathbb{G}_m^{\wedge t})$: direct sums, not exact sequences; modulo the classes with some $\theta_i=1$ (§2, (2.4)) | the same, for vector bundles on $X$ (§3) | `GraysonGroup` |
| The simplicial direction | $T_j\mapsto\sum_{\varphi(i)=j}T_i$ on $R[T_0,\dots,T_d]/(\sum T_i-1)$ (§2) | $X\times\Delta^\bullet$ | `algSimplex` |
| The degree | $H^m(X,\mathbb{Z}(t))=\pi_{2t-m}(W^t/W^{t+1})$ and $W^t/W^{t+1}=\Omega^{-t}\lvert d\mapsto K_0^\oplus(R\mathbb{A}^d,\mathbb{G}_m^{\wedge t})\rvert$ (Theorem 10.6), so homology in degree $t-m$ | $C^*(\dots)[-n]$, so homology in degree $n-p$ | homology in degree $w-s$ |
| For which schemes | $\operatorname{Spec}$ of a regular noetherian ring; the groups of the ring itself, no sheaf | smooth separated schemes of finite type over a field; Zariski sheaves, with the same cohomology as Nisnevich sheaves (Proposition 3.1) | Nisnevich sheaves on all smooth schemes over the base; the group over a field is that of the field itself, as a field is local for the Nisnevich topology |

- **What Grayson proves:** $K(R)$ has a filtration with these quotients (Theorem 10.6). Whether they are motivic cohomology is his motivation; there was no comparison to make, and that the Adams operations act on them with the right weight he leaves open.
  He first considers $K_0$ with exact sequences (2.3) and says that the two might be equivalent. The atlas has the direct-sum version (2.4), which is also Suslin's.
- **What Suslin proves:** Theorem 6.1, over every field (first for perfect ones, then in general) and for every weight $n\geq0$. No resolution of singularities is assumed. That it carries over to $\mathbb{Z}/\ell$ follows by the cones.
- **What stays ours:** that the Nisnevich sheaves on all smooth schemes and on those that are separated and of finite type are the same (`lean/DEFINITIONS.md` §4, not proved in Lean).
- **Read:** Grayson §§1, 2, the definitions of §4, and §10 from Theorem 10.3 on; Suslin's introduction, the definitions of §1, §3, and in §6 the theorem with the beginning and the end of its proof. The other proofs were not read.
