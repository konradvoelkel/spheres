# Replacing every Lean placeholder: five milestones

> **Status (2026-12-14): a proposal, written on Konrad's request; nothing of it is started.** Decided so far:
> the placeholders become definitions on mathlib and TauCeti, not axioms and not structures that axiomatize a
> theory (Konrad, 2026-12-14, for the Q-construction and hermitian K-theory); the sheaves on all morphisms
> `KMSm`, `KMWSm`, `GWSm`, `WittSheafSm` are Morel's, not sheaves built from the rings of sections (Konrad,
> 2026-12-14); `EtalePi` is the homotopy group of the Bousfield–Kan $\ell$-completion of the classical sphere,
> not of an étale homotopy type of schemes (Konrad, 2026-12-14). Open: the order of the milestones (§4). The
> sizes are estimates of mine; the sources named "to read" were not read for this note. §5 has the statements
> of Gabber's lemma as read, §6 what the formalized Stacks project offers; both make milestones 1 to 3 smaller
> than §2 says. §7 and §8 have more literature; §8 splits the lemma into a fibration into curves and an
> elementary step for curves. §9: Colliot-Thélène–Hoobler–Kahn's theorem as read, and a shorter route from it.
> **Milestones 1 and 2 are refined into work packages in `lean-milestones-1-2-work-packages.md`**; where the
> two differ (which of (B4), (B5) falls in which milestone), that file is the later one.

## 1. The placeholders

`lean/AtlasOfSpheres/Core.lean` has 15 placeholders. 44 of the 2156 generated statements use at least one;
2112 use none (`build/lean-audit.json` of 2026-12-14).

| Placeholder | Statements | What it stands for |
|---|---|---|
| `KMSm k n` | 7 | $\mathbf{K}^M_n$ on all morphisms of $\mathrm{Sm}/k$ |
| `KMWSm k n` | 5 | $\mathbf{K}^{MW}_n$ on all morphisms |
| `WittSheafSm k` | 5 | $\mathbf{W}$ on all morphisms; once over $\mathbb{Z}_{(r)}$, sections only |
| `GWSm k` | 2 | $\mathbf{GW}$ on all morphisms; once over $\mathbb{Z}_{(r)}$, sections only |
| `GWSheaf k j n` | 8 | $\mathbf{GW}^j_n$, always as $\mathbf{GW}^m_{m+1}$, every integer $m$ |
| `KSpSheaf k n` | 1 | $\mathbf{K}^{Sp}_3$ |
| `TprimeSheaf k n` | 1 | Asok–Fasel's $\mathbf{T}'_4$ |
| `FSheaf k n` | 1 | Asok–Fasel's $\mathbf{F}_5$ |
| `EtaPeriodicPi k m` | 4 | $\pi_m(\mathbb{1}[\eta^{-1}])$ |
| `PiF0KQ k s w` | 1 | $\pi_{s,w}f_0\mathbf{KQ}$ (`rso_first_stem`) |
| `FiniteCdLevelFour k` | 1 | finite cohomological dimension, and $-1$ a sum of four squares |
| `ContainsQuadClosedSubfield k` | 1 | a quadratically closed subfield |
| `GWtilde k` | 1 | Cazanave's $\widetilde{GW}(k)$ |
| `EtalePi ℓ n i` | 2 | $\pi_i(S^n)^\wedge_\ell$ |
| `AtlasMap name` | 15 | five maps under one axiom: `complex_unstable` (6), `real_unstable` (3), `c2_stable_realization` (3), `complex_stable` (2), `completion` (1) |

Before the first milestone, `AtlasMap` is split into one placeholder per map (a change of the generator), so
that the count can fall map by map. That makes 19.

What is already defined and is built on: the motivic spaces and spheres, $\pi_{a,b}$ of a space and
$\pi_{s,w}(\mathbb{1})$, the spectra with `SH(S)` as a localization (`MotivicSpectrum.lean`), the classical and
the $C_2$-equivariant groups, the unramified sheaves on the flat morphisms (`KM`, `KMW`, `GW`, `WittSheaf`),
Quillen's K-groups (`QuillenK.lean`, `KRing.lean`).

## 2. The milestones

One unit is about the work of `KMW` (2026-12-11 to 2026-12-14: presentation, residues, sheaf, comparison).
Each milestone is about ten units by my estimate.

| | Theme | Placeholders removed | Statements freed |
|---|---|---|---|
| 1 | Fields, and Morel's theorem up to Gabber's lemma | `ContainsQuadClosedSubfield`, `FiniteCdLevelFour`, `GWtilde` | 3 |
| 2 | Gabber's lemma; the sheaves on all morphisms | `KMSm`, `KMWSm`, `GWSm`, `WittSheafSm` | 11 |
| 3 | Hermitian K-theory | `GWSheaf`, `KSpSheaf`, `TprimeSheaf`, `FSheaf` | 9 |
| 4 | Realizations and completion | `complex_unstable`, `complex_stable`, `real_unstable`, `completion`, `EtalePi` | 13 |
| 5 | The stable motivic category | `EtaPeriodicPi`, `c2_stable_realization`, `PiF0KQ` | 8 |

Dependencies: 2 needs 1. 3 and 4 need neither and could come first. 5 needs 3 (for $\mathbf{KQ}$) and the
method of 4 (for the $C_2$-realization). After 3, every unstable motivic statement that is not about a map is
free of placeholders.

### Milestone 1: fields, and Morel's theorem up to Gabber's lemma

Removed: the three placeholders about a field.

1. `ContainsQuadClosedSubfield`: mathlib alone (a subfield all of whose elements are squares in it).
2. `FiniteCdLevelFour`: $-1$ a sum of four squares (mathlib), and the cohomological dimension of the absolute
   Galois group. TauCeti has the cohomological dimension of a profinite group
   (`RepresentationTheory/Homological/ContCohomology`); to check: the absolute Galois group as such a group,
   and which dimension the source means (Ormsby–Röndigs; to read).
3. `GWtilde`: the fibre product $GW(k)\times_{k^\times/k^{\times2}}k^\times$ on TauCeti's ring of forms; to
   read: Cazanave, and what the statement `pi_2_1_of_s_2_1_sections` cites, also for characteristic 2.
4. Morel's axioms (A1)–(A4) as a structure over `UnramifiedTheory`, and his Theorem 1.11: from them a sheaf
   on all morphisms. The restriction along closed immersions (Lemmas 1.12, 1.13; the first step is built,
   `MilnorSpecialization.lean`), the gluing, the graph factorization, functoriality.
5. Morel's Theorem 1.46: (A4) from (HA), (HB), (B4), (B5), with Gabber's lemma as an argument (a `Prop`).
6. For Milnor K-theory: Milnor's exact sequence for $F(T)$ ((HA); TauCeti has the residues and the total
   residue, the sequence is to assemble), (B4), (B5).

At the end `KMSm` exists with Gabber's lemma as an argument; it is not yet counted as removed.

### Milestone 2: Gabber's lemma; the sheaves on all morphisms

Removed: `KMSm`, `KMWSm`, `GWSm`, `WittSheafSm`.

1. Gabber's presentation lemma, for infinite fields (Colliot-Thélène–Hoobler–Kahn; to read) and for finite
   fields (Hogadi–Kulkarni; to read). The statements are over every perfect field, finite ones included.
   Neither library has it. **This is the hard theorem inside the definition** of the four sheaves.
2. For Milnor–Witt K-theory: (HA) to (B5) (Morel §2.3, Theorem 2.24 and around; to read).
3. `KMSm`, `KMWSm` as instances of step 4 of milestone 1; `GWSm := KMWSm 0`, `WittSheafSm := KMWSm (-1)`
   by the pattern decided on 2026-12-11; that their restrictions to the flat morphisms are `KM`, `KMW`.
4. The base $\mathbb{Z}_{(r)}$ (two statements, sections over the base only): the unramified sheaf on the flat
   morphisms over a Dedekind base, and the generator renders these two with it, as it does over fields.
   Morel's construction on all morphisms is over a field; over $\mathbb{Z}_{(r)}$ it is not attempted.

### Milestone 3: hermitian K-theory

Removed: `GWSheaf`, `KSpSheaf`, `TprimeSheaf`, `FSheaf`. The steps of `lean-k-theory-sheaves.md` §4.4:

1. The K-groups of a scheme: the exact category of vector bundles, pullback, the presheaf $X\mapsto K_n(X)$
   and its sheaf.
2. Exact categories with duality, the hermitian Q-construction, $GW^0_n$ and $GW^2_n$ for $n\ge0$
   (Schlichting; to read). `KSpSheaf` is the symplectic case.
3. The shifts 1 and 3: complexes of vector bundles with shifted duality.
4. The negative degrees.
5. `GWSheaf k j n` as the sheafification, for every $(j,n)$.
6. $\mathbf{T}'_n$ and $\mathbf{F}_n$ from the maps between these sheaves and $\mathbf{K}^M$ (Asok–Fasel; the
   definitions are to read, and whether they need `KMSm`, which would put this step after milestone 2).

### Milestone 4: realizations and completion

Removed: `complex_unstable`, `complex_stable`, `real_unstable`, `completion`, `EtalePi`.

1. The complex points of a smooth $\mathbb{C}$-scheme as a space, a functor (TauCeti has complex analytic
   spaces; whether it has the analytification of a scheme is to check), and its extension to motivic spaces.
2. The map $\pi_{a,b}(X)(\mathbb{C})\to\pi_a(X(\mathbb{C}))$. **This definition contains a hard theorem:** a
   class of $\pi_{a,b}(X)$ is a map into the fibrant replacement $RX$, so the map to $\pi_a(X(\mathbb{C}))$
   needs that $X(\mathbb{C})\to (RX)(\mathbb{C})$ is a weak equivalence, that is that the realization
   respects Nisnevich descent and $\mathbb{A}^1$-invariance (Dugger–Isaksen; to read).
3. The same for the real points, and the stable complex map as the colimit.
4. `EtalePi ℓ n i` as $\pi_i$ of the Bousfield–Kan $\ell$-completion of the simplicial sphere $S^n$ (the
   cosimplicial resolution by free simplicial $\mathbb{F}_\ell$-modules and its totalization; Bousfield–Kan,
   to read), and `completion` as the map induced by $S^n\to(S^n)^\wedge_\ell$. Neither library has the
   completion; TauCeti's `Bousfield` files are localizations of categories. That this is the homotopy group of
   the étale homotopy type of a motivic sphere is not stated; no statement of the atlas uses it.

### Milestone 5: the stable motivic category

Removed: `EtaPeriodicPi`, `c2_stable_realization`, `PiF0KQ`, the last ones.

1. $\eta$ as a map of spectra and its action on $\pi_{*,*}$; `EtaPeriodicPi` as the colimit along it.
2. The $C_2$-realization of spectra over $\mathbb{R}$ (complex points with conjugation), into `C2StablePi`.
3. $\mathbf{KQ}$ as a spectrum: the spaces of hermitian K-theory of milestone 3 with their structure maps.
4. The effective cover $f_0$ in `SH(S)`, which has no structure yet (not triangulated, no localizing
   subcategories); its existence is a theorem. **The riskiest step of the plan, for one statement.**

## 3. What each milestone ends with

A milestone is done when its placeholders are gone from `Core.lean`, the generator renders the statements on
the definitions, the audit shows no axiom beyond the standard three under the freed statements, and
`STATUS.md` says what each definition contains unproved (as now for `GW` and `WittSheaf`). No statement of
the atlas is proved by this plan; it is about the notions the statements are written in.

## 4. Open decisions

- **The order.** 3 and 4 are independent of 1 and 2 and free more statements; 1 and 2 finish the track that
  rests since 2026-12-11.
- **Gabber's lemma over finite fields.** By Morel's Remark 1.17 the definition may need the lemma over
  infinite fields only (§5; to check line by line). If not: Hogadi–Kulkarni's theorem, as a second proof.

## 5. Gabber's presentation lemma: the statements, as read

The lemma has several forms; which one a proof needs is read from the source, not remembered (Konrad,
2026-12-14). Read on 2026-12-14, in the copies of the literature cache (SHA-256, first 16 hex digits):

| Source | Locator | Base | What it gives |
|---|---|---|---|
| Morel, *$\mathbb{A}^1$-algebraic topology over a field*, manuscript (`748029293918976f`) | Introduction, Lemma 15 (p. 11) and its footnote 2 | a field $F$ | local form, below |
| Hogadi–Kulkarni, arXiv 1612.09393v3 (`41db2f00f0301eff`) | Theorem 1.1, Remarks 1.2, 1.3 (p. 1) | a finite field | open form, below |
| Deshmukh–Hogadi–Kulkarni–Yadav, arXiv 1906.09931v4 (`2c9a4972daa2b317`) | Theorem 1.1 (p. 1) | a Noetherian domain, all residue fields infinite | relative form, after Nisnevich localization |

- **Morel's Lemma 15** (what his proofs call): $X$ the localization of a smooth $F$-scheme of dimension $n$ at
  a point $z$, $Y\subset X$ closed, everywhere of codimension $\ge1$. Then there are a point
  $t\in\mathbb{A}^{n-1}_F$ and an étale morphism $X\to\mathbb{A}^1_S$, $S=\operatorname{Spec}
  \mathcal{O}_{\mathbb{A}^{n-1}_F,t}$, such that $Y\to\mathbb{A}^1_S$ is still a closed immersion and $Y$ is
  finite over $S$. It has no condition $\Phi^{-1}\Phi(Y)=Y$. Footnote 2: the cited proofs are for infinite
  fields; for finite fields Morel has it from Gabber by private communication.
- **Hogadi–Kulkarni's Theorem 1.1**: $X$ a smooth variety of dimension $d\ge1$ over a finite field $F$,
  $Z\subset X$ a closed subvariety, $p\in Z$. Then there are an open neighbourhood $U$ of $p$, a map
  $\Phi\colon U\to\mathbb{A}^d_F$ and an open neighbourhood $V\subset\mathbb{A}^{d-1}_F$ of $\Psi(p)$
  ($\Psi$ the first $d-1$ coordinates of $\Phi$) with (1) $\Phi$ étale, (2) $Z_V:=Z\cap\Psi^{-1}(V)\to V$
  finite, (3) $Z_V\to\mathbb{A}^1_V$ a closed immersion. Remark 1.3: after shrinking $U$ also (4)
  $Z_V=\Phi^{-1}\Phi(Z_V)$. Remark 1.2 reduces to $X$ affine, $Z$ a principal divisor, $p$ closed.
- **Deshmukh–Hogadi–Kulkarni–Yadav's Theorem 1.1**: over $S=\operatorname{Spec}R$, $R$ a Noetherian domain
  with all residue fields infinite; $X$ smooth, irreducible, equidimensional of relative dimension $d$,
  $Z\subset X$ closed, $z\in Z$ a closed point over $s$ with $\dim Z_s<\dim X_s$; after Nisnevich
  neighbourhoods of $s$ and of $z$, conditions (1) to (5) of that theorem. **It does not cover
  $\mathbb{Z}_{(r)}$**, whose closed point has a finite residue field; the authors say the finite case is
  work in progress there. So the two statements over $\mathbb{Z}_{(r)}$ stay as planned in milestone 2,
  step 4.

Colliot-Thélène–Hoobler–Kahn's Theorem 3.1.1 is in §9 (read later the same day). Not read: Gabber's paper.
More sources, from Konrad's lists of the same day, are in §7.

**Finite fields may not need the lemma for the definition.** Morel's Remark 1.17 (pp. 30–31) says: if
$S(F)\to S(F(T))$ is injective for every $F$, then $S$ is an unramified $\mathcal{F}_k$-datum exactly when
its extension to $k(T)$ is one, and "this allows us to reduce the checking of several Axioms like (A4) to
the case $k$ is infinite"; the proof of Corollary 1.41 uses the same reduction through Remark 1.19. The
injectivity is part of (HA). If this carries the whole proof of Theorem 1.46 as far as the sheaf on all
morphisms goes (to check line by line; I read the remark and the first lines of the proofs, not every use
of the lemma), then milestone 2 needs the lemma over infinite fields only, in Morel's local form, and
Hogadi–Kulkarni's theorem is needed only for what the plan does not touch (strong and strict
$\mathbb{A}^1$-invariance over finite fields). To check as well: whether the proof over an infinite field
needs it perfect, since $k(T)$ is not perfect for finite $k$.

## 6. What the formalized Stacks project offers (survey of 2026-12-14)

Konrad, 2026-12-14: look closely at Axiom's formalization of the Stacks project for pieces around Gabber's
lemma and the rest of this plan, as inspiration for our own code; assume its quality is low; ours aims at
mathlib's level or higher. It stays what `lean-stacks-comparison.md` §1 decided: not a dependency, nothing
copied; a docstring may cite the Stacks tag.

**How it was surveyed.** `AxiomMath/Stacks` at commit `0fda226` (2026-12-05, still its head), 64,216 Lean files,
441 of them in the human-reviewed `StacksCore`. Four read-only passes, one per row group below, read
statements, docstrings and import lines and compared with the vendored mathlib and TauCeti; I then checked
that the declarations named here exist with the stated shape. No proof was read in full, nothing was built,
and "absent" rests on searches by tag and keyword.

**What it does not have at all:** the presentation lemma (its "Gabber" files are the affine analogue of
proper base change), the Nisnevich topology, Milnor–Witt K-theory, unramified sheaves, Gersten or Rost
complexes, higher K-theory, categories with duality, forms on vector bundles, Bousfield–Kan completion,
homotopy groups of Kan complexes, analytification.

**Worth imitating** (statement and proof route; paths under `StacksFrontier/` unless marked):

| For | Piece | Where | Notes |
|---|---|---|---|
| M1 (HA) | Milnor's exact sequence for $F(T)$: kernel of the total residue is the constants, and it is onto | `AlgebraicGeometry/Chow/MilnorNorm/MilnorExactSequence.lean` | TauCeti has the residues and the graded pieces of the degree filtration (`polynomialFiltrationGradedEquiv`); only the assembly is missing. Take the place at infinity from TauCeti, not from charts of $\mathbb{P}^1$ as there. |
| M1/M2 (B5) | key lemma: in a Noetherian local domain of dimension 2 the tame symbols of the height-one primes sum to zero (tags 02QJ, 0EAX) | `AlgebraicGeometry/Chow/Symbols/Reciprocity.lean` | only $K_2\to\bigoplus K_1\to K_0$, by about 27,000 lines on determinants of periodic complexes; no regularity assumed. For regular rings and every degree a direct proof is ours to find. |
| M2 | Bass–Tate norms on $K^M_*$ ($N_\varphi=-\partial_\infty$ of a lift with one residue; `IsMilnorNorm`) | `AlgebraicGeometry/Chow/MilnorNorm/{SimpleNorm,FieldNorm,NormResultant}.lean` | only if a proof of ours needs transfers; Morel's route avoids them. Independence of the tower is not proved there. |
| M2 lemma | generic projection from a point: finite, and near a regular point a closed immersion or étale (tags 0B1P, 0B1Q) | `AlgebraicGeometry/Variety/Projective/{FiniteProjection,GenericProjection}.lean` | in projective space over an algebraically closed field only; the affine form over an infinite field is ours. Its closure is about 760,000 lines. |
| M2 lemma | finite, unramified, one point in the fibre, purely inseparable residue field: a closed immersion near it (tag 04DG) | `AlgebraicGeometry/Etale/UniversallyInjectiveUnramified/FiniteUnramified.lean` | short, shallow; not in mathlib or TauCeti. |
| M3 | pullback and dual keep short exact sequences of vector bundles exact (stalkwise splitting) | `AlgebraicGeometry/Chow/VectorBundleKZeroPullback.lean`, `AlgebraicGeometry/Modules/DualShortExact.lean` | what turns TauCeti's vector bundles into an exact category with duality. |
| M3 | vector bundles as a pseudofunctor, from mathlib's pseudofunctor of modules and a full-subcategory property | `AlgebraicGeometry/Descent/VectFpqcSingletonStack.lean` | the route is mathlib only. |
| M3 | derived dual of a perfect complex and its bidual (tag 08DQ); $K_0$ of vector bundles against $K_0$ of perfect complexes (tag 0FDJ) | `Topology/Sheaves/Cohomology/InternalHom/PerfectDual.lean`, `AlgebraicGeometry/Perfect/` | statements only; several competing notions of "perfect"; too deep to follow. |
| M4 | the limit of a tower of Kan fibrations is a fibration (tag 08NX); cosimplicial Dold–Kan (tag 019I); a surjective quasi-isomorphism of simplicial abelian groups is a trivial fibration (tag 08P1) | `AlgebraicTopology/SimplicialSet/`, `AlgebraicTopology/DoldKan/Cosimplicial.lean` | the cosimplicial resolution of a monad and the totalization are in neither library, nor there. |
| M5 | Brown representability and: the localizing subcategory generated by a set of compact objects has a right adjoint (tags 0GYG, 0A8F, 0A8G) | `CategoryTheory/Triangulated/{WeakBrownRepresentability,BrownRepresentability,LocalizingAdmissible}.lean` | about 2,000 lines on mathlib alone; neither mathlib nor TauCeti has it. This is the abstract half of the effective cover; write it on TauCeti's `localizingClosure`, with the adjoint as data. |
| any | $K_0$ of an abelian category and of a Serre quotient | `StacksCore/CategoryTheory/GrothendieckGroup/` | the one human-reviewed piece near the plan. |

**Where TauCeti is already ahead**, so nothing is taken: residues, ramification and specialization of Milnor
K-theory; linear Noether normalization over infinite fields; étale coordinates on a smooth scheme; elementary
distinguished squares for the Nisnevich topology; dimension theory and regularity of smooth schemes;
henselization; vector bundles with duals, the bidual equivalence, pullback with its coherence, and the affine
comparison with finite projective modules (`AlgebraicGeometry/VectorBundle/`, 69 files); homotopy groups of
Kan complexes, simplicial groups, $\lim^1$ of towers; the cohomological dimension of the absolute Galois
group of a field.

**Quality, as seen.** The same notion under many names (fourteen for the tame symbol, five $K_0$, at least
four "strictly perfect"); theorems as long existentials and conjunctions where a definition belongs; leaf
statements whose imports reach hundreds to thousands of files; proofs hidden in private lemmas; universe and
index types pinned ad hoc; hypotheses written with `let` and `letI` inside statements. No `sorry` and no
axiom was seen.

**What this changes in the plan.**
- Milestone 1: `FiniteCdLevelFour` is a definition on TauCeti; (HA) for Milnor K-theory is an assembly.
- Milestone 2: the lemma's ingredients are mostly in TauCeti; missing are the generic projection in affine
  form, tag 04DG, and the lemma itself. With §5, possibly over infinite fields only.
- Milestone 3: steps 1 and 2 start from TauCeti's vector bundles; missing are the exact structure, the
  exactness of pullback and dual, the forms, and everything homotopical.
- Milestone 5: the abstract existence of $f_0$ has a model; that `SH(S)` is triangulated and compactly
  generated is still all ours, and stays the riskiest step.
- So milestones 1 and 3 are smaller than estimated in §2 and milestone 2 may be. The sizes are to be set anew
  once Colliot-Thélène–Hoobler–Kahn is read; the order of the milestones is unchanged.

## 7. More literature on the lemma (Konrad's lists, 2026-12-14)

Konrad sent two lists and three links. Each item was looked up; "read" means by me in the named copy, "by
fetch" means a fetch of the arXiv page reported it and I did not see the text. The lists were not exact:
*Beilinson–Lichtenbaum phenomenon* and *$\mathbb{A}^1$-connectivity of motivic spaces* are both by Bouis and
Kundu (not by Kelly, nor by Elmanto–Hoyois–Iwasa–Kelly), the lemma over Noetherian domains is
Deshmukh–Hogadi–Kulkarni–Yadav's, and the $C_2$-equivariant lemma is Bachmann's alone.

| Source | How | What it has for the lemma |
|---|---|---|
| Bachmann, *Strongly $\mathbb{A}^1$-invariant sheaves (after F. Morel)*, arXiv 2406.11526v1 (`4f36073add7cad21`) | read: Theorem 2.1, Remark 2.2, Corollary 2.4, Definition 3.1 | the global form over any field: $X$ smooth, $Z$ closed everywhere of positive codimension, $z\in Z$; an open $X'\ni z$, a smooth affine $S$ and an étale $\varphi\colon X'\to\mathbb{A}^1_S$ with (a) $Z'=Z\cap X'\to S$ finite, (b) $Z'\to\mathbb{A}^1_S$ a closed immersion, (c) $\varphi^{-1}(\varphi(Z'))=Z'$. Remark 2.2: infinite fields by Gabber 1994, §3, finite fields by Hogadi–Kulkarni. The notes give a complete proof of Morel's theorem "strongly implies strictly" and are the modern account to read beside Morel. Their Milnor–Witt sheaf is the naive one, generated by units of the sections (footnote 2: differs in general from Morel's), so it is not our `KMW`. |
| Hoyois, *Gersten exactness for motivic spectra*, note of 2026-10-23 on his homepage (`4cc400d8169a9567`) | read: Proposition 3.1, Theorem 3.3 | uses the lemma as: an open $U$ around $x_1,\dots,x_r$ and an étale $\varphi\colon U\to\mathbb{A}^1_V$, $V$ open in an affine space, with $\varphi(Z\cap U)$ closed in $\mathbb{P}^1_V$ and $\varphi$ an isomorphism over it; from Colliot-Thélène–Hoobler–Kahn, Theorem 3.1.1 for infinite $k$ (several points), from Hogadi–Kulkarni, Theorem 1.1 for finite $k$ (one point). No new proof of the lemma. |
| Schmidt–Strunk, arXiv 1602.08356v3 (`967b32b5dee5254c`) | read: Theorem 2.1 | over a henselian discrete valuation ring with infinite residue field, Nisnevich-locally around $z$: a cartesian square to $\mathbb{A}^1_V$, $p$ étale, $Z\to\mathbb{A}^1_V$ closed, $Z$ finite over $V$. |
| Bouis–Kundu, *Beilinson–Lichtenbaum phenomenon for motivic cohomology*, arXiv 2506.09910 (v1 of 2025-06-11; a v2 of 2026-07-27 simplifies the proof) | by fetch: Theorem E of the introduction = Corollary 2.25 | over a henselian local base, **with no hypothesis on the residue fields**: $X$ smooth, $Z$ fibrewise of positive codimension; a Nisnevich neighbourhood $X'$ of any point, a smooth $T$ and an étale $\psi\colon X'\to\mathbb{A}^1_T$ giving a Nisnevich square, $\psi(Z')$ finite over $T$. Finite residue fields by hypersurface sections in place of hyperplane sections. |
| Bouis–Kundu, *$\mathbb{A}^1$-connectivity of motivic spaces*, arXiv 2512.10712v2 | by fetch: abstract, introduction | uses the corollary above for a shifted connectivity theorem over any qcqs base; no lemma of its own. |
| Bachmann, arXiv 2310.08125v2 (`0611ad8e65962280`); Sandeep–Sawant, *An equivariant version of the Gabber presentation lemma* (`56a6c67d62925169`); Belfiori, arXiv 2609.21771 | read: Bachmann's and Sandeep–Sawant's main theorems; Belfiori by fetch (abstract) | equivariant forms over infinite fields, for $C_2$ and for finite abelian groups. The atlas's equivariant theory is the classical one, so no placeholder needs them. |
| Druzhinin, arXiv 2512.01923v1 | by fetch: abstract, parts of the text | Gersten's conjecture for K-theory on henselian local schemes smooth over a discrete valuation ring; presentations of presheaves, no lemma of Gabber's form in the parts read. Not needed. |

Not found: lecture notes of Kelly on presentation lemmas in mixed characteristic (one search, and a search of
arXiv); a paper of Elmanto–Hoyois–Iwasa–Kelly with the lemma. Hoyois's *six operations* paper (in the cache)
does not contain the words "presentation lemma".

**What this changes.** Nothing in the target: milestone 2 wants Morel's local form over an infinite field, and
the proof to follow is still Colliot-Thélène–Hoobler–Kahn's or Gabber's, neither read yet. Two remarks: the
statement "does not cover $\mathbb{Z}_{(r)}$" of §5 is about Deshmukh–Hogadi–Kulkarni–Yadav; by Bouis–Kundu a
Nisnevich-local lemma over such a base exists, which would matter only if Morel's construction were ever
carried to a discrete valuation ring (not planned). And Bachmann's notes should be read in full before
milestone 1 starts, since they redo what Morel's §1 and §2 need the lemma for.

## 8. The Grothendieck–Serre line: the lemma in two steps (2026-12-14)

Konrad asked whether a further list (presentation lemmas in mixed characteristic, the theories behind them)
gives us anything new, and to read Česnavičius. Read: Česnavičius, *Grothendieck–Serre in the quasi-split
unramified case*, arXiv 2009.05299v7 (`f922ad1617547938`): §1.5, the head of §3, Lemmas 3.1 and 3.2 (statements),
Proposition 3.6 with the start of its proof, Proposition 4.1 with its proof, Lemmas 6.1 to 6.3 with the proofs
of 6.2 and 6.3, Remark 6.4. Not read: Panin's and Panin–Stavrova's papers of that list.

**What is new for us: the lemma splits into two statements with separate proofs.**

1. **A fibration into curves** (Proposition 3.6 (vii); Proposition 4.1 over a semilocal Dedekind ring). Over
   a field, as the paper quotes the part of Colliot-Thélène–Hoobler–Kahn's Theorem 3.1.1 that it uses: for $V$
   smooth, affine, irreducible of dimension $d$ over $k$, points $v_1,\dots,v_m$ and $Z\subset V$ closed of
   codimension $>0$ there is a $k$-map $V\to\mathbb{A}^{d-1}_k$, smooth at every $v_i$, over which $Z$ is
   finite. The paper takes this from that theorem when $k$ is infinite or imperfect and proves it itself for
   perfect $k$, finite ones included, by hypersurfaces of large degree (a Bertini lemma after Gabber's *On
   space filling curves*, weighted projective spaces and blowups). The finiteness is in both cases: proper
   and quasi-finite.
2. **The curve step, Lindel's trick** (Lemma 6.3). $R$ semilocal, $C$ flat and affine over $R$ with
   Cohen–Macaulay fibres of pure dimension 1, $Y\subset C$ and $Z\subset C^{\mathrm{sm}}$ closed and
   $R$-finite, and for every maximal ideal with finite residue field $Z$ has, in each degree, fewer closed
   points than $\mathbb{A}^1$ (nothing to check for infinite residue fields). Then there are an affine open
   $C'\supset Y\cup Z$ and a quasi-finite flat $R$-map $C'\to\mathbb{A}^1_R$ that maps $Z$ isomorphically onto
   a closed $Z'$ with $Z\cong Z'\times_{\mathbb{A}^1_R}C'$; so it is étale along $Z$. Lemma 6.1 removes the
   condition on the numbers of points by a finite cover étale along $Z$, which is where the statement stops
   being Zariski-local.

Morel's Lemma 15 has the shape of step 2 after step 1: its base $S$ is the local scheme of
$\mathbb{A}^{n-1}_F$ at a point, its conclusion is an étale map to $\mathbb{A}^1_S$ that is a closed immersion
on $Y$, with $Y$ finite over $S$.

**The proof of step 2 is elementary**, and its tools are at hand: choose a function on the affine $C$ with
prescribed values on the first-order neighbourhoods of the closed points of $Z$ (Lemma 6.2: the residue field
of a closed point of a smooth curve is generated by one element); the quasi-finite locus is open (tag 01TI;
mathlib has Zariski's main theorem); flatness by the fibrewise criterion (TauCeti's `Flat/LocalCriterion`);
étale near $Z$ by checking on the closed fibres; a closed immersion on $Z$ by Nakayama (mathlib); a section
of a separated étale map is open and closed; prime avoidance (mathlib). The closed-immersion criterion of tag
04DG and the "unramified at a regular point of the right dimension is étale" of §6 are the same two checks
in another dress.

**What it means for milestone 2.** State and prove the lemma as these two, over an infinite field only if
Morel's Remark 1.17 holds up: step 1 by a generic linear projection (TauCeti's linear Noether normalization
gives the finiteness; that the projection is smooth at the given points is the affine form of tag 0B1Q and
is ours), step 2 as above. That is a smaller and better-cut job than "Gabber's lemma" as one block.

**Open, and not to be guessed.** How exactly Morel's local form follows: after step 1 the fibre through $z$
can meet $Y$ in several points, and Morel's $Y$ is the part of it in the local scheme at $z$, which he states
to be finite over $S$; also the case of a point $z$ that is not closed. Colliot-Thélène–Hoobler–Kahn's
Theorem 3.1.1 has to be read for this; I have it only as quoted above.

**The rest of that list** adds nothing to the plan: Popescu's theorem passes from smooth schemes to regular
local rings, which our sheaves on $\mathrm{Sm}/k$ do not need; Poonen's method (Hogadi–Kulkarni's
introduction confirms they use it) and Gabber's Bertini lemma are for finite fields; patching and mixed
characteristic are outside the plan. Two of its claims are wrong: Schmidt–Strunk needs an infinite residue
field, so it does not cover $\mathbb{Z}_{(p)}$, and Belfiori's paper has one author.

## 9. Colliot-Thélène–Hoobler–Kahn, read (2026-12-14)

Konrad added the paper to the library. Read: Colliot-Thélène, Hoobler, Kahn, *The Bloch–Ogus–Gabber
theorem* (the authors' file, 68 pages, `c91cb86240562539`), §3.1 to §3.6 in full: Theorem 3.1.1,
Corollary 3.1.2 and the whole proof. Not read: the rest of the paper; Gabber's paper of 1994.

**Theorem 3.1.1 (Geometric Presentation Theorem).** $X$ smooth, affine, irreducible of dimension $d$ over an
infinite field $k$ (no perfectness is asked), $t_1,\dots,t_r\in X$ any points, $Z\subset X$ closed of
codimension $>0$. Then there are $\varphi=(\psi,\upsilon)\colon X\to\mathbb{A}^{d-1}\times\mathbb{A}^1$, an
open $V\subset\mathbb{A}^{d-1}$ and an open $U\subset\psi^{-1}(V)$ containing the $t_i$ with

1. $Z\cap U=Z\cap\psi^{-1}(V)$;
2. $\psi|_Z$ is finite;
3. $\varphi|_U$ is étale and defines a closed immersion $Z\cap U\hookrightarrow\mathbb{A}^1_V$;
4. $\varphi(t_i)\notin\varphi(Z)$ if $t_i\notin Z$;
5. $\varphi^{-1}(\varphi(Z\cap U))\cap U=Z\cap U$.

Corollary 3.1.2: $Z\cap U\to V$ is finite and the square of $Z\cap U$, $U$, $\varphi(Z\cap U)$,
$\mathbb{A}^1_V$ is cartesian. This is the form Hogadi–Kulkarni and Bachmann state (§5), with several points.

**The proof.** $\varphi$ is **linear** in the coordinates of an embedding $X\subset\mathbb{A}^N$, and one
generic choice does everything:

- Lemma 3.2.1: reduce to closed points $s_i\in\overline{\{t_i\}}$ (an open set containing $s_i$ contains
  $t_i$) and to $Z$ a principal divisor.
- Theorem 3.2.2: a non-empty open set $\Omega$ of linear maps such that for $\varphi\in\Omega(k)$: $\psi|_Z$
  is finite; $\varphi$ is étale at the $t_i$ and at the finite set
  $S=\bigcup_i\psi^{-1}(\psi(t_i))\cap Z$; $\varphi|_S$ is radicial; (4) holds.
- Lemma 3.3.1: finiteness, by an explicit open set (the leading coefficients of integral equations).
- Lemmas 3.4.1, 3.4.2, over an algebraically closed field: étale at $S$, injective on $S$, by the dimensions
  of incidence varieties and Chevalley's theorem. Lemma 3.4.3: descent of the open set to $k$ (conjugates,
  then $p^n$-th powers).
- Lemma 3.5.1: $V$, by Nakayama's lemma (étale and radicial at $S$ gives a surjection modulo the maximal
  ideals of the $\psi(t_i)$; the source prints "isomorphism", which cannot be meant, since the left side is
  not finite. $k[Z]$ is finite over $k[U_1,\dots,U_{d-1}]$). Lemma 3.6.1: $U$.

So the source does not split the lemma as §8 does; the curve step is done by the generic linear $\upsilon$.

**What it settles.**

- The fibre of $Z$ through $t_i$ may contain other points (the set $S$); the theorem keeps them and gets
  the closed immersion over an open $V$, not over a local base. Morel's Lemma 15 states finiteness of the
  local $Y$ over a local $S$; that does not follow from Theorem 3.1.1 by localizing. Whether it holds as
  printed is not settled here (for a curve $Y$ a cleverer $\psi$ can do it; mine). We do not need it: the
  ring statement (G) of the work-package file follows from Theorem 3.1.1 by localizing at the point.
- Points that are not closed need no separate argument (Lemma 3.2.1).
- The field is infinite; perfect is not asked. This matters if finite fields go through $k(T)$.

**A shorter route for what we need (mine).** For (G) only one point matters, so the incidence varieties and
the descent can be avoided: take $\psi$ linear, finite on $Z$ (Lemma 3.3.1) and with independent
differentials at a closed point $s$; take $\upsilon$ any function (not linear) that completes $\psi$ to
étale coordinates at $s$, generates $\kappa(s)$ over $\kappa(\psi(s))$, and takes at the other points of the
fibre $S$ values with a different image; then Nakayama's lemma at the one point $\varphi(s)$, as in Lemma
3.5.1. This uses $\kappa(s)/k$ separable. It replaces packages 2.1, 2.2 and 2.4 of the first version of the
work-package file, and Česnavičius's Lemma 6.3 (§8) is then not needed over an infinite field.
