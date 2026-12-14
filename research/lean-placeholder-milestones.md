# Replacing every Lean placeholder: five milestones

> **Status (2026-12-14): a proposal, written on Konrad's request; nothing of it is started.** Decided so far:
> the placeholders become definitions on mathlib and TauCeti, not axioms and not structures that axiomatize a
> theory (Konrad, 2026-12-14, for the Q-construction and hermitian K-theory); the sheaves on all morphisms
> `KMSm`, `KMWSm`, `GWSm`, `WittSheafSm` are Morel's, not sheaves built from the rings of sections (Konrad,
> 2026-12-14); `EtalePi` is the homotopy group of the Bousfield–Kan $\ell$-completion of the classical sphere,
> not of an étale homotopy type of schemes (Konrad, 2026-12-14). Open: the order of the milestones (§4). The
> sizes are estimates of mine; the sources named "to read" were not read for this note.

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
- **Gabber's lemma over finite fields.** If it turns out much larger than over infinite fields, the sheaves
  on all morphisms could be defined first for infinite fields; that would leave the statements over every
  perfect field on a placeholder and is not proposed here.
