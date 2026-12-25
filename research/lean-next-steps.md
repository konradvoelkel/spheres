# Lean: the next steps after v0.5.0

> **Plan, 2026-12-16.** Konrad chose the five parts and asked for this plan. **Built: the clean-up (§2), the first C₂ proofs E1–E3
> (§4), the Freudenthal spike F1 and, on 2026-12-17, Freudenthal's theorem (§5), the first motivic values V1–V3 (§6), E4a (§4) and the stable groups SU, SO, Sp with the six rules of their stable range (`ClassicalStableGroups.lean`, SPEC §13.36).** What comes next is Konrad's decision. Decided: **nothing goes to mathlib or TauCeti yet, it is only prepared**. Still open: the decisions in §8.
> The order and the routes are proposals. A route marked **ours** is an argument checked by reading, not in Lean.

State (the numbers are written by `scripts/status_numbers.py`): <!--n:lean.statements-->4,494<!--/n--> statements, all on definitions; <!--n:lean.proved-->173<!--/n--> proved (<!--n:lean.proved.classical-->63<!--/n--> classical, <!--n:lean.proved.groups-->60<!--/n--> about the groups, <!--n:lean.proved.c2-->42<!--/n--> over `C₂`, <!--n:lean.proved.motivic-->4<!--/n--> motivic); <!--n:lean.missing.motivic-->30<!--/n--> motivic atlas items have no statement, nor have <!--n:lean.missing.groups-->4<!--/n--> items about the groups, among them the maps of the exceptional atlas (`G₂`, `F₄`, `E₆`, `E₇` and `E₈` are defined since 2026-12-18, `ExceptionalGroups.lean`; every cell of that atlas has a statement); <!--n:lean.open-->656<!--/n--> open values have nothing to state and are counted as open.

> **What remains (2026-12-17, end of the first Lean portion).** Proved since the plan: stable SU/SO/Sp, E4a, E4b (`q = 1` and `q ≥ 2`), Freudenthal,
> the underlying map of the sign and trivial suspensions. Open, in the order I would take them:
> 1. **F2 converse** (`IsCartesianUpTo` from `m`-connected maps of homotopy fibres): step 1, the five lemma (`SerreFiveLemma.lean`), is built but is *not
>    needed* by the cheaper route; step 2 (fibrewise mapping-path space, sections extend over the cube, assembly; 600–900 lines, three files) is not started.
>    Then F7 (Freudenthal for `n`-connected spaces) and F8 (Blakers–Massey); no atlas statement depends on them.
> 2. **E5** (`c2_freudenthal_iso`, `c2_freudenthal_edge`): **proved 2026-12-18** (`EquivariantFreudenthal.lean`), not by the five lemma but by compressing cubes
>    cell by cell of `S^{bσ}` (`CubeCompression.lean`, `EquivariantCompression.lean`); the route is in `lean-track-plan.md`, T5.
> 3. **The two Adams rules** `j_so_injective/surjective` (`jHomStable`; compatibility of `jHom` with the block embeddings, sign choice is Konrad's, §7.2 of `lean-refactoring.md`).
> 4. **V4, V5** (`𝔾ₘ` smash powers, the simplicial circle): a design page first; the `𝔸¹`-invariance of the sheafified quotient is the risky step.
> 5. 43 motivic atlas items still have no statement (M4 is built, `KMW_naive` of M9, and M5 with most of M6 by a universal property, 2026-12-18); the unproved statements are counted in `STATUS.md`.
>
> The order of work since then is in `research/lean-track-plan.md` (ten milestones T1–T10); the plan from here, in work packages for several
> sessions, is proposed there (2026-12-18) and waits for Konrad.

## 1. The result in short

1. **Clean-up** (§2, K1–K8). The built parts go first, because they touch many files. Two points (`𝔾ₘ` without
   sheafification, the pointed fibrant replacement) come before any motivic proof.
2. **Missing statements** (§3, M1–M9). About a quarter need only groups or existing sheaves and can start at once. Most of the
   rest wait for two definitions: localized sheaves (M4) and the completed motivic sphere (M5).
3. **First C₂ proofs** (§4, E1–E5). One exact sequence, from removing the top free cell of `S^{bσ}`, gives eleven statements.
   It needs no Freudenthal theorem and no Blakers–Massey theorem.
4. **Freudenthal, then Blakers–Massey** (§5, F1–F8). Rezk's proof, with one change (ours): Hatcher's Proposition 4K.1 replaces
   fibrewise truncation and the descent theorem for homotopy pushouts. One spike (F1) decides whether this works.
5. **First motivic values** (§6, V1–V5). `𝔾ₘ` is rigid, so its homotopy sheaves need no computation of a fibrant replacement: four
   statements.

Sizes: S is one or two files, M several files, L a theory of its own. They are estimates.

## 2. Clean-up

**Built on 2026-12-16** (what is left of it: `TODO.md`). The source is `lean-refactoring.md`; § numbers in this table are its sections. No statement changes, except in K5.

| Package | Content | Size | Needs | Touches |
|---|---|---|---|---|
| K1 | Outdated docstrings (§2.1), the three `maxHeartbeats` (§2.3) | S | – | Milnor, Morel, motivic headers |
| K2 | Named category instances; the transparency option only on 35 declarations (§2.2, **built**) | S | K1 | 78 files |
| K3 | The three replaced proofs, 911 lines fewer (§3.1–3.3, **built**) | S | K2 | `MorelSymbolTheories`, `MorelFlag`, `MorelB4Generation` |
| K4 | Lemmas upstream already has, things we have twice, superfluous hypotheses (§2.4–2.7) | M | K2 | many files, one commit per point |
| K5 | `𝔾ₘ` as the restriction of TauCeti's sheaf, sections `Γ(U)ˣ` by `rfl` (§4.1) | S | K2, §8.1 | `SmoothNisnevich`, two generated statements |
| K6 | Homotopy presheaves on the **pointed** fibrant replacement (§3.5) | M | K2 | `MotivicHomotopy` and everything on it |
| K7 | Rest of §3.1 (`KM` as an instance, the sequence (HA)) and §3.3; spectra of an endofunctor; one small-object lemma (§4.5, §4.6) | M | K3, K6 | Milnor files; `SpectrumColimits`, `MotivicFibrant`, `EffectiveCover` |
| K8 | Preparation for upstream, see below | M | K4, K5, K7 | new folders only |

- The patches for K2 and K3 exist locally (`CLAUDE.local.md`) and apply to `9380976`. **Apply them first**: every later commit on
  these files makes that harder.
- K1–K3 are one session, one after the other. After K2, the Milnor and Morel work (K4, K7) and the motivic work (K5, K6) touch
  different files and can run in parallel.
- **K8, what "prepared" means.** Two folders, `ForMathlib/` and `ForTauCeti/`. Each file there imports only its target library, has the
  copyright header, `module`/`public import`, the subject's namespace, docstrings without our milestones, and no
  `set_option`. A list in `research/` gives for each file the target, the topic, and the date of the last search for a counterpart
  upstream. Start with the "ready first" table in §6 of the note. No fork, no branch elsewhere, no PR, no issue.
- Not in this plan: the spheres as one-point compactifications (§3.4, L). It rewrites the files under E5, so decide after E4.
  The redesigns §4.2–4.4, §4.7 and §4.8 stay where they are.

## 3. The missing statements

**M1–M3 are built (2026-12-17)**: 25 items, 74 statements; 108 items without a statement became 83. **M4 is built (2026-12-18)**: 16 items
and six cells of a table, 22 statements; 83 became 67. The tables below are the plan as it was before. What differs from it:

- M4: one definition, `AbSheaf.tensor F A` (the sheaf associated to `U ↦ F(U) ⊗ A`, `LocalizedSheaves.lean`), gives `F[1/n]`, `F ⊗ ℚ` and
  `W[1/2] ⊗ π^s_m`; `AbSheaf.torsion F n` is the kernel of `n`. An item on the level of sections tensors the groups, `F(k) ⊗ A` (SPEC §5.7).
  Without a statement stay: the seven items over a field with `cd k ≤ 2` (the requirement has no Lean rendering yet; decided 2026-12-18: the
  cohomological dimension of the absolute Galois group, package A3 of `research/lean-track-plan.md`); the three with the rational Adams eigenspaces of
  K-theory (`KadamsQ`, no definition); `afh_rational_vanishing_above_weight` (it rationalizes sheaves of sets and of groups too);
  `aery_uniform_torsion_bound` (its bound names no number, and it is uniform over all fields).

- M1: the stable `C₂` groups are finitely generated by Segal 1971 (Proposition 5 and the sentence after it), so one source covers all 11 items.
- M2: `PiKQ` needed a definition after all, the very effective cover (`VeryEffectiveCover.lean`).
- M3: ten items have a statement. Without one stay: the three open cells without a bound (`spec_z_pi_3_2_of_s_3_2`, `pi1_s1_gm_open`,
  `pi1_s1_gm_contractions_open`); `abh_s3_first_stem_desuspends`, which compares two cells in a note; the two rational bounds of
  Asok–Wickelgren–Williams (M4); and `𝐤𝐪` over `Spec ℤ` and in characteristic 2, because `KQ` is meant for 2 invertible.

### What is missing

| Group | Items | Waits for |
|---|---|---|
| C₂-stable, rational 6 and 2-complete 5 | 11 | nothing: groups only |
| Over ℝ, η-periodic, `π^s_m[1/2]` | 2 | nothing: groups only |
| `pi_kq` | 2 | `KQ` on homotopy symmetric forms: the two items are over `Spec ℤ` and in characteristic 2, where the source's `KQ` (Calmès–Harpaz–Nardin) is not known to be ours (found 2026-12-18, `lean-track-plan.md`, decision 24) |
| Maps out of a sheaf of sets (`abh_p1_freudenthal_iso`, `abh_quadrics_complex_realization_onto`) | 2 | the `𝔾ₘ`-suspension on the set level is built (2026-12-18); missing is the simplicial suspension in degree 0 (`π₀(ΩK) ≃ π₁(K)`, the exchange of loops with the homotopy fibre), or the two rules cut at the level of groups (`lean-track-plan.md`, decision 25) |
| Open values | 17 | see M3 |
| A bound by `π^s_n[1/p]` (`zargar_weight_zero_away_from_p`) | 1 | nothing: groups only |
| `KMW_naive`, `Hmot`, `FA1` | 3 | one definition each |
| η-periodic over a field: `two_part`, `W_tors`, `W_half_pi_s` | 3 | M4 |
| Characteristic inverted 19, rationalized 5 | 24 | M4 |
| Completed at 2 (25), at 3 (2), at 2 and η (1), and two qualifiers | 30 | M5 |
| Map rules after completion at 2, 3, 5, 7 | 13 | M5 |

Together 108.

### Packages

| Package | Content | Items | Size | Needs |
|---|---|---|---|---|
| M1 | Localized **groups** (`⊗ ℚ`, `⊗ ℤ[1/p]`, `⊗ ℤ_p`), as for the classical atlas | 14 | S | – |
| M2 | `pi_kq` as a term | 2 | S | – |
| M3 | Bounds of open values as "there is an injection" or "there is a surjection", as for the classical atlas | ≤ 17 | M | M2; two rational ones M4 |
| M4 | **Localized sheaves**: `F[1/n]`, `F ⊗ ℚ`, `F ⊗ A` for a group `A`, the `n`-torsion of `F` | 27 | M | K5 (same file) |
| M5 | **The completed sphere** `𝟙^∧_ℓ` and `𝟙^∧_{2,η}` with their homotopy sheaves | – | L | K6, K7 |
| M6 | The completed values and the two qualifiers | 30 | M | M5 |
| M7 | The completed map rules | 13 | M | M5, and the realizations on completions |
| M8 | `stab_motivic` and `complex_unstable` on the set level | 2 | M | K6 |
| M9 | `Hmot` (M to L), `FA1` (by its universal property, M). `KMW_naive` is stated (2026-12-18): `MilnorWittK.degree R n`, the presentation over the ring, which is Röndigs's Definition 2.1 | 2 | M | – |

**M5 and M6 (2026-12-18), by the universal property instead of a construction.** `MotivicCompletion.lean` defines what an `ℓ`-completion of an object of
`SH(S)` is (complete: at most one map from every object on whose homotopy sheaves `ℓ` is invertible; a completion: initial among the maps to complete
objects), proves that two completions are isomorphic, and the generator states the completed stable items for every completion of the sphere
(`SphereCompletion k ℓ`, `CompletedStablePi`): 22 items, 65 statements. This avoids the cofibres and the homotopy limit; the price is that existence is not
proved, so the statements are conditional on it. Left of M6: the completion at 2 and `η` (one rule and the two qualifiers; it needs the action of `η` on
the homotopy sheaves of a spectrum), three values with a symbol (`K^M_2/8`, `H^{2,m+2}`), `ormsby_padic_hz_quotient` (its bound is not a term) and the
unstable `pi_6_4_of_s_3_2_three_part`. M7 (13 map rules) needs the realizations on completions.

**Order.** M1, M2 and M9 can start now. M4 is the one to do early: it unlocks the most items for its size. M3 follows M2. M5 is the
large one and unlocks 43 items, so its design deserves a short note first. M6 and M7 can run in parallel after it.

**Only one session at a time edits the generator** (`scripts/atlas/`, `sync_lean_stubs.py`), because M1, M2, M3, M4, M6 and M7 all change
its rendering. A second session can meanwhile write the Lean definitions of M4, M5 or M9.

**Where a statement could become false or weaker:**

- **Completion is not a tensor product in general.** `π_*(X^∧_ℓ) = π_*(X) ⊗ ℤ_ℓ` needs finitely generated groups. For the C₂-stems (M1)
  this has to be located in a source, item by item. For motivic sheaves it is false in general, hence M5. Inverting a
  number and rationalizing are harmless.
- **M5 must complete the sphere, not its homotopy sheaves**: the sequential homotopy limit of `𝟙/ℓⁿ`. Cofibres and that limit do not exist yet for
  our spectra.
- **M3**: at least `spec_z_pi_3_2_of_s_3_2` records no bound. It stays without a statement, with that reason. Where the data say
  "not known to be onto", the statement must not say more. For `pi1_s1_gm_open` the source has an epimorphism onto
  `K^MW_i`, but the entry does not record it as a bound; that is a change of the data, to be checked at the locator first.

## 4. First C₂ proofs

**The route (ours).** Write `X = S^{p,q}`, `n = a − b` and `M_b = Map_*(S^{bσ}, X)^{C₂}`, so that `C2Pi p q a b = π_n(M_b)`.
An equivariant map on `S^{bσ}` is an equivariant map on `S^{(b−1)σ}` together with an extension to **one** closed hemisphere `D^b`; the
other follows. So `M_b` is the pullback of `M_{b−1}` along the restriction `C(D^b, X) → C(∂D^b, X)`, which is a Hurewicz fibration
(TauCeti, `isHurewiczFibration_restrict`). The fibre is `Ω^b` of the underlying sphere, and this gives

    π_{n+1}(M_{b−1}) → π_a(S^p) → C2Pi p q a b → C2Pi p q (a−1) (b−1) → π_{a−1}(S^p),

where the third map restricts to `S^{(b−1)σ}`. At `b = 0`, `M_0 = X^{C₂} = S^{p−q}`, and the composite of all restrictions is `c2FixedPoints`.

| Package | Statements | Argument | Size | Needs |
|---|---|---|---|---|
| E1 | – | The pullback and the sequence, for any target `X`; also the lifting form: `M_b → M_{b−1}` lifts `(Iⁿ, ∂Iⁿ)` when `X` is `(n+b−1)`-connected. This covers `n = 0` and every base point | M | – |
| E2 | `c2_fixed_points_trivial_source`, `c2_fixed_points_below_underlying`, `c2_fixed_points_underlying_edge`, `c2_unstable_vanishing`, `c2_unstable_sign_target_vanishing` | `π_i(S^p) = 0` for `i < p` (proved). So restriction is bijective for `a ≤ p−1` and onto for `a = p` | S | E1 |
| E3 | `fixed_points_negative`, `c2_stable_negative_vanishing` | E2 on each term of the colimit | S | E2 |
| E4a | `c2_trivial_target_sign_row`, `c2_trivial_target_two_sign_row` | **Built (2026-12-17, `EquivariantTrivialTarget.lean`).** For a trivial action on `X`, `M_1` is a space of based maps on an interval, so contractible (the contraction `f ↦ f ∘ P_t` pulls the trivial coordinate to 1); then the sequence for `b = 2` | S | E1 |
| E4b | `c2_equivariant_degree`, `c2_sign_suspended_self_maps` (both **built** 2026-12-17) | `0 → ℤ → C2Pi p q p q → ℤ → 0`: the first map is injective because its composite with the underlying degree is `1 + (−1)^{b+q} = 2` for `b = q` | M | E2 |
| E5 | `c2_freudenthal_iso`, `c2_freudenthal_edge` (both **built** 2026-12-18, `EquivariantFreudenthal.lean`) | Each suspension is induced by a map of `C₂`-spaces `X → ΩΣX`, `X → Ω^σΣ^σX`; such a map, connected on the underlying spaces and on the fixed points, induces a bijection on `π_n` of the based `C₂`-maps out of `S^{bσ}` in a range (one free cell at a time, by compressing cubes relative to their boundary; no exact sequence, so `π₀` and all base points come along). The three conditions come from the underlying sphere, the fixed points of the trivial suspension (`S^{p−q}`), and the fixed points of the sign suspension (the fixed-point map of `S^{p+1,q+1}` below `p`) | L | E1, F6 (done) |

**E1–E3 are built (2026-12-16)**; the seven statements are proved unchanged. The lifting form alone proves them: strict lifting composes, so
neither exact sequences nor base points enter (`CubeLifting.lean`, `EquivariantRestriction.lean`, `EquivariantRange.lean`). E3 was not only
formal: the two colimits have different index shifts, and the comparison needs that a class that dies stably dies after finitely many
suspensions (`exists_suspendsToOne`). The fibration, its fibre and the exact sequence for E4 are in `EquivariantFibration.lean`: the
fibre is `Ω^{b+1} X`, TauCeti's `piLoopSpaceMulEquiv` turns its groups into those of `X`. Not there yet: that the boundary and the fibre map are
homomorphisms in this form, and the identification of the composite with the underlying map, which E4b needs.
E4b, `q = 1`: **built (2026-12-17, `SphereReflection.lean`, `EquivariantSignCircle.lean`, `EquivariantSignRow.lean`)**: `c2_sign_suspended_self_maps`
is proved. The route: `0 → π_p(S^p) → C2Pi p 1 p 1 → π_{p-1}(S^{p-1}) → 0` is exact (`c2FixedPoints_eq_one_iff`, evaluation at the
south pole of `S^0` lifts all cubes). The first map is injective because its composite with the underlying map is the square
(`c2UnderlyingHom_signFiberMap`): the underlying class of `signFiberMap γ` is `[Γ]·(τ_*[Γ])⁻¹` (`underlying_signFiberMap`, an explicit
homotopy of the two halves of the circle `S^σ`), the action `τ` of `-1` is a determinant `-1` reflection of `S^p` (`c2Underlying_smul`), which
acts by inversion on `π_p(S^p)` (`SphereReflection.lean`: TauCeti's sign of the determinant on `Hₙ` and the Hurewicz map), and `π_p(S^p) ≅ ℤ` has no
torsion.
E4b, `q ≥ 2`: **built (2026-12-17, `EquivariantDegreeRow.lean`)**: `c2_equivariant_degree` is proved by the same exact sequence with the cast-free
exactness `c2FixedPointsHom_eq_one_iff_gen` (from `evalSouth_succ_eq_one_iff`). Injectivity of `i` does not go through the degree of `i γ` (the homotopy
between two collapses of the `q`-cube is the obstacle there) but through the identity: `e = [id_{S^{p,q}}]` has underlying class of infinite order
(`c2UnderlyingHom_idLoop_orderOf`: the underlying loop is a relative homeomorphism `(I^p, ∂) → (S^p, *)`, hence TauCeti's collapse up to a
self-homeomorphism, `exists_homeomorph_of_relHomeo`). The reflection `ρ` of the first sign coordinate (`rhoHom`) keeps the fixed-point class and
inverts the underlying class, so `e · ρ(e)⁻¹ ∈ ker φ = range i` has underlying class `u(e)²`, of infinite order; `injective_of_infinite_order`. Not
built and not needed: the `Ω^{q-1}X` route (currying `S^{(m+1)σ} → X` to `S^σ → Ω^m X` was built as a draft and dropped, never committed).

E1–E4 use only `Equivariant.lean`, `EquivariantHomotopy.lean` and proved classical facts, so they are independent of all other
parts. In E3 the zero of the colimit and the isomorphism are formal; the two identities for `c2FixedPoints` under suspension exist.

Not planned: `fixed_points_split`, `fixed_points_onto_2w` and `fixed_points_split_2w`. The sequence alone does not give them.

**Stop rule.** If the hemisphere pullback is awkward with `RepSphere`, use `EqMaps` and `CylinderModel` (`EquivariantMapping.lean`) before
changing any definition.

### The underlying map and the suspensions (2026-12-17)

Done (`EquivariantUnderlying.lean`): `c2Underlying_c2SignSuspension` and `c2Underlying_c2Suspension`, up to the coordinate permutations
`signPerm` (sphere, degree `(-1)^{p-q}`) and `trivRot` (cube). What remains, in this order:

1. **The sign suspension for `b = 0`.** The proof needs `NeZero b` only for `repCube_succ_ne_neg` (`smash_ne_neg` wants `NeZero k`). For `b = 0`:
   `repCube 0` is the non-base point of `S⁰` (the south pole); show `smash 0 0 0 1 (southPole, c) = c` coordinatewise (`dep (southPole) = 2`,
   so `den = 4`, and `vec` is `c` reindexed), hence `signCubeSmash 0 = repCube 1` and the homotopy is `refl`.
2. **The permutations act by `±1` in the stable range.** `permSphere (signPerm p q)` is a homeomorphism of degree `(-1)^{p-q}`: its action on
   `π_n(S^{p+1})` is `±1` only stably (in general `(-ι)∘α = -α + [ι,ι]∘H(α)`); on `stabClassical` it is `±1`. Likewise `congrEquiv (trivRot a b)`
   is `(-1)^b` on `π_n`, `n ≥ 2` (a transposition of two cube coordinates is the inverse). Neither is in the library yet.
3. **The `ρ`-suspension.** `c2RhoSuspensionHom` is sign after trivial: needs that `sphereSuspensionHom` commutes with a reindexing of the cube that fixes
   the last coordinate (not proved), then the underlying map of a `ρ`-suspension is `perm_* Σ² (underlying)`.
4. **The cocone and the map out of the colimit.** With 2 and 3 the maps `±stabClassical ∘ c2UnderlyingHom` on the terms of `c2StableSequence` are
   compatible for a choice of signs `ε_n`; define them out of `C2StablePi`, then the stable underlying map `π^{C₂}_{s,w} → π^s_s`.
   Also open there: that `C2StablePi` does not depend on the start, and that `c2Stab` is a homomorphism and independent of the term (TODO).

## 5. Freudenthal, then Blakers–Massey

**Freudenthal's theorem is proved (2026-12-17), by route (b) below, not by F2–F5.** `freudenthal_iso` and `freudenthal_edge` hold
unchanged, and with them `π₀ˢ ≅ ℤ` and its rational version. The proof, in three new files:

1. `SimplyConnectedCW.lean`: a simply connected space has a CW approximation with one `0`-cell and no `1`-cells (TauCeti's
   construction without its first step).
2. `FibreHomology.lean`: over a simply connected base, if the fibres have no homology in degrees `1 … m−1`, and `p` is injective on `Hₘ`
   and onto on `Hₘ₊₁`, then `Hₘ` of the fibres vanishes. TauCeti's comparison of two fibrations over the cells of a skeleton, applied to
   `p` and the identity of the base, replaces the spectral sequence.
3. `Freudenthal.lean`: this and Hurewicz's theorem, applied to `σ : Sⁿ → ΩSⁿ⁺¹`. TauCeti has the homology of `ΩSⁿ⁺¹`, which is zero in the
   degrees `n+1 … 2n−1`.

Why the change of route: the packages F2–F5 rebuild a calculus of squares, while route (b) uses what TauCeti has proved since. **What it does
not give**: Freudenthal for `n`-connected spaces (F7) and Blakers–Massey (F8). For those, F1 stands and F2 is next; `isNConnected_succ` in
`Freudenthal.lean` holds for every map to a simply connected space and may shorten F7.

The rest of this section is the plan as it was before.

### Sources

- **Rezk**, [*Proof of the Blakers–Massey theorem*](https://rezk.web.illinois.edu/freudenthal-and-blakers-massey.pdf) (19 January 2015,
  9 pages), read in full. It translates the HoTT proof of Lumsdaine, Finster and Licata back into homotopy theory: Freudenthal
  in §2, Blakers–Massey in §3, with a common toolkit in §1.
- **A bachelor thesis on Freudenthal's theorem that Konrad supervised** (2020, unpublished, local copy; our reading notes are local too). It writes
  Rezk's proof of Freudenthal out for spaces, with the point-set conditions. It does not treat Blakers–Massey.
- **Hatcher**, *Algebraic Topology*: Proposition 4K.1 (pp. 476–478), Theorem 4.23 and Corollary 4.24 (pp. 360–361), read.
- **May**, *A Concise Course*, chapter 11 §3 (pp. 86–89), read: the classical proof of excision. The dimension count at its centre is only
  sketched there, as May says.
- Not read yet: the [HoTT mechanization](https://arxiv.org/abs/1605.03227) and the [generalized theorem](https://arxiv.org/abs/1703.09050).

In the pinned versions, neither mathlib nor TauCeti has either theorem; TauCeti's roadmap lists Freudenthal, so **look again at the current
TauCeti before F2**.

### The route

Rezk's Freudenthal proof: for `G = ΩΣX`, compare the rows `X ← X∨X → X` and `G ← G×X → G`. Both homotopy pushouts are
contractible, and both squares are cartesian in a range. Hence so is the square from `σ : X → G` to a map of contractible spaces, which
says that `σ` is highly connected. Blakers–Massey is the same idea with a larger diagram (his (3.3)).

**The change (ours).** Rezk glues by fibrewise truncation and descent (his 1.11–1.16). None of this exists in Lean. But in both proofs the
squares satisfy more than he asks: the maps of fibres are isomorphisms up to a degree **and onto in the next one**. For such squares the
gluing step is Hatcher's Proposition 4K.1, whose proof only subdivides a cube. It needs no truncation, no model structure and no cube theorem.
The reason in each case: the map of fibres is highly connected by his Lemmas 1.10 and 3.5, or has a section that is (the right square of
(2.2)).

**Indices.** Rezk's "`n`-connected map" is TauCeti's `IsNConnected f (n+1)` (his Remark 1.6). `Sⁿ` is `(n−1)`-connected, so his theorem
says that `σ` is bijective on `π_i` for `i < 2n−1` and onto for `i = 2n−1`: exactly `freudenthal_iso` and `freudenthal_edge`.

| Package | Content | Size | Needs |
|---|---|---|---|
| F1 | **Spike**: state "cartesian up to `n`" by Hatcher's lifting condition (ii) for `1 ≤ i ≤ n`, at all points, and prove 4K.1 for a space with two open sets | M | – |
| F2 | The calculus: equivalence with the maps of homotopy fibres; pasting; 4K.1 for double mapping cylinders (`DoubleCyl` is a start) | M | F1 |
| F3 | `Sⁿ ∨ Sⁿ → Sⁿ × Sⁿ` is `(2n−1)`-connected in TauCeti's index: one `2n`-cell is attached | S | – |
| F4 | The homotopy pushout of `G ← G×X → G` is contractible: pull the path fibration back along the two open cones of `ΣX` | M | – |
| F5 | Freudenthal for `σ : Sⁿ → ΩSⁿ⁺¹` | M | F2, F3, F4 |
| F6 | `freudenthal_iso`, `freudenthal_edge`: compare `σ` with TauCeti's suspension, then pass to the colimit in `stabClassical` | S | F5 |
| F7 | Join connectivity (Rezk 1.9, 1.10) for arbitrary spaces, by CW approximation; Freudenthal for `n`-connected spaces | M | F5 |
| F8 | **Blakers–Massey**: reduce to a contractible pushout (§3.2), the diagram (3.3), Lemmas 3.4, 3.5, 3.7, then 4K.1 again; homotopy excision as a corollary | L | F2, F7 |

F1, F3 and F4 can run in parallel. F4 is the step where a careful reader of Rezk stops: he gives it in one sentence. The open-cover form
avoids the question whether pullback preserves homotopy pushouts, since the preimages of two open sets are two open sets.

**F1 is built (2026-12-16): the route works.** `CartesianUpTo.lean` (with `CubeSubdivision.lean`) defines `IsCartesianUpTo` by Hatcher's
condition, with path spaces instead of mapping cylinders, and proves 4K.1 for a map `p : X → Y` and two open sets that cover `Y`
(`IsCartesianUpTo.of_isOpen_cover`). The hypothesis is on the squares from the part over `U ∩ V` to the parts over `U` and `V`; a condition
on the three parts of a square one at a time is not enough (the counterexample is in the header). What it means for the next packages:

- **F2 starts with the equivalence**: `IsCartesianUpTo h (m+1)` if and only if all maps of homotopy fibres are `IsNConnected m`. It is checked
  on paper only, and is probably the main cost of F2. Pasting and invariance then follow from the fibres, not from cubes.
- **Indices**: Freudenthal for `Sⁿ` uses degree `2n`; Blakers–Massey, in Rezk's `m`, `n`, degree `m + n + 2`.
- **F2, looked at on 2026-12-17 (no Lean written).** `IsNConnected` in TauCeti speaks of `π_k(X,x) → π_k(Y,f x)`, our `IsCartesianUpTo` of
  cube lifting into mapping-path spaces. Both directions are needed: the input squares of Rezk's (2.2) and (3.3) are cartesian because the
  maps of fibres are connected (Lemmas 1.10, 3.5), and the output (`X₀ → Y₀` highly connected) is read off from a square whose bottom
  map is a weak equivalence. TauCeti's `isNConnected_iff_of_mem_serreFibrations` (`SerreFibration/Connected.lean`) is the bridge for
  the fibre statement of a Serre fibration; applied to `MappingPathSpace f → Y` it should turn the lifting condition into connectivity of
  the maps of fibres. This is a file of its own (estimate 400–600 lines), then F7 and F8 on top.
- **F2, 2026-12-17: the output direction is built** (`CartesianFibres.lean`). `IsCartesianUpTo.isNConnected`: a square cartesian up to
  `m + 1` over contractible homotopy fibres of `f` makes `f'` `m`-connected (the fibres of `endpoint f'` are filled by `exists_extension`;
  then TauCeti's Serre criterion). Used: the homotopy extension property of the cube boundary and `isNConnected_iff_of_mem_serreFibrations`.
  **Open, the exact goals.** (1) Done for weakly contractible fibres (`isNConnected_of_weaklyContractible`, 2026-12-17); still open: "the fibres of a
  fibration that is a homotopy equivalence are weakly contractible", to start from an equivalence `f`. (2) The converse, `IsCartesianUpTo`
  from connected maps of homotopy fibres: a finite five lemma for maps of Serre fibrations over the identity base (about 400 lines, adapting
  TauCeti's 469-line `isWeakHomotopyEquivalence_iff_forall_fiberMap`) and the step from an `m`-connected comparison map to the cube
  condition. (3) Pasting and invariance. Nothing of (1)–(3) is started.
  **F2 converse, state of 2026-12-17.** Done: `SerreFiveLemma.lean`, `isNConnected_of_commSq` (a map of Serre fibrations over a weak
  equivalence of bases whose maps of fibres are `m`-connected is `m`-connected; TauCeti's proof with the degrees counted: onto on `π_k` uses
  onto on `π_k` and one-to-one on `π_{k-1}` of the fibres, one-to-one on `π_k` uses one-to-one on `π_k` and onto on `π_k`). Open: the step
  from connectivity to `IsCartesianUpTo h (m+1)`, in the form `(∀ y', (MappingPathSpace.map a b h restricted to hoFibre f' y' → hoFibre f (b y')).IsNConnected m) →
  IsCartesianUpTo h (m+1)`. What was found while planning it:
  * TauCeti has no relative lifting for `m`-connected maps (`RelHomotopyGroup` is pointed, sides constant), so the route through `g : P' → Q`
    needs a general compression lemma. **A cheaper route avoids `g` and the five lemma:** use the *fibrewise* mapping-path space
    `W = {(w', Γ) | Γ : I → P, endpoint ∘ Γ constant = b (endpoint w'), Γ 0 = map w'}` with `W → Q = Y' ×_Y P`, `(w', Γ) ↦ (endpoint w', Γ 1)`.
    Its fibre over `(y', w)` is the homotopy fibre of the fibre map over `w`, so it is `(m-1)`-connected by hypothesis (via
    `isNConnected_iff_of_mem_serreFibrations` and `MappingPathSpace.isWeakHomotopyEquivalence_incl`, as in `CartesianFibres.lean`).
  * (a) `W → Q` is a Serre fibration: a relative lift of a 2-cube `(τ, s)` with `openBox` data, from `exists_lift_pathsIn`, family version.
  * (b) Sections extend: for `v : I^i → Q` and `ŵ : ∂I^i → W` over `v`, `i ≤ m`, there is `w : I^i → W` over `v` extending `ŵ`
    (contract `v` linearly, lift the homotopy on `∂ × I`, fill the end in the fibre by `exists_extension_cubeBoundary`, then lift over the
    pair `(I^i × I, ∂ × I ∪ I^i × 1)`, which is an `openBox`).
  * (c) Assemble: `Ψ₀` from `exists_lift_pathsIn` (`W := univ`); `v z = (φ' z, Ψ₀ (1, z))`, `ŵ z = (ψ' z, const)`; (b) gives `Ψ'` and fibre paths
    `Γ_z` from `map (Ψ' z)` to `Ψ₀ (1, z)`. Then `Ψ` comes from one more `openBox` lift over `I_s × I_{t} × I^i`: at `s = 0` the lift
    `Ψ₀ (2t, ·)` followed by `Γ`, over the base homotopy `K_s (t) = φ ((1-s) min (2t, 1) + s t, z)`, the sides fixed (`ψ`, and `map Ψ'` at `t = 1`);
    the lift at `s = 1` is `Ψ`. Estimate: 600-900 lines, three files. Nothing of (a)-(c) is written.

  **The reduction for (2), worked out 2026-12-17.** Put `Q = Y' ×_Y P` (pairs `(y', w)` with `b y' = endpoint w`, `P = MappingPathSpace f`) and
  `g : P' → Q`, `w' ↦ (endpoint w', map a b h w')`. Both `P' → Y'` and `Q → Y'` are Hurewicz fibrations (`Q → Y'` is the base change of
  `endpoint f`), `g` is a map over `Y'`, and its map of fibres over `y'` is the comparison `hoFibre f' y' → hoFibre f (b y')`. The data of
  `IsCartesianUpTo` in degree `i` is exactly a relative lifting problem for `g` (a path in `P` ending at `g(Ψ' z)` over `b φ' z` is the same as a
  point of `Q` up to path lifting). So: fibre maps `m`-connected ⟹ (finite five lemma: since the pin `main-2026-12-17` TauCeti's
  `TopCat.isNConnected_of_commSq`, of which `SerreFiveLemma.lean` is now a corollary) `g` is `m`-connected ⟹ (relative lifting for `m`-connected maps, strict on the boundary up to
  homotopy extension) the cube condition. Neither implication has a Lean proof; each is a file.
- **F5**: the right square of Rezk's (2.2) does not commute strictly for ordinary loops, and our definition needs strict squares. Use Moore
  loops (TauCeti has them) or take the bottom row from the open-cover form of F4. Settle this before F5.

**The other ways** (written before F1, not needed now):
(a) homotopy excision after May or Hatcher; TauCeti has the approximation lemma that avoids a point (`AvoidPoint`), but not the dimension
count that the proof needs;
(b) homology: compare `Sⁿ → ΩSⁿ⁺¹` by the Serre spectral sequence and the relative Hurewicz theorem, with `n = 1` by hand. This gives
F6 but not F8. Try (b) first if only the two atlas statements matter. (**This is the way that was taken.**)

**What it unlocks.** F6 proves two map rules and opens E5. It is also a prerequisite for `hopf_edge_suspension_iso` and the first stems; those
need more (`lean-wanted-lemmas.md`). F8 proves no atlas statement by itself. Its value is for homotopy theory in Lean, and for later
metastable arguments.

## 6. First motivic values

**The route (ours).** If a pointed presheaf of sets `Y`, seen as a discrete space, has one point on `∅`, sends distinguished squares to
pullbacks and is `𝔸¹`-invariant, then it is motivically fibrant: lifting against a pushout product with `∂Δ[n] → Δ[n]` is then a
unique extension. So `Y → R Y` is an objectwise homotopy equivalence (lifts are unique up to homotopy, `MotivicLiftUnique.lean`), and the
homotopy of `R Y` is that of `Y`. For `𝔾ₘ` the conditions hold: it is a Nisnevich sheaf (K5, and TauCeti's `isPullback_of_isSheaf`), and
`Γ(U × 𝔸¹)ˣ = Γ(U)ˣ` because `U` is reduced (TauCeti's `isReduced_of_smooth`).

| Package | Statements | Argument | Size | Needs |
|---|---|---|---|---|
| V1 | – | Such a `Y` is fibrant; `Y → R Y` is bijective on all `π_n`, **including `π₀`**, for which the homotopy argument is still missing | M | K6 |
| V2 | `gm_discrete_vanishing`, `gm_pi_0_0` | `S^{1,1}` is `𝔾ₘ` (unitors); higher homotopy of a discrete space is trivial; `π₀` is `𝔾ₘ`, already a sheaf | S | V1, K5 |
| V3 | `gm_pi_1_1`, `gm_higher_contractions` | A unit of `A[t, t⁻¹]`, `A` a domain, is `u tⁿ`: so `(𝔾ₘ)_{−1} = ℤ`. Locally constant functions on `𝔾ₘ × U` come from `U`: so `ℤ_{−1} = 0` | M | V2 |
| V4 | `gm_smash_discrete_vanishing`, `gm_smash_higher_contractions` | `𝔾ₘ^{∧q}` is discrete and `𝔸¹`-invariant, but not a sheaf. Needed: sheafification is invisible to `R`, and keeps `𝔸¹`-invariance | M to L | V1 |
| V5 | `simplicial_circle_contracted`, `simplicial_circle_higher_vanishing` | The circle is `Bℤ`; fibrant up to equivalence if `H¹_Nis(U, ℤ) = 0` for smooth `U` | L | V3 |

**V1–V3 are proved (2026-12-17), with the statements unchanged.** V1 is `MotivicDiscrete.lean` (local discrete spaces are fibrant, and the
comparison with `R Y`, including `π₀`) and `MotivicDiscreteLoops.lean` (the `𝔾ₘ`-loops); V2 is `MotivicGm.lean`; V3 is `LaurentUnits.lean`,
`GmLaurent.lean` (the units of `A[t, t⁻¹]` for reduced `A`, locally `u tⁿ`) and `MotivicGmValues.lean` (the sheaves). `k` need not be perfect.
They cost CI five small TauCeti modules, each under a second.

V4 and V5 are open. Each starts with a page that checks the route against the definitions. Not planned:
`morel_vanishing`, `motivic_stable_vanishing` and every value with `K^MW`; they need Morel's connectivity and Hurewicz theorems.

These proofs are about our definitions. That the definitions are those of the literature rests on what the headers of
`MotivicHomotopy.lean` and `MotivicHomotopySet.lean` list.

## 7. Order

| Wave | Runs in parallel | Afterwards |
|---|---|---|
| 1 | K1 → K2 → K3 · E1 → E2 → E3 · F1, F3, F4 · M1 → M2 | The C₂ ranges are proved; the Freudenthal route is decided |
| 2 | K5 → K6 → V1 · K4 · E4a, E4b · F2 → F5 · M3; the definitions of M9 | |
| 3 | V2 → V3 · K7 · F6, then E5 · M4; the design note for M5 | Freudenthal; the first motivic values |
| 4 | F7 → F8 · M5 → M6, M7 · M8 · K8 · V4, V5 | |

- The C₂ and Freudenthal tracks need new files only. They can start now, next to the clean-up.
- **Files that everybody touches** (as of 2026-12-16; since 2026-12-18 the notions are in one file per atlas and the theories in one folder per area,
  `research/lean-track-plan.md` §6): `Core.lean`, the generated library, `STATUS.md`, `TODO.md`, `CHANGELOG.md`. Whoever proves or adds a
  statement regenerates and commits them in one step, right after the build.
- If only some of it is done: K1–K3, E1–E3 and F1 give the most for the least work.

**Done means**, for a proof package: the generated statement is proved unchanged, `#print axioms` shows the three standard axioms, the module
builds, `sync_lean_stubs.py --check` and `pytest` pass, and `STATUS.md` has the new count. If a route marked "ours" fails, the package stops with the
exact goal. No hypothesis is added and no definition is changed to get through.

## 8. Decisions for Konrad

1. **Decided and built (K5), with a proved isomorphism to the former definition.** `𝔾ₘ` as the restriction of TauCeti's sheaf (`lean-refactoring.md` §7.4). It changes the definition under two generated statements, which
   become sharper. V2 needs it, or a comparison proof instead. Recommended: yes.
2. **One orientation for the realization maps** (§7.2 there). It changes signs of atlas maps. Nothing in this plan depends on it.
   Recommended: yes, the stable one, in a commit of its own after K6.
3. **Settled**: Freudenthal's theorem is proved by route (b) of §5; F1 stays the start for Blakers–Massey.
