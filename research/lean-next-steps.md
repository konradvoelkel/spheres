# Lean: the next steps after v0.5.0

> **Plan, 2026-12-16.** Konrad chose the five parts and asked for this plan. **Built: the clean-up (§2), the first C₂ proofs E1–E3
> (§4), the Freudenthal spike F1 and, on 2026-12-17, Freudenthal's theorem (§5).** What comes next is Konrad's decision. Decided: **nothing goes to mathlib or TauCeti yet, it is only prepared**. Still open: the decisions in §8.
> The order and the routes are proposals. A route marked **ours** is an argument checked by reading, not in Lean.

State (2026-12-17): 2,404 statements, all on definitions; 43 proved (36 classical, 7 over `C₂`); 108 atlas items have no statement.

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

### What is missing

| Group | Items | Waits for |
|---|---|---|
| C₂-stable, rational 6 and 2-complete 5 | 11 | nothing: groups only |
| Over ℝ, η-periodic, `π^s_m[1/2]` | 2 | nothing: groups only |
| `pi_kq` | 2 | nothing: `KQ` is defined |
| Maps out of a sheaf of sets (`abh_p1_freudenthal_iso`, `abh_quadrics_complex_realization_onto`) | 2 | functions on the set level |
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
| M9 | `KMW_naive` (generators and relations over a ring, S), `Hmot` (M to L), `FA1` (by its universal property, M) | 3 | M | – |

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
| E4a | `c2_trivial_target_sign_row`, `c2_trivial_target_two_sign_row` | For a trivial action on `X`, `M_1` is a space of based maps on an interval, so contractible; then the sequence for `b = 2` | S | E1 |
| E4b | `c2_equivariant_degree`, `c2_sign_suspended_self_maps` | `0 → ℤ → C2Pi p q p q → ℤ → 0`: the first map is injective because its composite with the underlying degree is `1 + (−1)^{b+q} = 2` for `b = q` | M | E2 |
| E5 | `c2_freudenthal_iso`, `c2_freudenthal_edge` | Compare the sequences before and after a suspension; the three conditions of the statement should come from the underlying sphere, the fixed points, and the fibre of `(Ω^σ Σ^σ X)^{C₂} → X^{C₂}` | L | E1, F6 (done) |

**E1–E3 are built (2026-12-16)**; the seven statements are proved unchanged. The lifting form alone proves them: strict lifting composes, so
neither exact sequences nor base points enter (`CubeLifting.lean`, `EquivariantRestriction.lean`, `EquivariantRange.lean`). E3 was not only
formal: the two colimits have different index shifts, and the comparison needs that a class that dies stably dies after finitely many
suspensions (`exists_suspendsToOne`). The fibration, its fibre and the exact sequence for E4 are in `EquivariantFibration.lean`: the
fibre is `Ω^{b+1} X`, TauCeti's `piLoopSpaceMulEquiv` turns its groups into those of `X`. Not there yet: that the boundary and the fibre map are
homomorphisms in this form, and the identification of the composite with the underlying map, which E4b needs.

E1–E4 use only `Equivariant.lean`, `EquivariantHomotopy.lean` and proved classical facts, so they are independent of all other
parts. In E3 the zero of the colimit and the isomorphism are formal; the two identities for `c2FixedPoints` under suspension exist.

Not planned: `fixed_points_split`, `fixed_points_onto_2w` and `fixed_points_split_2w`. The sequence alone does not give them.

**Stop rule.** If the hemisphere pullback is awkward with `RepSphere`, use `EqMaps` and `CylinderModel` (`EquivariantMapping.lean`) before
changing any definition.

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

V1–V3 are the goal of this part. V4 and V5 each start with a page that checks the route against the definitions. Not planned:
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
- **Files that everybody touches**: `Core.lean`, the generated library, `STATUS.md`, `TODO.md`, `CHANGELOG.md`. Whoever proves or adds a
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
