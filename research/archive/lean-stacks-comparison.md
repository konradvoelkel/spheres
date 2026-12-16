# The formalized Stacks project, companion statements, and the gaps in the Lean track

> **Decided and archived 2026-12-16:** Stacks is not a dependency (`DEVELOPMENT_PLAN.md` §1), the companions are built, and the gaps that are left are
> sorted into packages in `research/lean-next-steps.md` §3. The text is of 2026-12-07. Konrad asked three things:
> - whether Axiom's formalization of the Stacks project should be a base for our definitions, beside
>   mathlib and TauCeti;
> - whether placeholder-free "companions" such as GW(ℝ) ≅ ℤ² and K₂ᴹ(𝔽_q) = 0 can sit next to the
>   motivic statements;
> - what the real gaps in the Lean track are.
>
> His instruction was "use TauCeti and ditch the Stacks idea if appropriate". §1 says it is
> appropriate. §4 lists the decisions that are his.

This note continues `research/archive/lean-tauceti-comparison.md` and `research/archive/lean-proof-campaign.md`.

## 1. Stacks: not a dependency now

**What it is.** `AxiomMath/Stacks` is Apache-2.0. It was checked at commit `0fda226`, dated
2026-12-05.
- It is Lean v4.37.0-rc1 on mathlib `6b934b0`, which is 102 commits newer than TauCeti's `9a422c5`.
- It has about 64,000 modules in two tiers: `StacksCore`, which is human-reviewed, and
  `StacksFrontier`, which is AI-written.
- Declarations carry `@[stacks TAG]`.
- It has no tags and no olean cache yet.

**Two experiments**, run in scratch copies, not in the repository:
1. **Our `lean/` with mathlib `6b934b0`, TauCeti and Stacks.** This fails in two TauCeti modules:
   - `Algebra/Homology/ModuleCat/Biprod`: an unused simp argument, which is an error under TauCeti's
     linter options;
   - `LinearAlgebra/QuadraticForm/Basic`: "Invalid alternative name `h`".

   Each new mathlib breaks TauCeti somewhere. TauCeti repairs that only when it moves its own pin.
2. **Stacks' `MilnorKTheory` module on our mathlib `9a422c5`.** It builds, in 323 s. The mathlib
   cache could not be fetched for the mixed dependency tree, so mathlib was built from source.

**What it would give us.** Its relevant content is the étale site and étale cohomology, big sites,
henselian rings, Chow groups, and Milnor K-theory of a field. TauCeti has all the pieces our
placeholders could use (§2), and its Milnor K-theory duplicates Stacks'. Neither has a site of smooth
schemes, 𝔸¹-invariance, or a motivic space.

**Cost.** Stacks would add a third mathlib pin, with no tags to pin to and no cache. Every update would
mean a cold mathlib build, and would depend on whether TauCeti happens to build at Stacks' mathlib.

**Verdict.** Do not depend on Stacks. (2026-12-14: what it has that is worth imitating for the placeholder
plan, piece by piece, is in `lean-placeholder-milestones.md` §6.)
- Re-check it when it publishes tags and a cache, or when it shares a mathlib commit with a TauCeti
  tag.
- Where Stacks has a notion that a placeholder stands for, its docstring may cite the Stacks tag as
  the mathematical reference, without importing anything.

The site and the placeholder docs now say "what mathlib and TauCeti are missing" (SPEC §5.1, §5.5;
`lean/AtlasOfSpheres/Core.lean`).

## 2. What TauCeti already has, per placeholder

Checked against TauCeti `main-2026-12-06`.

| Placeholder | What TauCeti has | What is still missing |
|---|---|---|
| `AbSheaf k` | real since 2026-12-10 (`SmoothNisnevich.lean`: `Sm/k` with TauCeti's `nisnevichTopology`, sheafification through the affine smooth schemes) | homotopy invariance |
| `KM k n` | `TauCeti.MilnorK k` with `.degree n`, the Milnor K-groups of a field | the sheaf `𝐊ᴹₙ` |
| `GW k` | `TauCeti.WittGrothendieckRing k`, with `rank`, `signature`, and `RegularFormClass.eq_iff_rank_eq_and_signature_eq` | the sheaf `𝐆𝐖` |
| `WittSheaf k` | `TauCeti.WittRing k`, with `WittRing.equivInt : W K ≃+* ℤ` for real closed `K` and `WittRing.equivZModTwoOfIsSepClosed` | the sheaf `𝐖` |
| `FiniteCdLevelFour` | the cohomological dimension of profinite groups | the level (Stufe) of a field; `cd k` defined from the absolute Galois group |
| `MotSpace`, `MotSphere`, the homotopy sheaves, everything C₂ and étale-homotopical | nothing | everything |

So every algebraic object that the motivic values name has a TauCeti definition at the level of a
field. Only the sheaves, and the homotopy theory that produces them, are missing.

## 3. Companion statements

> **Built, 2026-12-07** (Konrad: "Build companions"). `lean/AtlasOfSpheres/Companions.lean`, SPEC §5.6. It turned out
> cheaper than estimated below: TauCeti already proves Kₙᴹ(𝔽_q) = 0 for n ≥ 2 (`MilnorK.finiteField_vanishing`), and
> its normal form x = p⟨1⟩ + q⟨−1⟩ over real closed fields gave GW(ℝ) ≅ ℤ² in 30 lines. W(ℝ) backs only the
> η-periodic stem 0: `or_eta_periodic_witt` needs −1 to be a sum of four squares, which fails in ℝ. The table
> below is the plan as it was.

A **companion** is a placeholder-free statement about a field that the motivic statement's value
reduces to. Example: Morel's π₀,₀(𝟙_ℝ) ≅ GW(ℝ) is stated against placeholders, and its value is
pinned down by GW(ℝ) ≅ ℤ². The companion is not the atlas statement and does not prove it. It proves
that the *value* is what the atlas says it is, on real definitions.

| Companion | Statement on TauCeti | Atlas statement it shadows | Effort |
|---|---|---|---|
| W(ℝ) ≅ ℤ | `Nonempty (TauCeti.WittRing ℝ ≃+* ℤ)` | the Witt sheaf in the η-periodic and motivic statements over ℝ | one line: `WittRing.equivInt`, given an `IsRealClosed ℝ` instance |
| W(ℂ) ≅ ℤ/2 | `Nonempty (TauCeti.WittRing ℂ ≃+* ZMod 2)` | `bh_eta_periodic_over_c` (π of the η-periodic sphere over ℂ is ℤ/2) | one line: `WittRing.equivZModTwoOfIsSepClosed` |
| GW(ℝ) ≅ ℤ² | `Nonempty (TauCeti.WittGrothendieckRing ℝ ≃+ ℤ × ℤ)` | `motivic_stable_pi_0_0_r` (π₀,₀ over ℝ ≅ GW(ℝ)) | short. The map x ↦ ((rank + sign)/2, (rank − sign)/2) counts the positive and negative squares. It is injective by `eq_iff_rank_eq_and_signature_eq`; it is onto because of ⟨1⟩ and ⟨−1⟩. Needs Sylvester's law in the form TauCeti has. A ring version, GW(ℝ) ≅ ℤ[C₂], is a stretch goal |
| K₂ᴹ(𝔽_q) = 0 | `∀ x : TauCeti.MilnorK.degree (GaloisField p n) 2, x = 0`, or `Subsingleton` | Morel's π₋₂,₋₂ ≅ 𝐊ᴹᵂ₂ over a finite field: K₂ᴹᵂ(𝔽_q) = K₂ᴹ(𝔽_q) = 0, since I²(𝔽_q) = 0. Which atlas items name 𝔽_q is still to check; or_eta_periodic_witt_fq is skipped today | modest, perhaps 100–200 lines. TauCeti proves the statement for Steinberg symbols in `AlgebraicK2` (`symbolSubgroup_eq_bot_of_finite`), but not for `MilnorK`. Either port that proof, or write the classical one: 𝔽_q^× is cyclic, so K₂ᴹ is generated by {g, g} = {g, −1}, and that symbol vanishes because −1 is a norm, or a sum of a square and a non-square |

**Where they would live.**
- A non-generated file `lean/AtlasOfSpheres/Companions.lean`, outside the generator. Each theorem's
  docstring names the atlas item it shadows.
- `scripts/atlas/lean_report.py` would read that name and list the companion on the item page,
  under the statement, as "the value, on TauCeti's definitions". It would also show the companion's
  own proof status.
- The audit already covers any file under `lean/`.
- SPEC §5 needs one paragraph, saying that a companion never changes the statement's proof status.

The friend's note proposed the same split ("mathlib-level shadows"). Some of the item ids it names,
for example a finite-field first-stem item, are not atlas ids. They have to be matched by hand.

## 4. The real gaps

`build/lean.json` of 2026-12-07 has 740 statements and **170 items without a statement**. Each one
has a reason on `/lean/#skipped`.

| Category | Count | What it would take |
|---|---|---|
| **localized** | 96 | Classical, 24 unstable and 18 stable: statable now with mathlib, as `TensorProduct ℤ G ℤ_[p]` (p-completion of a finitely generated group), `G ⊗ ℚ`, or `G ⊗ ℤ[1/p]`. This needs one adapter definition, `localize`, and a generator branch. Motivic and C₂, 54: these need a placeholder for the completed or localized sheaf (`AbSheaf.complete`, `AbSheaf.invertChar`), on the model of `AbSheaf.modN`. 13 of the 96 hold only after completion. That is the same rendering, with "after completion" as the hypothesis |
| **open** | 60 | 42 classical stable, 4 classical unstable, 14 motivic. About 54 of them carry a bound in the data, either `contains` or `surjects_onto`. They can be stated honestly as `∃ f : A →+ G, Function.Injective f` and `∃ f : G →+ A, Function.Surjective f`, and the item page would say "bound, not value". About 6 are open with no bound at all, and they stay unstated |
| **symbol** | 7 | New placeholders: `Hmot`, `KMW_naive`, `W_tors`, `FA1`, `W_half_pi_s`, `pi_s_odd` (used twice). Each one is a single `axiom` line, with its description in Core |
| **expression** | 3 | `is_prime` → `Nat.Prime`; `two_part` → `2 ^ padicValNat 2 n`. Generator work only |
| **qualifier** | 2 | "After completion at 2 and η". This comes after the localized rendering |
| **exponent** | 1 | `∀ x : G, p ^ e • x = 0`. Generator work only |
| **direct_sum** | 1 | Products of placeholder sheaves. This needs `AbSheaf.prod`, one more placeholder |

**Order by yield per effort.**
1. Classical localized: 42 statements, mathlib only. Some of them can be *proved* when the integral
   value is proved. For now that is none: all 42 are open.
2. Bounds: about 54 statements, generator plus page work. It makes "open" honest instead of silent.
3. The small renderings (expression, exponent): 4 statements, a few hours.
4. Motivic localized, qualifier, direct sum and symbols: about 63 statements, all against new
   placeholders. They are cheap, but they add to the list of what mathlib and TauCeti are missing.

## 5. The friend's note, point by point

1. *Keep the motivic types behind stubs.* Done: the placeholders are axioms in `Core.lean`, listed on
   `/lean/#placeholders`.
2. *Encode coordinates, bases, hypotheses, sheaf versus sections, and localization in the
   signature.*
   - Done for coordinates, bases (`[CharZero k]` and the like), the requires clauses, and sheaf versus
     sections.
   - Localization is the gap in §4, row 1.
3. *Be honest about bounds, extensions and open values.*
   - Extensions are done (`AbSheaf.IsExtension`).
   - Bounds are §4, row 2.
   - Open values without bounds are rightly unstated.
4. *Split out mathlib-level shadows.* This is §3.
5. *Mirror rule conditions and caveats.* Done in the docstrings: status, verification and reasons.
   The map rules' side conditions are part of the statement.
6. *A generator with a drift check.* Done: `scripts/sync_lean_stubs.py --check` runs in `check.sh`.

## 6. Decisions for Konrad

1. Drop Stacks as a dependency, and re-check it when it has tags and a cache (§1)?
2. ~~Companions~~: built (§3).
3. Gaps: build in the order of §4 (classical localized, then bounds, then the small renderings)?
   And are new motivic placeholders welcome for the rest? **Classical side built** (Konrad, 2026-12-07:
   "Start on them"; SPEC §5.7): 2127 statements, 84 items without one, 6 of them classical; with the bound
   `nonzero` (the same day) 79, 1 of them classical. The motivic
   placeholders are still his question.
