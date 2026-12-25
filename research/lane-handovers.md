# What the archived Lean lanes left open

> **Written 2026-12-21, when the five Lean lanes were archived** (`research/lean-track-plan.md`, "The lanes were archived").
> Until now their hand-over notes were kept only in the Lean track session's notes on Konrad's machine. A cloud session
> cannot read those, so this note copies from them what is still open. It leaves out what the commits, `lean/README.md`,
> `research/tauceti-plan.md` §§5–7 and `research/tauceti-prs/` already record, and it names library copies only in words.
> The briefs that use it: `research/interim-plan.md` §9 (I1.4, I1.5) and `research/cloud-work-packages.md` (C2).

## 1. Lane C: the Gysin sequence (C3; I1.5 finishes C3.3)

**Done and merged.** Each is sorry-free, with the standard three axioms:
- **C3.1, two rows `d` apart:** `ForTauCeti/Algebra/Homology/SpectralSequence/TwoRowsApart.lean`. It generalises Tau
  Ceti's `TwoRows.lean` from `d = 1` to `d ≥ 1`, giving degeneration at page `d + 2`, `E_{d+1} ≅ E_2` on the two rows,
  the edge maps and the five-term exact sequence with its splice. It is an upstream candidate beside `TwoRows.lean`.
- **C3.2a, the Serre spectral sequence in Gysin coordinates:**
  - `ForTauCeti/.../ShiftFiltration.lean` (an upstream candidate): `shiftFil`, `Convergence.shiftFil`.
  - `Theory/Foundations/SerreGysin.lean`: `serreStrongConvergence`, the strong convergence for any `p : E ⟶ B` into a CW
    complex. Tau Ceti has only the page-wise statement. The same file has `gysinEquiv`, `serreGysinSpectralSequence`,
    `serreGysinConvergence` and `serreGysin_exact`.
- **C3.2b, the sequence in homology:** `Theory/Foundations/SerreGysinHomology.lean`. Its main result is
  `serreGysin_exact_twistedHomology`. Hypotheses: `1 ≤ d`, `H_n(K; H_q F) = 0` for `q ∉ {0, d}`, `range p ⊆ K` and
  `m ≥ d + 1`. Conclusion: `H_{m+1}(K; H_0 F) → H_{m-d}(K; H_d F) → H_m(E) → H_m(K; H_0 F) → H_{m-d-1}(K; H_d F)` is
  exact.

**Open, with the sizes lane C estimated:**
- **C3.3 (I1.5), the classical Gysin sequence:**
  - trivialise the local systems over a simply connected base, and use `H_q(S^d)`;
  - the result is `… → H_{m-d}(B) → H_m(E) → H_m(B) → H_{m-d-1}(B) → …`, with its atlas cells;
  - size 300–500 lines, in `Theory/Foundations/`;
  - the objects are Tau Ceti's `twistedHomology`.
- **Low degrees `m ≤ d`:** the sequence with zero ends, `H_m(E) ≅ H_m(K; H_0 F)` for `m < d` and onto at `m = d`. About
  40–80 lines in `SerreGysinHomology.lean`.
- **An arbitrary base:** via `arbitraryBaseSerreSpectralSequence…TwistedHomology` and
  `serreSpectralObjectPullbackAbutmentIso`, 80–150 lines. Sphere bundles over CW bases don't need it.
- **Paused** (`interim-plan.md` §8, answer 11):
  - C3.4, the rational homology of `K(ℤ, n)`;
  - C3.5, Serre's theorem and the three statements `serre_rational_*`;
  - both wait for Tau Ceti's Serre spectral sequence.

**Traps lane C met** (also commented in the files):
- Term-mode applications of `isZero_serreGysin_page_two_X` and `serreGysin_exact` time out. Split them into `have` steps
  and give `d` explicitly.
- The convergence must be `let`-bound before `twoRowsApartTo/FromAbutment` in a composite.
- `HomologicalComplex.XIsoOfEq _` picks the native page of the reindexing, so name the complex.
- Some Tau Ceti modules are missing from a fresh lane cache. Build each single module (`lake build <module>`):
  - `Algebra.Homology.SpectralSequence.TwoRows`;
  - `AlgebraicTopology.Singular.Fibration.Convergence`;
  - `Algebra.Homology.SpectralSequence.Filtered.BoundedBelow`;
  - `Algebra.Homology.SpectralSequence.Convergence.Reindex`;
  - `AlgebraicTopology.DGLocalSystem.Path.BrownModel.SpectralSequence.FiberHomology`.

**Left from lane C's quality round of 2026-12-20:**
- **Declarations over 55 lines:**
  - `IsPartialLift.exists_union` and `exists_lift_of_contracting` (CartesianUpTo, 62 lines each);
  - `exists_of_mem_gridBox` (CubeSubdivision, 61);
  - in Classical, HopfBundle (92), CoverProducts (78) and CoverHomology (56);
  - three in EtaleCoordinates (71, 70, 56);
  - Steenrod's `Valid.exact` (68).
- **The Steenrod twins:** `MotivicSteenrod` repeats `SteenrodAlgebra` over `𝔽₂[τ]`, and `MotivicResolution` repeats
  `SteenrodResolution`. One version over a base ring would remove the repetition, but it changes statement types.
- **References sections:** missing in 10 of 13 Foundations files, 10 of 17 Classical, all 16 Steenrod and 18 of 34
  ForTauCeti files. They need reading at a locator.
- **The pilot T1 was dropped:** on Lean v4.38.0-rc the two units of `π (n + 1)` unify at instance transparency. So
  `ForTauCeti/AlgebraicTopology/KanComplex/GroupOne.lean` is obsolete in the atlas too. Delete it and its four
  rewrites, and its rows in `lean-upstream.md` and `lean-superstructure.md`.

## 2. Lane K: roadmap C (I1.4) and the stable frame

### 2.1 Roadmap C (`research/roadmaps/MilnorWittKTheory/`)

**Superseded 2026-12-23:** the draft was rewritten in six layers and is complete; its folder has the survey and the review.
What follows describes the state of 21 December.

**State at the head:** a preliminary draft, not filed.
- Layer 1 is complete; Layer 2 and §§3.1, 3.3 are written out; §3.2 and Layer 4 are stubs.
- `Suggested.lean` compiled against Tau Ceti `fb8329992a7`: no errors, 26 sorries. It was not compiled against later
  Tau Ceti `main`.
- The TauCetiRoadmap repository's own toolchain was still v4.37.0-rc1.

**Decisions taken in the draft** (Konrad's or Tau Ceti's to overturn):
- **Characteristic 2 is in:** fields of every characteristic, GW of symmetric *bilinear* forms (Morel's and Déglise's
  convention).
  - The only non-elementary char-2 inputs are Kato's bilinear comparison (QFI-II §3.6) and `W_b` (QFI-II §0.4).
  - `Suggested.lean` states the forms side only with `[Invertible (2 : F)]`, because Tau Ceti has no GW of bilinear forms.
- **Names:** `MilnorWittK R` beside `TauCeti.MilnorK R`; `sym`, `eta`, `unitClass` (⟨a⟩), `hyp`, `eps`, `degree` (a
  ℤ-indexed `AddSubgroup`), `toMilnorK`, `toWittLaurent`.
- **Sign:** `[a] ↦ ⟨a⟩ − 1 = −⟨⟨a⟩⟩`, `η ↦ t⁻¹`. Tau Ceti's `oneFoldPfisterClass a = ⟨1,−a⟩` is Morel's `⟨⟨a⟩⟩`.
- **Residue sign, found and fixed:** Tau Ceti's `Valuation.milnorResidue` puts the uniformizer last, Morel and Déglise
  first. So Morel's residue maps to `(−1)ⁿ⁻¹` times Tau Ceti's on `Kₙ`. This is now in §2.2.4 and in
  `toMilnorK_residue`.
- **Serre's decomposition:** Morel's manuscript writes it as `s + ∂·ξ`, with ξ on the right. With Theorem 2.15 and
  Proposition 2.17 (2) that forces `[a]ξ = εξ[a]` and `Θ = s + ξ∂`. §2.2.1 says so. It is the only place where the draft
  departs from its source's notation, and worth a second reader.

**Open boundary questions** (for the channel, `tauceti-plan.md` §7.5):
1. Who owns GW(F) of symmetric bilinear forms in characteristic 2 as a ring? The candidates are this roadmap (§1.4), a
   section in QFI-II Layer 0 beside `W_b` (§0.4), or GoNQA §6.4.1 `ExactGW0` (only a group).
   - TauCeti#53227 (merged 2026-12-13) completes QFI-II §0.3, not §0.4.
   - TauCeti#59813 (merged 2026-12-18) is QFI §9E with `[Invertible (2 : K)]`.
   - Both are quadratic; neither builds bilinear GW.
2. `GW(F) = ExactGW0` over a field (§1.4.3). It now cites Elman–Karpenko–Merkurjev, Exercise 2.3, with
   Milnor–Husemoller I.6.1–6.2 beside it. Milnor–Husemoller Chapter I has no Grothendieck–Witt ring.
3. The second residue is taken from GoNQA-II §0.3 (Dedekind domains, twisted by `lₚ`). Its compatibility with ours is
   §2.5.
4. TauCetiRoadmap#7211 (norm residue roadmaps) adds `UnstableMotivicHomotopyTheory`, which overlaps the planned
   motivic roadmap. That roadmap needs re-planning against it; roadmap C is unaffected.
5. Morel is cited from the author's manuscript (manuscript chapter k = book chapter k+1). The library has only the book's
   Chapter 2, which matches the manuscript's chapter 1 in numbering, not in pages. So all Morel locators stay manuscript
   locators, and a Tau Ceti reviewer may ask for book locators.

**Sources read for Layers 1–2,** at the locators the README cites. The hashes are the first 16 hex digits of the SHA-256
of the copies read:
- Milnor–Husemoller (`4508e9bd0447a082`): Def I.6.1 p. 12, Lemma I.6.2 p. 13, Def I.7.1 and Thm I.7.3 p. 14, Lemma IV.1.1
  pp. 84–85 (the presentation of W, not GW), Lemma IV.1.2 p. 85 (the second residue).
- Elman–Karpenko–Merkurjev: the library copy is the authors' preprint of 10 December 2007 (447 pages), not the 2008
  printing. Read there: §2 pp. 19–20, Exercise 2.3, Cor. 2.5, Thm 4.7 p. 23. Page numbers may differ in the printing.
- Arason–Elman 2001 (`3fc27f7fc42f3a91`): Theorem 3.1, p. 156.
- Kato 1982, in a scan of the whole volume (`ed0b48cd496e53e0`; PDF page = printed page + 7; read as page images): the
  Theorem on p. 494.
- Morel's manuscript §2.2: Lemma 2.14 to Remark 2.26 (pp. 67–76).
- Déglise (arXiv v3): Def 2.4.1, Thm 2.5.2, Def 2.5.3, 2.5.4, Ex. 2.5.7, Thm 3.2.1. Déglise twists by the normal line
  `(m/m²)^∨`, Morel by `m/m²`; §§2.1.2 and 2.3.2 identify them.

**Still unread:**
- Milnor 1970, Theorem 5.3, cited through Morel's Remark 2.26 in §3.3.1;
- "(locator not yet checked)" in §3.2 and §§4.1–4.4.

**Free references (Tau Ceti's rule):**
- Every Layer 1 target cites Déglise or Carlier (arXiv).
- §2.2.1, §2.2.5 and §2.4.1 rest on Morel's manuscript alone. Whether it counts as freely available is not checked.
- Kato's volume is probably a free GDZ scan (not checked).
- Milnor–Husemoller, the printed EKM, Arason–Elman and Milnor 1970 are paywalled. Each is cited beside a free source,
  except Milnor 1970.

**KMilnorWitt (I1.4):**
- `github.com/robin-carlier/KMilnorWitt`: Apache 2.0, Lean v4.30.0-rc1, last push 2026-06-13.
- What it has:
  - K^MW(F) as a ring by generators and relations;
  - GW(F) by generators and relations, with the rank map;
  - GW → K^MW_0;
  - Witt K-theory;
  - a step of Theorem 3.12 of arXiv 2306.16985 in characteristic 2.
- What it lacks (the TODOs in its README): grading, the K^M quotient, W/Iⁿ, and a link to actual bilinear forms.
- The atlas data has it (`kmilnorwitt_carlier`), but the draft does not name it yet.
- Konrad first said "not now", then adopted I1.4 with the interim plan the same day.

**Expected size:**
- README: 22–26 sections, 1,100–1,500 lines; it is 813 now.
- `Suggested.lean`: 400–600 lines.
- An implementation in Tau Ceti: 8–12k lines. Layer 1 without §§1.7–1.8 is the smallest piece, about 2–3k.

### 2.2 The stable frame, S3 part two (`research/lean-superstructure.md` §4.2)

Part one is merged: `ForMathlib/CategoryTheory/SequentialSpectrumFrame.lean` and `SequentialSpectrumCompletion.lean`, and
`Theory/Presheaf/SPshStableFrame.lean`, with the motivic and C₂ instances as `abbrev`s.

Open:
- **The deprecated names** (since 2026-12-20, nothing in the tree uses them):
  - all of `Theory/Stable/Motivic/MotivicSpectrumHomotopy.lean` and `Theory/Stable/C2/C2SpectrumHomotopy.lean`;
  - motivic `piIsomorphisms_*`, `SH.toSH_comp_stablePi`, `isIso_toSH_map_iff`, `SH.IsLocalAway`, `SH.IsComplete`,
    `SH.IsCompletion`;
  - the C₂ counterparts.
  They go once nothing uses them; the two files then go too.
- **`lean-upstream.md`** needs rows for the two new `ForMathlib` files, which go with `SequentialSpectrumHomotopy.lean`.
- **Part two, in order:**
  1. A map of homotopy data from a compatible family of unstable maps. It gives the maps of `piSequence`s (with
     `shiftBy`, `colimMap ≫ colimit.pre` as in `StableEta`), of `stablePi`, natural in the spectrum, lifted to
     `StableCategory` by `Localization.liftNatTrans`. `HomotopyData.piCast` belongs here.
  2. `η` on it, with `StableEta.lean` as the first instance. `EtaPeriodicComparison` moves with it (25 uses of
     `stablePiEta` and `piCast`).
  3. Twisted loops, row 4 (`gmShift`, `gmRestrict`, `loopsP1`; `freeShift`, `sigmaLoops`), as one
     `SPshFrame.shiftLoops`.
  4. Next to it: `stablePi.isIso_ι` for every `HomotopyData` (S2), after which the motivic one becomes an instance.
- **Interim plan:** these are frames that Tau Ceti will replace (§2). They wait unless a statement needs them.

## 3. Lane G: the pin of 2026-12-20

The pin was moved to Tau Ceti `main-2026-12-20` (`9417c6f`; mathlib `59eeb89`; Lean `v4.38.0-rc1`), and on 2026-12-25 to
`main-2026-12-24` (one file repaired). What a later pin move needs to know:
- **`Nat.iterate` is in core now and unfolds outside:** `f^[n+1] a = f (f^[n] a)`. The 𝔾ₘ-loops and the loops of
  `EqSpace` therefore have their own iterates with the old unfolding: `gmLoopsIter` (`MotivicHomotopy.lean`) and
  `EqSpace.loopsIter` (`RealizationLoops.lean`), each with `_succ`, `_succ'` and `_eq_iterate`.
  - In `RealizationLoops.lean`, the pattern arms `| 0, K => K` don't parse because of some opened notation, so
    `loopsIter` uses `Nat.rec`.
- **The axiom audit:** on v4.38.0-rc it is a program, `lean/AxiomAudit.lean`, with one cache for all names. It takes
  34 s; core's `#print axioms` walks the whole closure every time and took 45 minutes.
- **Duplicates not replaced:** the `FirstColumn` files and Tau Ceti's Stiefel and sphere-bundle files differ in
  indexing (`Fin (n + 1)` against `Fin (1 + n)`, `Fin (r + m)`) and in generality. Replacing ours is a package of its
  own, since nine files use them.
- **Cost of a pin move:** a branch on an older pin that merges the trunk needs the new toolchain and a fresh `.lake`:
  mathlib from its cache, Tau Ceti built from source, about 20 minutes on Konrad's machine (31 on 2026-12-25,
  beside other work).
- **A new worktree without a second download:** `git clone --local --no-checkout` of the packages in the main checkout's
  `lean/.lake/packages` works only if the copies are marked as partial clones too (`extensions.partialClone`,
  `remote.origin.promisor`, `remote.origin.partialclonefilter`) and checked out at the new revisions before `lake update`.
