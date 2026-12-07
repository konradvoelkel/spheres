# A Lean proof campaign for the classical atlases

> **Proposal of 2026-12-07; decided the same day: no to all five decisions of §5, for now (Konrad).**
> What stays is A, watch and wait: the pin moves by hand when TauCeti lands Freudenthal or a stem
> (`TODO.md`, "Lean on TauCeti"). Konrad had asked what it would take to get from today's 30 proved
> Lean statements to "a bunch of Lean code that proves the statements".

This note continues `research/archive/lean-tauceti-comparison.md` (§3b, §3c, §6). Upstream facts were checked on
2026-12-07:
- our pin, TauCeti `main-2026-12-06`;
- TauCeti `main` at `faebe01`;
- the roadmap HomotopySpheres, whose generated `STATUS.md` is dated 2026-12-03, and TauCeti's
  `README.md` and `COORDINATION.md`.

## 1. Where we stand

- **740 Lean statements, 30 proved.** The 30 are everything that TauCeti `main-2026-12-06` makes
  provable (comparison §3b): the S¹ row, πᵢ(Sⁿ) = 0 for i < n, πₙ(Sⁿ) ≅ ℤ, π₃(S²) ≅ ℤ, and the
  Hopf isomorphism πᵢ(S²) ≅ πᵢ(S³) for i ≥ 3. Since commit `2433dc6`, each page shows the proofs, and
  each cell says "✓ proved" or "not proved yet".
- **428 classical statements are open:**
  - 344 in the unstable atlas (cells of Toda's, Mimura's and Mimura–Toda's tables, the families
    `serre_stem_1`…`serre_stem_4_stable`, and 4 map rules);
  - 84 in the stable atlas (stems 0…19 after Toda, 20…90 after Isaksen–Wang–Xu and others).

  All but one need no placeholder. The exception is `bousfield_kan_completion`, which needs the
  étale one.
- **283 statements need a placeholder.** They are the C₂, motivic and étale statements, and that one
  map rule. No library has the definitions; 𝔸¹ is "not now". They are out of scope here.
- **What blocks the next step.** Neither TauCeti nor mathlib has the Freudenthal suspension theorem,
  nor a single value of a stable stem. TauCeti has the suspension map, the stable stem as a colimit,
  the James reduced product and the James map J X → ΩΣX. It does not have the James equivalence,
  homotopy excision, EHP, Toda brackets or Steenrod squares.

## 2. The ladder: what each piece of mathematics unlocks

Counts are atlas statements, from `build/lean.json` of 2026-12-07; the six rows and `bousfield_kan_completion` add up to the 428 open ones. A cell is in the stable range when
n ≥ k + 2, where k = i − n.

| Step | Mathematics | On TauCeti's roadmap | Unlocks in the atlas | Count |
|---|---|---|---|---|
| 1 | **Freudenthal for spheres**: E: π_q(Sⁿ) → π_{q+1}(Sⁿ⁺¹) is iso for q ≤ 2n−2 and onto for q = 2n−1 | HomotopySpheres 3A.4; general form in GeneralizedCohomology G2.5 (homotopy excision); Morse proof in RiemannianGeometry R3.4. Needs the suspension–loop adjunction (AlgebraicTopology Stage 4 item 8) and the James equivalence or excision. **Untouched** | `freudenthal_iso`, `freudenthal_edge`, π₀ˢ ≅ ℤ (`toda_stable_stems.k0`). Also every later step's stable-range column, since a cell then equals its stem | 3 |
| 2 | **Stems 1 and 2**: η and η² have order 2 and are nonzero | 9.1–9.4. Needs Sq² on a two-cell complex (Steenrod squares: TangentialBordism B4.2, untouched) or framed bordism | `serre_stem_1`, `serre_stem_2`, k1, k2; 17 stable-range cells; π₄(S²) through the Hopf isomorphism | 22 |
| 3 | **Stems 3–6**: ℤ/24, 0, 0, ℤ/2 | 9.1–9.4; the third stem via StringOrientation S2.3 (e-invariant) | `serre_stem_3_stable`, `serre_stem_4_stable`, k3…k6; 22 stable-range cells | 28 |
| 4 | **Stem 7**: ℤ/240 | 9A.1 (mod-p Adams towers, e-invariant, real J). Partial: a Bernoulli coefficient | k7; 3 stable-range cells | 4 |
| — | Steps 1–4 together | | about 56, as in the comparison's §3c | 57 |
| 5 | **Unstable cells outside the stable range** | EHP (3C.1), Toda brackets (3C.3), Barratt–Toda (3C.4); no roadmap goes cell by cell | 251 cells, case by case after Toda's book; `hopf_edge_suspension_iso` | 252 |
| 6 | **Stems 8–19** (Toda) and **20–90** (Mimura, IWX) | none. Stems from 20 on rest on machine computations of Ext and differentials | 76 stable values, and the 42 stable-range cells of stems ≥ 8 | 118 |

Steps 1–4 lie on TauCeti's own path to exotic spheres, Θ₇ ≅ ℤ/28. Steps 5–6 lie on nobody's path.
Step 6 would also need certified computations, the atlas's "computational roadmap" in `TODO.md`.

## 3. Ways to get there

**A. Watch and wait.** This is the current plan (`TODO.md`, "Lean on TauCeti"):
- re-run the comparison's count at each TauCeti tag;
- move the pin when step 1 lands, and prove the cells.

Cost: nearly none. Timeline: TauCeti's, and nothing in steps 1–4 has started. HomotopySpheres Layer 3A
("cones, Puppe sequences and stable stems") is marked untouched. The agents work where the roadmaps
and their own choices lead, and Layer 3's work so far has gone to the parallelizable-spheres argument.

**B. Steer TauCeti's roadmap.** Humans own TauCeti's direction: roadmaps change by human-reviewed pull
requests to `TauCetiRoadmap`, and AI assistance is allowed in drafting them. A pull request could:
- add named targets to `HomotopySpheres/Suggested.lean` in the atlas's shapes (πₙ₊ₖ(Sⁿ) at the north
  pole for k = 1…7 and n ≥ k+2, the values of `stableStem k`), with the atlas ids as acceptance list;
- argue for 3A.4 (Freudenthal) and 3A.3 as the next frontier of Layer 3.

Cost: a few hours of drafting by Claude, plus Konrad's name and time as the human author and in the
review discussion. The `TODO.md` contact for TauCeti's homotopy roadmaps is Paul Lezeau. Whether
targets on a roadmap get picked up sooner is not documented; the README says only that the roadmaps
"direct the work".

**C. Run our own agent on TauCeti.** TauCeti calls itself "AIs-welcome": anyone may run an agent that
authors pull requests against roadmap targets. `COORDINATION.md` sets the rules:
- push only with force-with-lease;
- claim a target before authoring it;
- mark the target in the pull request;
- leave merging to their AI review rubric and merge queue.

A Claude agent could take 3A.3 and then the prerequisites of 3A.4, landing step 1 for everyone, us
included. The cost is real money and attention:
- Freudenthal from where TauCeti stands means homotopy excision or the James equivalence first, which
  is many pull requests, each through their review;
- other agents may race for the same targets;
- I cannot estimate the cost per landed pull request without trying one.

**D. Prove it in this repository.** Putting Freudenthal or a stem in our own `lean/` would duplicate
TauCeti, fight its churn (about 1,200 commits a day), and help nobody else. Not recommended for the
mathematics.

The atlas side is ours whatever we choose. Once step 1 and a stem land, every stable-range cell's proof
is the same two lines: the cell equals its stem by Freudenthal, and the stem has its value. Today's 27
cell proofs were written by hand. The generator could instead emit the proof for each cell whose shape
it knows. Then a new pin turns a whole column green with no hand work, and §5.2's rule ("the generator
never touches the proof") needs a narrow exception for generated proofs.

## 4. Recommendation

1. **Now: B, plus an automatic watch for A.**
   - Draft the `TauCetiRoadmap` pull request (named targets with atlas ids, Freudenthal first) for
     Konrad to read, sign and open himself.
   - Add a small check that lists, at each new TauCeti tag, the declarations whose names match the
     roadmap's targets (`…fourthStem`, `stableStem`, `freudenthal`, …). It runs on demand or in CI;
     it posts nothing.
2. **Prepare the atlas side.**
   - Have the generator emit proofs for the stable-range cells once lemmas of the right names exist.
   - Write the adapter lemmas' signatures now, as one place to fill when step 1 lands: "a cell equals
     its stem in the stable range" and "stem k has value G". This is one commit; it needs no new
     mathematics.
3. **C only as a capped experiment, if Konrad wants it.**
   - Pick one small target from HomotopySpheres 3A or AlgebraicTopology Stage 4 item 8, with a dollar
     cap Konrad sets.
   - Follow `COORDINATION.md`, and see whether the pull request lands and at what cost.
   - Decide about Freudenthal only after that.
4. **Leave D, steps 5–6 and the placeholder atlases alone for now.** Steps 5–6 have no roadmap
   anywhere. If Konrad wants them, the first move is a roadmap proposal to TauCeti ("Toda's tables cell
   by cell", "certified Ext"), not code.

Expected yield: zero new proofs until step 1 lands upstream; then 3 at once; then about 20–30 per
landed stem group, mostly without hand work if item 2 is done.

## 5. Decisions for Konrad

All five answered no, for now (Konrad, 2026-12-07).

1. Should Claude draft a `TauCetiRoadmap` pull request for Konrad to open under his own name (B)?
2. Should the watch at each TauCeti tag be added (A), in CI or only on demand?
3. Should the generator emit proofs for cells of a known shape, as a narrow exception to SPEC §5.2's
   "human-owned below `ATLAS-PROOF`"?
4. Should an agent run on TauCeti targets (C), and with what spending cap? Paying for it is Konrad's
   call each time, as with "Draft with Claude".
5. Should TauCeti be asked to add roadmaps for steps 5–6 (Toda's tables, certified computations)?
