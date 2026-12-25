# Bringing the Lean work to TauCeti: plan

**Roadmap C (2026-12-23):** the draft is complete, six layers from the presentation to the sheaf on the small Nisnevich site,
with its survey, `Suggested.lean` and an independent review (`REVIEW.md` there). Not filed; filing is Konrad's decision.

**Status (2026-12-21): agreed, then revised by what the Zulip channel says; the revision (§7.3) adopted by Konrad the same day.** Where §3–§5 and §7.3 differ, §7.3 holds: no `Roadmap: none` pull requests, no roadmaps D Part I, E, A, B of our own; roadmap C first. Konrad agrees with the preparation (§2), Track T (§3) and Track R (§4), with roadmap C first;
the state of each decision is in §6. Konrad posted the Zulip message on 2026-12-21 (decision 1); nothing else has been opened, claimed
or filed outside this repository, and each further step outside it (a pull request, an Intention issue, a roadmap filed upstream)
still needs Konrad's word, each time. TauCeti's rules, and where our files fall in broad terms, are in `lean-upstream.md`
("How TauCeti takes work"). This note is the plan of work. It rests on two local reports of 2026-12-21, kept in the session
notes and not in the repository: a match of our files against TauCeti's roadmap targets, and a design of new roadmaps for
motivic and `C₂`-equivariant homotopy theory (745 lines; its theorem locators are from memory and unchecked).

## 1. The idea in short

Two tracks, and one preparation that serves both.

- **Track T, pull requests against existing roadmap targets.** The classical side: Freudenthal's theorem for spheres, the
  homotopy of `SO(n)` in low degrees, some algebraic topology. Code is written on TauCeti `main` from our proofs, one small
  pull request at a time.
- **Track R, new roadmaps.** The motivic and the `C₂`-equivariant side have no roadmap. A merged roadmap is the larger lever:
  TauCeti's automated workers implement the targets of merged roadmaps, so the code need not all come from us.
- **Preparation P in our repository.** Changes that make the files portable and that the atlas wants anyway. Where a change
  makes the atlas worse, it is not made here, only in the TauCeti copy.

After a piece lands in TauCeti, the atlas moves its pin forward and deletes its own copy (keeping a deprecated alias here if
needed; TauCeti itself allows none).

## 2. Preparation in our repository (P)

| Package | What | Why |
|---|---|---|
| P1 | Move the pin to TauCeti `main` of the day (and mathlib with it); replace our duplicates of what TauCeti has gained since 2026-12-17: `BoundaryLift` by `fibrationBoundary`, the `U`/`SU` `FirstColumn` files and `OrbitFiberSequence` by the new Stiefel and sphere-bundle files | every port starts from TauCeti `main`; a stale pin makes every search for duplicates wrong |
| P2 | Convert the remaining files to modules, bottom up from `FibreHomology` (decision 2 of the superstructure; S0 recommends it) | TauCeti's files are modules; the Freudenthal port needs `FibreHomology` as a module anyway |
| P3 | General declarations into library namespaces, out of `AtlasOfSpheres` (decision 1, already taken); no atlas names in candidate files; TauCeti's file header instead of our "written by Claude" line in the TauCeti copy | the reviews' placement and naming rubrics |
| P4 | Adopt TauCeti's convention for the Kan/cubical comparison (`AlgebraicTopology` 8.2 pins the opposite group), and retire or reword `SingularSetReverse` | a conflicting convention is a blocking review finding |
| P5 | Make the hard theorems hidden in our definitions explicit statements (open, if not provable now): our `π_{a,b}` equal to Morel's sheaf needs our fibrant replacement to be a motivic one; our `SH(S)` and `SH(C₂)` equal to the standard homotopy categories; `η` equal to the Hopf map; `GW` in characteristic 2; the topological and the presheaf model of `C₂`-spaces (Elmendorf); the stable `C₂` realization induced by a functor; the existence of the completions | honest for the atlas (the "say at once when a definition contains a hard theorem" rule); each one becomes a target in Track R |
| P6 | Run TauCeti's quality pass (Q1 duplicates, Q3 every hypothesis needed, Q5 proofs of at most 50 lines) over the candidate files | only 3 of about 1,320 candidate declarations have proofs over 50 lines (`HopfBundle.chart`, two in `EtaleCoordinates`), so this is small |

P1 touches every lane and is the first step; P2 continues lane U's spike. P3–P6 go with the files as they are ported.

## 3. Track T: pull requests against existing targets

Ranked by cost and risk. The first four add API to TauCeti's own definitions and need no roadmap (`Roadmap: none`); they are
the pilots that teach us the review loop.

| # | Pull request | Target | Size |
|---|---|---|---|
| T1 | the unit of `π (n + 1)` of a Kan complex is the constant simplex (`KanComplex/GroupOne.lean`) | none | ~40 lines |
| T2 | `HomotopyGroup.congrEquiv` is functorial (identity, composition, inverse) | none | small |
| T3 | naturality of the connecting map of a Kan fibration (`KanComplex/HomotopySequence.lean` has `δ` without it) | none | small |
| T4 | the convergence after a shift of the filtration, beside `Convergence/Reindex.lean`; then `TwoRowsApart` as the generalisation of `TwoRows` | none (context: `SpectralSequencesAndConvergence` 4.2) | small each |
| T5 | connectivity of the block embeddings `U(n) → U(n+1)`, `SU(n) → SU(n+1)` | prerequisite of `TopologicalKTheory` T1.5a and `HomotopySpheres` 4A.1; the one gap TauCeti's Stiefel work leaves | medium |
| T6 | **Freudenthal's theorem for spheres**: the suspension `πₙ₊ₖ(Sⁿ) → πₙ₊ₖ₊₁(Sⁿ⁺¹)` bijective for `k ≤ n − 2`, onto at the edge, and the stabilization into `πˢₖ` (our `bijective_sphereSuspensionHom`, `surjective_sphereSuspensionHom`, `bijective_stableStemι`) | `HomotopySpheres` 3A.4, statement for statement on TauCeti's own `sphereSuspensionHom` and `stableStem`; the roadmap names a Morse-theoretic route, ours goes through the homology of `ΩSⁿ⁺¹` | ~900 lines in three pull requests in sequence (`ConnectedMapHomology`, `FibreHomology`, `Freudenthal`) |
| T7 | `π₂(SO(n)) = 0`, `π₃(SO(n)) ≅ ℤ` | `HomotopySpheres` 4B.8 (our route: `Spin(5) ≅ Sp(2)`, not Bott) | medium |
| T8 | the connectivity input of `AlgebraicTopology` 8.5 (`isNConnected_succ`); our `ConnectedCW` against the newer `CWApproximation/Delayed.lean` of 4.10, which has the stages but not the colimit | `AlgebraicTopology` 8.5, 4.10 | medium; coordinate with the author of `Delayed.lean` |

**Later, and blocked on others.** The first and second stems (`HomotopySpheres` 9.1) rest on 3B (James) and 3C (EHP, Hopf
invariants, with `η` named as generator), which nobody has built; our J files (4C.1, 4C.2) wait for a topological stable
`SO` (4A.1). The general Freudenthal of `GeneralizedCohomology` G2.5 (for `(k−1)`-connected CW spaces) needs homotopy
excision, which we do not have; ours is its case of spheres. Low homotopy of `SU(n)`, `Sp(n)`, `G₂` has no target.

**How one pull request goes.** In a separate checkout of TauCeti `main` on the larger disk (TauCeti about 1.5 GB plus the
mathlib cache), never in `lean/.lake`. Search for duplicates on `main` and in the open pull requests; write to TauCeti's
rules; for new mathematics Konrad files the Intention issue first; the description has the `Roadmap:` line, the target
marker, the quality pass, the models used and this repository as the source; then the AI reviews until all rubrics are
green. One lane does this, one pull request at a time (no stacked pull requests are allowed). Konrad's word before each
pull request is opened.

**Before T6:** ask on Zulip whether a target may be met by another route than the roadmap names (question 1 of the drafted
post); if not, T6 waits or becomes a roadmap change ("Changing a section" with a fingerprint entry).

## 4. Track R: new roadmaps

### 4.1 Structure

TauCeti's "no gaps" rule forces the missing middle layer into the plan, and "clear boundaries" decides where each piece
goes. Five pieces, not one roadmap:

| Piece | Roadmap | Contents | Our material |
|---|---|---|---|
| A | `ModelCategoryTheory/BousfieldLocalization` (a new member of an existing family, already named there as a consumer) | left Bousfield localization of left proper combinatorial simplicial model categories; Bousfield–Friedlander | none |
| B | `LocalHomotopyTheory` | simplicial presheaves on a site: Jardine's local model structures, hypercover descent (Dugger–Hollander–Isaksen), cd-structures and the Brown–Gersten criterion, localization at a set of maps, symmetric `T`-spectra (Hovey, Jardine) with the comparison to sequential spectra | our `Presheaf/` frame (as the explicit fibrant replacement), `SequentialSpectrum*` (the comparison section) |
| C | `MilnorWittKTheory` | the presentation, `K^MW_0 ≅ GW`, `K^MW_{<0} ≅ W`, the fibre square with `K^M` and `Iⁿ`, residues, Morel's exact sequence for `F(t)`, transfers | `MilnorWitt/`, `Morel/` in large part |
| D | `MotivicHomotopyTheory` and `MotivicHomotopyTheoryPartII` | I: `Sm/S`, the motivic model structure and `H(S)`, the spheres `S^{p,q}`, gluing and homotopy purity, Morel's strictly `𝔸¹`-invariant sheaves, unstable connectivity, `π_{n−1}(𝔸ⁿ∖0) ≅ K^MW_n`. II: `SH(S)`, `η` and the relations of `K^MW`, stable connectivity and the homotopy t-structure, Morel's `π_{n,n}(𝟙_k) ≅ K^MW_{−n}(k)`, the complex, real and `C₂`-Betti realizations | `Motivic/`, `Stable/Motivic/`, `Realization/` in part |
| E | `EquivariantHomotopyTheory` (finite `G`) | Burnside ring and marks, Mackey functors, Elmendorf, `G`-CW complexes and the equivariant Whitehead theorem, representation spheres and equivariant Freudenthal, genuine `G`-spectra, fixed and geometric fixed points, isotropy separation, tom Dieck splitting, `π₀^G(𝕊) ≅ A(G)`, a comparison with orthogonal `G`-spectra | `Equivariant/`, `Stable/C2/` in part (for `C₂` only) |

Frontier computations (the motivic and the `C₂` stems) stay in the atlas.

What TauCeti `main` already has at the bottom: the Nisnevich site and distinguished squares, Milnor K-theory with residues,
Bass–Tate and transfers, Grothendieck–Witt and Witt rings with Pfister forms, carriers of symmetric spectra. What is
missing in the middle: a model structure on simplicial sets in code, Bousfield localization, simplicial presheaves, the
Burnside ring, Mackey functors, `G`-CW complexes, the orbit category of a group.

### 4.2 To settle before anything is filed

1. `SchemeKTheoryOperations` builds the pointed `𝔸¹`-homotopy category for regular `S` as "named preliminary targets"
   (around its §6.9): D would own the homotopy theory and that roadmap would cite it, in the same pull request as D Part I.
2. `RefinedTraceMethods` §2.11 owns orthogonal and genuine equivariant spectra and `π₀ = A(G)`: E would own the
   model-categorical theory and the comparison, §2.11 would cite it. Coordinate with its author.
3. Gabber's presentation lemma has no owner: a section of `SchemeAndStackFoundations`, or D.
4. The model of genuine `G`-spectra: symmetric `S^ρ`-spectra on the orbit category (one instance of B, shared with the
   motivic side) against orthogonal `G`-spectra (the literature's model). An expert should decide.
5. Characteristic 2 in C and D (include it, or a stated hypothesis), and the generality of the base in D (Noetherian of finite
   Krull dimension; perfect fields for Morel's theorems).
6. Names: `MilnorWittK` beside TauCeti's `MilnorK`; our `Action.OrbitCategory` collides with TauCeti's
   `CategoryTheory.Shift.OrbitCategory`.
7. **Open TauCetiRoadmap pull request #7211** (found 2026-12-21 by lane K; "norm residue isomorphism roadmaps", awaiting review
   and dependencies) adds an `UnstableMotivicHomotopyTheory` roadmap and moves the norm-residue supplier of
   `QuadraticFormInvariantsPartII` §3.5 to a new `NormResidueIsomorphism` roadmap. It overlaps D Part I: D is re-planned against
   it before any of D is written (contribute to it rather than beside it, if it lands). It does not mention Milnor–Witt K-theory,
   so C is unaffected. As of 2026-12-23 it is still open, waiting for its author and for other roadmaps.

### 4.3 What changes in our design

Our homotopy theory is built without model structures: a set of generating maps, a fibrant replacement by the small object
argument, and `SH` as a localization of a stable frame. TauCeti fixes model structures (`HomotopicalAlgebra.ModelCategory`)
and homotopy categories as localizations (`Functor.IsLocalization`). So in the roadmaps `H(S)`, `SH(S)`, `SH(C₂)` are defined
from model structures, and our constructions become theorems that compute them. Our spectra are sequential; the roadmaps need
symmetric `T`-spectra (smash products, ring maps, `η` as multiplication), with ours in the comparison section. Our two models
of `C₂`-spaces need Elmendorf between them. Whether the atlas itself follows (decision R5 below) is open; the roadmaps do not
depend on it.

### 4.4 How one roadmap is written

1. Survey of suppliers on TauCeti `main` and mathlib, and of the neighbouring roadmaps.
2. The README in TauCeti's layout (Summary, Conventions, Layers with numbered sections and `*Needs:*` lines, Examples,
   Dependencies, Downstream consumers, Scope and ownership, Exact supplier contracts, References, a secondary Provenance
   section that cites this repository).
3. `Suggested.lean` with the signatures, compiled against TauCeti `main` by us before the pull request.
4. Every locator read at the source, as for `citation_checked` in the atlas (`docs/VERIFICATION.md`); the library copies
   serve.
5. Review rounds by Claude against TauCeti's rules; then Konrad reads it and opens the pull request; a mathematician named
   as reviewer if possible.

### 4.5 Order and size

1. The Zulip message: posted by Konrad on 2026-12-21 (§6, decision 1).
2. **C first** (Milnor–Witt K-theory): pure algebra, the smallest gap to TauCeti's bottom layer, our files cover much of
   it, no ownership conflict. It is the pilot roadmap.
3. B, with A in the same pull request if the `ModelCategoryTheory` author agrees.
4. E and D Part I, in parallel.
5. D Part II last (its `C₂` realization needs E).

Writing all five: about 25 to 40 Claude sessions, and months of review on their side. Implementing them in TauCeti is
roughly 110,000 to 220,000 lines, most of it not ours to write once the roadmaps are merged; Morel's theory is the largest
and riskiest block.

## 5. Waves (proposed)

| Wave | Track T | Track R | P |
|---|---|---|---|
| U0 | | Zulip message (Konrad) | P1 pin bump (one lane) |
| U1 | T1–T3, one lane, in sequence | C drafted (one lane) | P2 modules (lane U) |
| U2 | T4, T5; T6 if the route is accepted | C opened (Konrad); B (+A) drafted | P5 |
| U3 | T7, T8 | E and D Part I drafted | |
| U4 | | D Part II drafted | |

Each wave ends at a pause point, as the Lean track does now.

**U0 done (2026-12-21):** the pin is on TauCeti `main-2026-12-20` (lane G, merged in `ee6e560`; full check green); the Zulip
message waits for Konrad. **U1 started (2026-12-21)**, each lane to its first pause point: lane C prepares T1–T3 in a local
checkout of TauCeti `main` (descriptions and patches in `research/tauceti-prs/`, nothing opened); lane K drafts roadmap C in
`research/roadmaps/MilnorWittKTheory/` (survey, the README's skeleton, its first layer with every locator read, `Suggested.lean`
for that layer compiled against TauCeti `main`); lane U converts `Foundations/FibreHomology` and what it blocks to modules (P2). Lane C paused (T1 dropped: on Lean 4.38 it is `rfl`; T2,
T3 prepared, 26 and 28 lines, building on TauCeti `main`); its main question for Zulip: whether API lemmas for TauCeti's
own definitions fit `Roadmap: none` at all, since TauCeti's agent rules admit new theorems only for a roadmap target. Lane K
paused with roadmap C's survey, skeleton (4 layers), Layer 1 in full and `Suggested.lean` compiling; characteristic 2
included (bilinear `GW`), and the owner of `GW` of bilinear forms in characteristic 2 is its first open boundary question.

## 6. Decisions for Konrad

Konrad, 2026-12-21: "I agree with the "Preparation in our own repository" as well as Track 1 and Track 2." (Track 1 is T, Track 2 is
R.) What that settles and what stays open:

1. Send the Zulip message (as drafted, or changed). **Done (2026-12-21)**: Konrad posted it in the Tau Ceti channel, topic "Atlas of
   Spheres up/downstream" (https://leanprover.zulipchat.com/#narrow/channel/610393-Tau-Ceti/topic/Atlas.20of.20Spheres.20up.2Fdownstream/with/653560559), linking the preliminary draft of roadmap C at commit
   `039fb7c` (`research/roadmaps/MilnorWittKTheory/`). Replies come in there. What they say about a reviewer (decision 6), who owns
   `GW(F)` of bilinear forms in characteristic two, #7211 and #6633, and Fabio Neugebauer's equivariant roadmap decides the next wave;
   nothing is opened at Tau Ceti before Konrad has read them.
2. P1 now: move the pin to TauCeti `main` (it changes the base of every lane). **Decided: yes** (lane G, wave U0). With it the rest of
   §2 is agreed: drop the duplicates, convert the rest to modules from the bottom up starting with `Foundations/FibreHomology` (this
   also settles decision 2 of the superstructure, `lean-track-plan.md`), adopt the convention of `AlgebraicTopology` 8.2, state the
   hidden hard theorems.
3. A pilot pull request (T1) written by a lane and opened from your account, with your word before it is opened. **Agreed in part**:
   lanes prepare T1–T8 on branches of this repository; opening any of them waits for Konrad's word, each time.
4. The first roadmap: C (Milnor–Witt K-theory), as proposed, or B. **Decided: C**, drafted here; filing it upstream is Konrad's.
5. Whether the atlas's own foundations move toward model structures and symmetric spectra, or stay as frames with the
   comparison as a theorem. **Decided (2026-12-21, with §7.3, item 6)**: the frames stay; no new general foundations here beyond what the atlas's statements need; the statements move onto Tau Ceti's definitions as they land.
6. A mathematician to ask as reviewer of the motivic and equivariant roadmaps. **Konrad, 2026-12-21: wait for the replies in the Zulip topic.**
7. How many sessions to spend per wave. **Open**; until then each wave stops at its first pause point.

## 7. What the Zulip channel says, and what follows (read 2026-12-21; §7.3 adopted)

Read on 2026-12-21: the "Tau Ceti" channel, topics "Getting started: roadmaps" (245 messages, 2026-06-16 to 2026-12-21) and
"Special Orthogonal Groups" (13 messages, 2026-12-16/17), through Zulip's public view. Message numbers below count from the
first message of the topic.

### 7.1 What the channel settles

1. **Every pull request needs a roadmap item.** Kim Morrison's opening rule (#0): "PRs aren't accepted if they don't claim
   to work towards an item from an existing roadmap." Small pull requests that *change* a roadmap are welcome (#97). So
   Track T's `Roadmap: none` pilots (T2, T3) do not fit as they stand; lane C's question is answered.
2. **Roadmaps for work already done are intended** (#63, #67: "yes, I'll update the text to reflect this is intended
   usage"), on two conditions:
   - the roadmap is of "Tau Ceti quality" (general enough to be reused), written so that review can improve the material,
     not just to get it in;
   - it does not lean on the external code. It must be implementable "fresh from the roadmap", with mathematical detail and
     freely available references (#4). No `PROVENANCE.md` file without asking Kim first (#102); the README's own Provenance
     section stays secondary.
3. **The code is written by the Tau Ceti worker, not ported.** Josh Smith (#229): "The work will have to be written by the
   Tau Ceti worker"; he has largely stopped formalizing outside Tau Ceti, "because the vast, vast majority of that work is
   upstreamable". A public repository that agents can read helps. Our Lean files are a source for the worker, not a patch.
4. **Humans decide what goes in, and they are the bottleneck.** AI approval means only "no mathematical errors found"; a
   human other than the author still has to say "yes, we want this" (#182–#184). Reviewers are scarce and roadmap pull
   requests pile up (#180–#186). An author who is an expert, and a named reviewer, matter.
5. **No open conjectures** (#192); they belong in Formal Conjectures. The atlas's frontier computations stay here.
6. **Roadmaps should make contact with what exists** (#3): a lowest rung far from Mathlib and Tau Ceti makes agents
   thrash. And library breadth (API) is valued over headline theorems (#7, #88).

### 7.2 Who is already on our ground

- **Motivic:** the open TauCetiRoadmap pull request #7211, by Kim Morrison, adds `UnstableMotivicHomotopyTheory` (found by
  lane K). Our roadmap D Part I would sit beside it.
- **Equivariant:** Fabio Neugebauer is preparing a roadmap on equivariant homotopy theory, starting with Elmendorf's
  theorem through presheaf ∞-categories, with model-categorical presentations later (#241, #243). He is waiting for the
  ∞-categorical foundations. Our roadmap E would sit beside it.
- **Foundations:** Robin Carlier writes the ∞-categorical series (TauCetiRoadmap #5273 and follow-ups: presheaf
  ∞-categories, localizations, spectra) and the `ModelCategoryTheory` series (#5440 next: Cisinski's model structures,
  lifting accessible model structures along adjunctions, injective and projective model structures on diagrams) (#244).
  This covers most of our pieces A and B. His stated direction: ∞-categories are primary, and model categories enter as
  presentations of localized ∞-categories (Cisinski's book, chapter 7).
- **Milnor–Witt K-theory:** nobody, as far as the channel, the merged roadmaps and the open roadmap pull requests show
  (lane K's search). It makes contact with Tau Ceti's `MilnorK`, its residues and transfers, and its Grothendieck–Witt
  and Witt rings.

**The orthogonal groups topic** is a warning on characteristic 2. Tau Ceti's `SpecialOrthogonal` (and Mathlib's
`Matrix.specialOrthogonalGroup`) is the group of the standard symmetric bilinear form. It is wrong in characteristic 2,
where orthogonal groups must preserve a quadratic form (Kevin Buzzard, #7). Chris Birkbeck: Tau Ceti "should've done the
more general definition first" (#4). For roadmap C: GW in characteristic 2 is exactly the kind of point reviewers now
look at. The draft's choice (symmetric *bilinear* forms, as Morel uses) has to be stated and justified up front, with its
owner settled. Our T7 is about the topological `SO(n)` over ℝ and is not affected.

### 7.3 What follows (adopted by Konrad, 2026-12-21: "Adopt §7.3")

1. **Track R is the route; Track T as planned is not.**
   - T2 and T3 wait. If they are wanted, the way in is a small roadmap pull request that names them as targets in
     `AlgebraicTopology` (beside 8.2), and then a worker pull request. Low value; park them.
   - T5–T8 go in only as targets of roadmaps (most already are), implemented by the worker.
2. **Roadmap C first, as decided**, now with three additions:
   - characteristic 2 stated and justified up front (§7.2);
   - a human reviewer asked for before it is opened;
   - the unread locators read (two of the sources are in Konrad's library).
3. **Motivic: contribute to #7211 instead of writing D Part I.**
   - Read #7211.
   - Bring what it lacks to Kim Morrison: Milnor–Witt K-theory as its supplier (roadmap C), Morel's theorems, the
     realizations.
   - What is left is D Part II (stable), later, on top of it.
4. **Equivariant: offer to work with Fabio Neugebauer instead of writing E.** His ∞-categorical roadmap is the frame. Our
   `C₂`-specific material (the orbit category of `C₂`, representation spheres, the `C₂` computations as examples and
   checks) is what we can offer, as sections or as a downstream roadmap.
5. **A and B: no separate roadmaps.** Bousfield localization and simplicial presheaves belong to Robin Carlier's series.
   Ask him where they go, and contribute there.
6. **The atlas's own Lean foundations (decision 5 of §6).** Tau Ceti's homotopy theory will be ∞-categorical, with model
   categories as presentations. Our frames are neither, so moving the atlas to model structures now would be a second
   rewrite. Proposed:
   - keep the frames as they are;
   - build no new general foundations here beyond what the atlas's statements need now (Josh Smith's point, #229);
   - restate the atlas's statements on Tau Ceti's definitions as those land.
7. **The Zulip message**, rewritten for this situation (draft in the session notes):
   - introduce the atlas;
   - announce roadmap C and ask for a reviewer;
   - ask Kim Morrison how to contribute to #7211;
   - offer Fabio Neugebauer and Robin Carlier our `C₂` and presheaf material.

   The questions about `Roadmap: none` and other proof routes are dropped: the first is answered, the second matters
   only for T6, which waits.

### 7.4 Who works on what: the open and merged pull requests (survey of 2026-12-21)

**Repeated for roadmap C on 2026-12-23** (table: `research/roadmaps/MilnorWittKTheory/SURVEY.md`). Still nobody works on
Milnor–Witt K-theory in Tau Ceti or mathlib. What has changed or was wrong below:
- Intentions are now claimed by opening an issue in TauCetiRoadmap with the label `intention` (TauCetiRoadmap#3522), not only in
  Zulip; none is on our topics.
- TauCetiRoadmap#6633, as it stands, says that it does *not* state the homotopy t-structure over a field nor the realization
  functors; the sentence below that it covers them is out of date.
- The code for quadratic forms in characteristic two went on (TauCeti#66106, #65370, merged 22 and 23 December). It is about
  quadratic forms. The transfer of *bilinear* forms in characteristic two belongs to `QuadraticFormInvariantsPartII` §2.4 (a first
  version of this note said nobody owns it); roadmap C lifts it to `GW`. Nobody owns the chain theorem for bilinear Pfister
  spaces, now a target of roadmap C, nor the presentation of the powers `Iⁿ`, which roadmap C leaves out.
- The open pull requests grew to 2,563 in TauCeti and 462 in TauCetiRoadmap.

**Method.** With `gh`, read-only:
- all 1,491 open pull requests of TauCeti;
- the pull requests TauCeti merged from 1 to 21 December, about 12,000. Bors merges them, so GitHub lists them as closed with
  the title prefix "[Merged by Bors]". GitHub's search returns at most 1,000 per query, so I queried day by day; on 3 and
  9 December the cap was reached, so some merges of those days are missing;
- the open roadmap pull requests (420), and the roadmap pull requests merged since 20 November (the first 1,000).

Filtered by roadmap label and by keywords in the titles. Only titles were read, except for the three motivic roadmap pull
requests, whose diffs were searched. Intention claims are not in TauCeti's issues; they are in Zulip's "Project
intentions" channel, which I didn't read.

**The pace.** About 600 pull requests are merged per day. Any search for duplicates is stale within days, and so is our
pin. Every pull request or roadmap needs a fresh search right before it is opened.

**Motivic homotopy theory: two roadmaps in review, which cover most of our D.**
- TauCetiRoadmap#7211 (Kim Morrison; awaiting author, awaiting dependencies) adds `UnstableMotivicHomotopyTheory`, along with
  the roadmaps for the norm residue theorem and `MotivicSteenrodOperations`. It builds Morel–Voevodsky: model structures on
  simplicial presheaves and sheaves (including the injective one), Brown–Gersten, `H(S)` and `H•(S)` as homotopy
  categories. That is our B for the motivic case, and the foundations of D Part I.
- TauCetiRoadmap#6633 (Chris Birkbeck; AI found no errors, awaiting human review) adds `MotivicHomotopyAndCobordismDictionary`.
  It covers `SH(S)` built ∞-categorically as Ω-T-spectra, `η`, `ν`, `σ` (with `η` as the stable Hopf map), orientations,
  MGL, KGL, KQ, the homotopy t-structure and slices, `π_(0,0) kq = GW(k)`, and the complex and real realizations. That is
  most of our D Part II.
- Neither mentions Milnor–Witt K-theory. Neither builds Morel's unstable theory (strictly `𝔸¹`-invariant sheaves,
  `π_{n−1}(𝔸ⁿ∖0) ≅ K^MW_n`); #6633 cites Morel's theorem on the heart. **The gap that is ours to fill is roadmap C, plus a
  roadmap of Morel's unstable theory on top of `UnstableMotivicHomotopyTheory` and C.**

**Model categories: piece A exists.** Robin Carlier's `ModelCategoryTheory` roadmaps were merged on 2026-12-11
(TauCetiRoadmap#4660, #4663, #4665–#4667): model categories, Kan–Quillen, monoidal and enriched, and **left Bousfield
localization**. Josh Smith's TauCetiRoadmap#7260 (enriched left Bousfield localization, after Barwick) is in review. We
write nothing here.

**∞-categories and spectra: much code is landing now.**
- The roadmap pull requests TauCetiRoadmap#5273 (Robin Carlier, foundations), #2270 (a family of ∞-category roadmaps) and
  #7173 (Kim Morrison, DG and stable ∞-categories) are open.
- In TauCeti's code, under `GeneralizedCohomology`, about 45 pull requests on quasicategories were merged in three weeks,
  mostly by WHY-Op109 and Fabio Neugebauer: localizations, Cartesian fibrations, the mapping-space criteria, the fibrewise
  Whitehead theorem.
- About 30 more by Fabio Neugebauer are open. They include Ω-spectra by stabilization cells, smash products of free spectra,
  projective cofibrations of sphere modules, and equivariant material: free equivariant cell filtrations of simplicial
  principal bundles, homotopy orbits, equivariant wedge decompositions of free spectra.
- His roadmap on equivariant homotopy theory is therefore backed by code he is writing now. Our C₂ offer should go to him
  soon.

**Classical, and what touches the atlas directly** (merged unless marked open):
- `HomotopySpheres`: the Hopf invariant times the degree under precomposition (TauCeti#60562).
- `DGFloer`: `π₃(S³) ≅ ℤ` (TauCeti#54793). This is an atlas value; once our pin passes it, our statement can use it.
- `TopologicalKTheory`: closed embeddings for the stabilization of `O(n)` and `SO(n)` (TauCeti#61863). This is a step
  toward the stable `SO` that our J files wait for (`HomotopySpheres` 4A.1).
- `StableHomotopyKTheory`: abelian spaces; path-connected H-spaces are abelian (TauCeti#59323).
- `AlgebraicTopology`: the edge maps and collapse of the spectral sequences of a first-quadrant bicomplex and of Künneth
  (TauCeti#61905, #62310), the Serre spectral sequence's zero column (TauCeti#60259), homotopy bounds for relative CW
  approximation (TauCeti#63650), relative Hurewicz classes (TauCeti#55474, #55676). Open: smash products and the pointed
  exponential law for compactly generated spaces (TauCeti#58461).

**Suppliers of roadmap C:**
- `K2SymbolsBrauer` (Chris Birkbeck): finite support of the Milnor residues, rigidity of Milnor K-theory of a henselian
  discretely valued field (TauCeti#53331, #55083).
- `QuadraticFormInvariantsPartII`: Witt decomposition of singular quadratic forms in every characteristic (TauCeti#53227).
- `QuadraticFormInvariants`: the Witt exact sequence of a quadratic extension (TauCeti#59813).
- Characteristic 2 is being built on the quadratic side. Roadmap C's boundary question (who owns bilinear `GW` in
  characteristic 2) should go to the authors of these.

**What follows for §7.3.**
- Item 3 (motivic) now names two roadmaps: we contribute roadmap C, and a roadmap of Morel's unstable theory between #7211
  and #6633. Ask Kim Morrison and Chris Birkbeck where it should sit.
- Item 5 (A and B): A is merged; B, for the motivic case, is in #7211. Nothing is left for us there.
- Item 4 (equivariant) is more urgent than it looked.
- Repeat this survey before every wave of upstream work: `uv run python scripts/tauceti_survey.py --since YYYY-MM-DD` does it,
  in a few minutes, and writes `build/tauceti-survey/report.md`.
- **The survey misses what TauCeti merges from its own Forgejo server** (`git.taucetiproject.org`; found 2026-12-25): 1,942 of the 5,047
  commits between `main-2026-12-20` and `main-2026-12-24` carry `Source-PR: forgejo:…` and no GitHub pull request. The number in such
  a commit's title is the Forgejo one; on GitHub the same number is something else. Until the script reads the commits too, look
  through `git log` between two tags as well, and cite the commit.


### 7.5 Replies in "Atlas of Spheres up/downstream" (from 2026-12-21)

The topic where Konrad posted (§6, decision 1). Replies as Konrad passed them on; what each means for the plan.

1. **Robin Carlier, 2026-12-21, 16:56** ([message 653564733](https://leanprover.zulipchat.com/#narrow/channel/610393-Tau-Ceti/topic/Atlas.20of.20Spheres.20up.2Fdownstream/near/653564733)).
   - *Unstable motivic homotopy theory: wait a little for the higher-categorical roadmaps.* With them the ∞-category of
     `𝔸¹`-motivic spaces is a localization of the ∞-category of Nisnevich sheaves, and its presentation by a model category
     of simplicial sheaves is a theorem about it. This confirms §7.3, items 3 and 6: no motivic foundations of our own; the
     motivic work waits for the ∞-categorical series, and what we bring to #7211 is what sits on top of it (Milnor–Witt
     K-theory, Morel's theorems, the realizations), not a model-categorical construction.
   - *He welcomes roadmap C's treatment of characteristic two for GW and `K^MW`.* He formalized `K^MW` of a field in
     [KMilnorWitt](https://github.com/robin-carlier/KMilnorWitt) (Apache 2.0, Lean v4.30), taking the generators and
     relations of GW as its definition there. The atlas data has it (`kmilnorwitt_carlier`); roadmap C at `039fb7c` does not
     name it yet. He is the author of the paper Layer 1 rests on (arXiv:2306.16985) and of TauCetiRoadmap#5273.
   - What follows (proposed, for Konrad):
     - roadmap C names KMilnorWitt as prior formalization, and its §§1.4–1.5 compare their own route (GW of bilinear forms,
       then its presentation as a theorem) with his (the presentation as the definition). Whether Tau Ceti wants the
       presentation as the definition, the forms as the definition with the presentation a theorem, or both with the
       comparison, is the characteristic-two ownership question in another form; it can go back to the topic;
     - done 2026-12-23: the draft names KMilnorWitt, defines `GW(F)` by forms and proves the presentation as a theorem
       (its §§1.4, 1.5), and owns the ring `GW(F)`, while `QuadraticFormInvariantsPartII` keeps `W_b(F)`;
     - Robin Carlier is the natural reviewer of roadmap C (§6, decision 6), if he is willing;
     - the comparison of KMilnorWitt with Layer 1, deferred by Konrad earlier the same day ("Not now"), becomes the first
       task of the next roadmap C lane.
