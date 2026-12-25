# Interim plan: statements, rebase readiness, and the work outside Lean

> **Adopted 2026-12-21 (Konrad: "I agree with your recommendations", §8); the first milestone, I1, is §9; nothing is started yet.** Konrad, the same day: "it makes sense to wait on the
> Zulip discussion as well as on further TauCeti efforts (in particular in general homotopy theory and infty-cats) that
> we can then just build on top of. So we might focus on formalizing statements (there is still a lot to do), refactoring
> what we already have to make rebasing on TauCeti's future work (looking at the unfinished roadmaps) easier, and the
> non-Lean work for now." This note turns that into four tracks, says what pauses, and lists the questions for Konrad
> (§8). It does not replace `lean-track-plan.md` or `tauceti-plan.md`; it sets the order of work until §7's checkpoints.

## 1. The direction in one paragraph

Robin Carlier's reply (`tauceti-plan.md` §7.5) and the survey of pull requests (§7.4) say the same thing: Tau Ceti's
general homotopy theory is being built ∞-categorically now (TauCetiRoadmap#5273, #2270, #7173; about 45 merged and 30 open
pull requests on quasicategories), the motivic theory will be a localization inside it (#7211), and the stable motivic
dictionary sits on top (#6633). Proof work on our own frames in those areas would be rewritten when they land. So the
interim spends its Lean effort on what survives a rebase: **statements** (what the atlas claims, stated precisely,
including the hard theorems our definitions silently rest on) and **seams** (code shaped so that our frames can be
swapped for Tau Ceti's with a local change). Proof work continues only where it stands on ground Tau Ceti will not
replace. The data and the site go on as before, led by W2.

## 2. What pauses

| Work | Why it pauses | Picks up when |
|---|---|---|
| Lane K: the realization functor, R3 (rest) to R7 | built on our model-categorical frames; Tau Ceti's realizations will come from the ∞-categorical localization | #7211 and the ∞-categorical series give `H(k)` and its realizations |
| Lane L: the `C₂` completion, C2C.2 to C2C.7 (12–18 sessions) | needs stability (R2) and lives on our `C₂` spectra; Fabio Neugebauer's spectra and equivariant roadmap are landing | his roadmap is filed, or our offer to him is answered |
| Lane G: the values `π_{b,b}(Q_q)`, V4.3 | motivic values on our frame | #7211 |
| The stability package (R2 of `lean-track-plan.md`: Freudenthal for `n`-connected Kan complexes, Blakers–Massey) | Tau Ceti plans homotopy excision and general Freudenthal (`GeneralizedCohomology` G2.5); question 1 of the Zulip post asks about it | G2.5 lands, or the topic answers question 1 |
| Motivic foundations (model structures, the structure of `SH(S)`, base change) | Robin Carlier: wait for the higher-categorical roadmaps | the same |
| The route to the second stem (lane C, route (a), 2,500–4,000 lines) | Tau Ceti's Serre spectral sequence is landing piece by piece (TauCeti#60259, #61905, #62310) | to decide, §8 question 11 |

Nothing is deleted. Each lane's state is in its note; the trunk keeps the branches.

## 3. Track A: statements

The atlas's first Lean goal is a statement for every item on formalized notions. 3,455 statements are generated; 28 items
have none (`build/lean.json`, `skipped`).

**A1. The 28 items without a statement, by what blocks them.**

| Blocker | Items | Proposed |
|---|---|---|
| A map rule that holds after completion at `p` | 13 motivic and `C₂` map rules (`dugger_isaksen_*`, `gheorghe_isaksen_tau_local_betti`, `stahn_tau_local_betti_{3,5,7}`, `heller_ormsby_p_complete_*`), and 2 "after completion at 2 and `η`" (`bgi_*`) | first a check (S): can the maps between completed groups be defined on the present completion (`SequentialSpectrumCompletion.lean`, `BousfieldKan.lean`) without stability? If yes, state them; if not, they wait with R2 |
| The same for a classical group | `g2_spin7_injective_at_2` | the groups are finitely generated, so completion at 2 is `⊗ ℤ₂` on the homotopy groups: statable now (S) |
| A symbol whose definition would hide a theorem | `Hmot` (2), `KadamsQ` (2), `pi_kq` where 2 is not invertible (2) | state each with the theorem it rests on as an explicit hypothesis, the rule of `tauceti-plan.md` §2 (question 7) |
| A localization of a sheaf that is not of abelian groups | `afh_rational_*` (2) | waits for a real rationalization of sheaves (`TODO.md`, "rationally 0 done properly"); not in the interim |
| The order `q` of the residue field of a `p`-adic field | `ormsby_padic_hz_quotient` | decision 10 of `lean-track-plan.md`: define `q` as the cardinality of the residue field of the valuation ring, then state (S–M; question 8) |
| The stable J-homomorphism | `j_so_injective`, `j_so_surjective` | waits for Tau Ceti's stable `SO` (`HomotopySpheres` 4A.1; TauCeti#61863 is a step) |
| No map from `classical_so` to `exceptional` | `spin9_f4_iso` | parked (L5 of the lane plan) |

So the interim can state about 1 + 6 + 1 items at once, and 15 more if the check of the first row comes out yes.

**A2. The hidden hard theorems, stated.** Many definitions rest on comparisons that are neither proved nor assumed: the
Props `GW00EqGWSm` and `GW1Comparison`; the items "not formalized" in `TODO.md` under the motivic sheaves, `KQ`, the
effective cover, `EtaPeriodicPi`, the realizations, `StablePi` and `SH(S)` (for example that the stable equivalences of
`ℙ¹`-spectra are the `π_{*,*}`-isomorphisms, after Jardine). Each becomes a named statement in one place, with its source
and locator, used as a hypothesis where an atlas statement needs it. This is the preparation item of `tauceti-plan.md` §2
carried through, and it doubles as the checklist of a rebase: a rebase onto Tau Ceti's definitions has to prove exactly
these statements for them (M).

**A3. Ext in Lean, wider.** The Ext tables over `A(1)` and `A(2)` (W4: `classical-A1-2`, `motivic-c-A1-2` to `t ≤ 40`;
`classical-A2-2`, `motivic-c-A2-2` to `t ≤ 100`) get Lean statements in the form of the existing ones (Ext over `A` for
`t ≤ 20`, over ℂ for `t ≤ 16`), proved as far as the computation is cheap. Independent of Tau Ceti (M).

**Not in the interim:** Lean statements for elements and Toda brackets (they need composition products, `HomotopySpheres`
3A.3, not landed); statements for the new spectra (ko, tmf, kq need definitions Tau Ceti's `TopologicalKTheory` and #6633
will give).

## 4. Track B: rebase readiness

**B1. The rebase map (S–M, first).** One table, `research/rebase-map.md`: every general construction of ours against the
Tau Ceti roadmap item that will supply it, with that item's status and the shape of its definition.

| Ours (examples) | Tau Ceti, as far as known |
|---|---|
| simplicial presheaves on a site, the Nisnevich and `𝔸¹`-local setup, `π_{a,b}` | #7211 `UnstableMotivicHomotopyTheory` (open), on #5273 and the ∞-categorical series |
| `MotSpectrum`, `SH(S)`, `StablePi`, `η` | #6633 `MotivicHomotopyAndCobordismDictionary` (open), #7173 stable ∞-categories |
| `C₂` spaces and spectra, `SH(C₂)`, fixed points | Fabio Neugebauer's equivariant roadmap (planned), his open pull requests on spectra |
| the stable frame, completions | #7173, `GeneralizedCohomology` |
| Freudenthal, the suspension, stable stems | `HomotopySpheres` 3A, `GeneralizedCohomology` G2.5 |
| Bousfield localization, model structures | `ModelCategoryTheory` (merged 2026-12-11), #7260 |
| GW and Witt rings, `K^MW` | roadmap C (ours), `QuadraticFormInvariantsPartII`, KMilnorWitt |

`scripts/tauceti_survey.py` gets the list of watched roadmaps, so the survey every two weeks (§7) refreshes the status
column.

**B2. Seams (M per frame).** For each frame, measure which atlas statements and proofs see through its definitions (the
way the spike S0 measured proofs that unfolded Tau Ceti's definitions by `rfl`), then give the frame an API of
characterizing lemmas and move the proofs onto it. A rebase is then: build Tau Ceti's object, prove the API lemmas for
it (A2 says which), swap. Start with `π_{a,b}` (the most statements), then `SH(S)` and `SH(C₂)`.

**B3. Less to rebase.**
- S3 part two (maps of homotopy data, `η` on them, `piCast`): one stable frame instead of two, half the rebase (M).
- The module conversion, bottom up, as decided; it continues.
- The small duplicates of `TODO.md`: two names for one theory (`milnorWittTheory n`, `milnorWittResidueTheory.unramifiedTheory n`), the casts along equal degrees (one homomorphism each), `stablePiSequence` beside `piSequence` (S).
- At every pin move: drop what Tau Ceti now has (as for `essentiallySmall_homologicalComplex`, `isDistinguishedAt_of_dvd`, `prime_coe`).

**B4. Tau Ceti's conventions where its roadmaps fix them** (S each): the residue with the uniformizer last (lane K found
`milnorResidue` is `(−1)^(n−1)` times Morel's), the sign of a permutation of cube coordinates (decision 17 of the lane
plan, a lemma for Tau Ceti first), the ordering convention of `AlgebraicTopology` 8.2 (adopted).

**B5. Later, if B1 shows it pays:** discrete valuation rings in Morel's files (M5, L), towards Tau Ceti's `MilnorK`
residues and roadmap C.

## 5. Track C: Tau Ceti, small and gated

Every outward step stays Konrad's, each time.
- **C1.** Before the reply to Robin Carlier: roadmap C names KMilnorWitt as prior formalization, and its §§1.4–1.5
  compare the two routes to GW (forms first, presentation as a theorem; or the presentation as the definition). Pushed, so
  the reply can link it (S; question 1).
- **C2.** Roadmap C to filing quality only after the GW question is answered, so Layer 1 is not rewritten twice: §3.2,
  Layer 4, the Milnor 1970 locator, Morel's numbers against the printed LNM 2052, a recompile against Tau Ceti `main`
  (M–L).
- **C3.** A one-page summary of our `C₂` material for Fabio Neugebauer (what, which file, which item of his roadmap it
  would feed), ready for when Konrad writes to him (S; question 4).
- Motivic (#7211, #6633): nothing until the ∞-categorical roadmaps are in, as Robin Carlier advises.

## 6. Track D: outside Lean

In the order of K8 (`elements-spectra-ext-plan.md`):
- **W2** (M, first): the generators of the classical stable stems 0–20 with products and Toda brackets, from Toda Ch. XIV and Ravenel Table A3.3; is a copy of Toda at hand to read Ch. XIV at its locators? (question 13).
- **W3** (L): the Ext pages and the bound (P2, P3 of `ext-pages-plan.md`), linked to the elements.
- **W5–W7** (M–L): ko, ku, the K(1)-local sphere and kgl from the sources read (`spectra-reading.md`); tmf from Bruner–Rognes, the preliminary version, cited as read. W8 (the covers of KQ) after K3 (question 12).
- **Data chores:** the monthly arXiv look (next early January 2027); the stable-range imports over ℝ and `𝔽_q`; the next frontier cells; the "why" of the 2-primary summands outside the image of J.
- **Site:** the rest of the grid map (only the cells in view, the view in the address, the static table page).
- **Release `v1.0.0`:** what is Konrad's (Zenodo, GitHub settings, the announcement), and the archive copy (zip of the built site, PDFs per page).

## 7. Order, sizes, checkpoints

**First round, side by side** (each in its own worktree, `LEAN=0` except where Lean is the subject):
1. W2 (D);
2. A1's two checks and the eight items that can be stated at once (A);
3. B1, the rebase map (B);
4. C1, KMilnorWitt in roadmap C (C).

**Second round:** A2, B2 on `π_{a,b}`, B3 (S3 part two), A3, W3, W5–W7.

Rough size of the interim:

| Track | Sessions |
|---|---|
| A | 5–8 |
| B | 6–10 |
| C | 2–4 |
| D, W2 | 2–3 |
| D, W3 | 3–4 |
| D, W5–W7 | 3–5 |

The counts, the graph and the changelog stay the integrator's, as now.

**Checkpoints, every two weeks:**
- `tauceti_survey.py`, a pin move, and B1's status column;
- the replies in the Zulip topic.

**The interim ends** when two things hold:
- the GW question of roadmap C and the home of Morel's unstable theory are answered;
- #5273 and #7211 are merged.

Then comes the next plan, the rebase itself, with A2 as its checklist and B2's seams as its places.

## 8. Questions for Konrad, and his answers

Konrad, 2026-12-21: "I agree with your recommendations", except that four things are **postponed indefinitely**: the paid
test draft, a mail to the authors of open Dissent entries, the leads pipeline, a Zenodo release (`TODO.md`, last section).
So every recommendation below is decided as written; question 13 answered itself (Toda's book is in Konrad's library,
`docs/`, and was read for the atlas on 2026-12-07). The questions were put in full in the conversation; in short:

1. The reply to Robin Carlier, and KMilnorWitt into roadmap C first? **Yes, C1 first, then the reply.**
2. GW in roadmap C: forms with the presentation as a theorem, the presentation as the definition, or both? **Ask in the reply; keep forms, offer the comparison as a target.**
3. A reviewer (§6, decision 6): ask Robin Carlier for roadmap C? **Yes, in the reply.**
4. Write to Fabio Neugebauer now (C3 first)? **Yes, soon; his code is landing.**
5. Pause lanes K, L, G and the motivic foundations as in §2? **Yes.**
6. R2, the stability package? **Not funded; wait for G2.5 and the answer to question 1 of the post.**
7. Symbols whose definition hides a theorem: state with the theorem as an explicit hypothesis? **Yes.**
8. Define `q` for `p`-adic fields (decision 10)? **Yes, as the cardinality of the residue field.**
9. Superstructure decision 3, statements and proofs apart? **No (lane U's measurement).**
10. S3 part two now, as part of B3? **Yes.**
11. Lane C's work (the Gysin sequence, the route to the second stem): pause or finish? **Finish C3.3 (classical, on Tau Ceti's spaces); pause the second stem until Tau Ceti's Serre spectral sequence is in.**
12. K3, the covers of KQ as rows? **Yes, as proposed.**
13. Toda 1962 for W2: is a copy at hand? **Yes: Konrad's library, `docs/` (read for the atlas on 2026-12-07).**
14. D5, ℝ before BP\_\*BP? **Yes, but the ℝ page needs data that is not only in charts.**
15. Sessions per wave (§6, decision 7)? **The sizes of §7 as the budget of the interim.**
16. Smaller ones: the erratum on Ravenel 8.10 (`unclear`): **yes**; M5 and M6 last; the Proof page later; the paid test draft, the mail to Dissent authors, the leads pipeline (keys, ledger split) and Zenodo: **postponed indefinitely**; GitHub settings and the announcement stay Konrad's.

## 9. Milestone I1: the first round, in six sessions

Each session in its own worktree, from the commit of its integrator. `df -h /` before a Lean build (a lagging worktree
pulls about 10 GB of mathlib); `LEAN=0` where Lean is not the subject. Every session commits in between, merges nothing
into `main`, pushes nothing, and sends nothing outside the repository. Pushes and deploys need Konrad's word, each time.

**Integrators.** The Lean track session integrates I1.2–I1.5 and I1.6's Lean part on its trunk, as it does now. The parent
session integrates I1.1 on `main`. At the end the trunk merges `main`, runs the full `./check.sh`, and does the
bookkeeping (`lean_bookkeeping.py --what …`, the graph, the counts, the changelog); then one push and one deploy, on
Konrad's word.

| # | Session | Track | Size | Writes | Done when |
|---|---|---|---|---|---|
| I1.1 | W2: elements of the classical stable stems 0–20 | D | M | `data/atlas.yaml` (element tables, relations), `docs/VERIFICATION.md`, the stem pages | every stem 0–20 lists its generators with order, filtration and detecting class; products and Toda brackets as relations; the checks E098–E102 pass; the generators show on the stem pages |
| I1.2 | Statements, first batch (A1) | A | M–L | `scripts/atlas/lean_terms.py` and the generator, new definition files, one entry of `data/atlas.yaml` | `g2_spin7_injective_at_2`, the six symbol items (with named hypotheses) and `ormsby_padic_hz_quotient` (with `q`) are stated; the check on completed maps is written up, and if it comes out yes the 15 completed map rules are stated too |
| I1.3 | The rebase map (B1) | B | S–M | `research/rebase-map.md`, `scripts/tauceti_survey.py` | each general construction of ours has its Tau Ceti counterpart, status and shape; the survey refreshes the status |
| I1.4 | KMilnorWitt in roadmap C (C1; a new lane with lane K's notes, lane K is archived) | C | S | `research/roadmaps/MilnorWittKTheory/` | the draft names KMilnorWitt as prior formalization and its §§1.4–1.5 compare the two routes to GW; `Suggested.lean` still compiles |
| I1.5 | The Gysin sequence, C3.3 (a new lane with lane C's hand-over; lane C is archived) | – | M | `Theory/Classical/`, `Theory/Foundations/` | the classical Gysin sequence of a sphere bundle over a CW base, sorry-free, with its cells |
| I1.6 | Ext over A(1) and A(2) in Lean (A3) | A | M | the Ext files in `Theory/Steenrod/` and their generator | the tables of W4 have Lean statements like the existing ones, proved as far as the computation is cheap, with the cost measured |

**Briefs, in short** (each session gets its brief from its integrator in full):
- **I1.1.**
  - Sources: Ravenel 2003, Table A3.3 (the author's PDF of the second edition, used for the atlas before); Toda 1962, Ch. XIV and its tables (Konrad's copy in his library).
  - Rules: tables only, no charts (rule of 2026-12-08). Toda and Ravenel disagree on names or relations? Record it as a Dissent entry. A misprint found on the way is entered.
  - Verification: `citation_checked` only for what was read at its locator, logged in `docs/VERIFICATION.md`; everything else enters `unverified` with a reason.
  - Format: SPEC §13.39 as built. The display is the smallest one that shows the generators on a stem page, with Playwright coverage.
- **I1.2.**
  - `g2_spin7_injective_at_2`: completion at 2 as `⊗ ℤ₂` on finitely generated groups, or 2-localization if that is what the source means; read the locator first.
  - Symbol items: the theorem each definition would hide becomes a named `Prop`, with its source, taken as a hypothesis of the statement.
  - `q`: `Nat.card` of the residue field of the valuation ring; powers and `q` in the expression language; the data entry rewritten.
  - The check on completed maps before any of the 15: if the maps need stability or a functorial completion, stop and report.
- **I1.3.**
  - Read only, with `gh`: the roadmaps and open pull requests named in `interim-plan.md` §4 B1 and `tauceti-plan.md` §7.4.
  - One row per general construction (the frames of `Theory/Presheaf`, `Motivic`, `Stable`, `Equivariant`, `Realization`, `KTheory`, `MilnorWitt`, `Morel`): the Tau Ceti item, its status, the shape of its definition (∞-categorical localization, model category, algebraic), and what a rebase would have to prove (the input of A2 in I2).
- **I1.4.**
  - Read KMilnorWitt on GitHub read-only (`gh api`, web view); no clone, nothing run.
  - Compare honestly. Keep forms as the draft's definition and offer the comparison as a target, so Konrad's reply to Robin Carlier can link it.
- **I1.5.** Lane C's hand-over (in the Lean track session's notes) is the brief.
- **I1.6.** Start from the existing Lean Ext statements and their generator. Measure the build cost before stating 1,864 + 5,100 classes; if it is too high, state a prefix and say where the cost lies.

**Order inside I1.**
- All six start together.
- I1.4 is the smallest. Its result is pushed first, on Konrad's word, so that he can reply to Robin Carlier.
- I1.1 and I1.2 both touch `data/atlas.yaml`, in different entries: the integrator merges I1.1 first and runs `fmt_atlas.py`.

**Between I1 and I2: Verso docstrings (V), decided 2026-12-21 (Konrad: "yes to the verso plans").**
- **The situation:** mathlib master writes its docstrings in Verso since 2026-12-18: every file migrated, the default `doc.verso true` set (mathlib4#47535), and Markdown math replaced by Verso's math syntax with citations in the `cite` role (#47549, #47242). Tau Ceti has Verso docstring roles of its own (`scripts/DocRoles.lean`). Our pin was 21 commits before the switch then; since 2026-12-25 it is past it. Our 399 files are Markdown docstrings, with about 4,700 spans of `$…$` math in 80 files.
- **Why it matters:** nothing breaks while we keep Markdown, but every file offered upstream must be in Verso. The exporter (`lean/ArgumentExport.lean`, `findDocString?`) and the site's rendering of docstrings must follow any change.
- **The steps:**
  1. Check what `findDocString?` returns for a Verso docstring.
  2. Convert by script: Markdown math to Verso math, references to `cite` where the neighbouring mathlib module does.
  3. Set `doc.verso true` for the package.
  4. Adapt the exporter, the site's renderer and their tests.
- **Size:** M.
- **Timing:** it touches every hand-written file, so it runs alone, like S1, with no Lean lane active, after the pin has moved past mathlib's switch (it has, with `main-2026-12-24`).
- **Verso Blueprint** still has no licence file (2026-12-21), so decision 4 of the lane plan (our own exporter) stands.

**Next, I2** (after I1 and V):
- A2, the hidden hard theorems stated, with I1.3's map as its list;
- B2, seams, first on `π_{a,b}`;
- B3, S3 part two and the small duplicates;
- W3, the Ext pages and the bound;
- W5–W7, the spectra atlases;
- C3, the page on our `C₂` material for Fabio Neugebauer.

(The Ravenel 8.10 erratum is entered: `ravenel_1984_8_10_exponent_j`, 2026-12-21, as a misprint.)
