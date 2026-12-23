# Independent review of the draft, 2026-12-23

Not part of the roadmap. One independent agent (Claude) read the first complete version of `README.md` as a sceptical Tau Ceti reviewer, with the
project's rules, the merged roadmaps, the code and the sources, and without the authors' view of the draft. It is no substitute for a human reviewer. It
found no sign error; it recomputed Layers 1 to 5 by hand. Section numbers in the first column are those of the version it read.

| # | Point | What became of it |
|---|---|---|
| 1 | §6.2: the direct sum over all degrees is **not a sheaf** of rings (infinitely many copies of `Spec ℝ`) | **False statement, corrected:** each degree is a sheaf, with products; the counterexample is a check |
| 2 | §5.2: the bilinear transfer in characteristic two is owned by `QuadraticFormInvariantsPartII` §2.4 | Right, our survey was wrong. The map on `W` is taken from there; only the lift to `GW` and the twist stay |
| 3 | §1.6 proves again what `QuadraticFormInvariantsPartII` §0.4 and Tau Ceti have | Those facts are now imported; the cartesian square stays |
| 4 | §4.2 cited sections of `ProfiniteCohomology` that stop in degree two | No longer needed: checking this, we found the sequence proved in Tau Ceti (`exact_cor_cup_of_index_two`) |
| 5 | §4.1 used the chain theorem for bilinear Pfister spaces, which nobody builds, and misquoted its steps | It is a target now (§4.2), with the refinement of the steps |
| 6 | §1.5: the proof route assumed the hard step | Replaced by Elman–Karpenko–Merkurjev's proof, with the missing needs |
| 7 | §4.3: "the relations of `Kₙᵂ`" is not a presentation | Removed; the presentation of Arason and Elman is named as outside |
| 8 | Unramified Witt sheaves of `QuadraticFormInvariantsPartII` §3.3 not mentioned | The boundary is stated under Scope |
| 9 | `s_*(Iⁿ) ⊂ Iⁿ` proved from the fibre square could not be used by that roadmap without a cycle | Proved without Layer 4, in its own section (§5.3) |
| 10 | Existing Tau Ceti lemmas not named; `[F : F²] = 2^d` without a source | Named; a short proof is given |
| 11 | §1.4: metabolic spaces, no proof | Proof added |
| 12 | §2.5: well-definedness too short | Written out |
| 13 | §5.5: `sⱼ ≠ 0` missing | Added, with the reason |
| 14 | Sections too large: §§1.9, 2.2, 4.1, 4.2, 4.3, 5.3 | Split, except §2.2: the formulas there are checked on the same generators as the construction |
| 15 | Format: suppliers without a heading of their own, a reading log in the references, a sentence about the state of another roadmap | Corrected; the reading log is in `SURVEY.md` |
| – | Suspected: a more direct supplier for the cohomological dimension of `ℚ(√−1)` | Used (`GeometryOfNumbersAndQuadraticArithmetic` §6.10) |
| – | Suspected: norm residue isomorphism for fields not stated separately in `KTheoryFiniteLocalFields` §3.0a | Not needed: §4.4 uses `QuadraticFormInvariantsPartII` §3.5, which has the form for fields |

## Second look at the revised sections, the same day

The same agent read the changed sections again (§§1.4–1.6, 1.9, 2.5, Layer 4, §§5.2–5.7, 6.1, 6.2, 6.4, Scope, contracts; new numbering). It found no
false statement and no circle. Its eight points are all worked in:

1. §6.4: the lemma we had named does not prove that a function without zeros or poles is a unit; the two theorems that do are named now.
2. §4.4: the identification of the abstract character of the index-two sequence with `(−1)` was missing.
3. §6.1: finiteness of the residues had no proof.
4. §4.1: the cases `x = 0` and `y = 0` were missing.
5. §4.5: a parenthesis used a bound that §4.4 does not state.
6. §1.4: the alternating case had no supplier; it is avoided now.
7. §1.6: the suppliers with `2` invertible were not named.
8. The list of what is taken from Tau Ceti did not match the sections.

Not covered by either reading: the content of `Suggested.lean` (it compiles), page numbers of Milnor 1970 and Milnor–Husemoller, and Kato's paper. The
corrections after the second look were not read again by the agent.
