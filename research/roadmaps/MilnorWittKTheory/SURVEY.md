# What already exists around Milnor–Witt K-theory in Tau Ceti

Not part of the roadmap; working notes for its authors. State of 2026-12-23, read from TauCeti at `0bb1a10d622`, TauCetiRoadmap
at `12d5dae55`, the open and recently merged pull requests of both, and mathlib's pull requests. The section numbers in the last two columns are those of
`README.md` in this folder.

| Topic | Who | PR or file | State | What the roadmap takes from it | What it must not contain |
|---|---|---|---|---|---|
| Milnor–Witt K-theory itself | nobody in Tau Ceti or mathlib | no roadmap, pull request, `intention` issue or code | free | – | – |
| The same, outside Tau Ceti | Robin Carlier | `github.com/robin-carlier/KMilnorWitt`, last commit 2026-06-13, Apache 2.0 | the ring over a field; `GW` *defined* by generators and relations; characteristic-two vanishing. No grading, no Milnor quotient, no bilinear forms | the paper arXiv:2306.16985 as a source; the project is cited | copied code. Coordinate before filing |
| Milnor K-theory of fields | CBirkbeck (roadmap), several (code) | roadmap `K2SymbolsBrauer`; `TauCeti/RingTheory/MilnorK/` | ring, residues, Bass–Tate sequence, simple transfers, Weil reciprocity on `ℙ¹` proved; norms of all finite extensions (§10.24, Kato) and base change (§10.25) not yet | target of `toMilnorK`; the comparisons in §§2.3, 3.2, 3.3, 5.4; the norm in §5.5 | any Milnor K-theory, residue or norm of its own |
| Witt ring, Pfister forms, `2` invertible | several | roadmap `QuadraticFormInvariants`; `TauCeti/LinearAlgebra/QuadraticForm/Witt/` | done, with quadratic extensions | §1.6 for `2` invertible; a lemma in §4.4 | a second theory of quadratic forms |
| Scharlau transfer, `2` invertible | rudygt, others | `QuadraticForm/Transfer/`; TauCeti #59813 (merged 2026-12-18) | done | the map on `W` in §5.2 | its construction; only the lift to `GW` and the twisted form are ours |
| Bilinear transfer, characteristic two | – | `QuadraticFormInvariantsPartII` §2.4 | roadmap only | the map on `W_b` in §5.2 | the same |
| Quadratic forms in characteristic two | journeyseeker29-dotcom, others | TauCeti #53227, #66106, #65370 (merged 13 to 23 Dec), #66968 (open) | Witt decomposition, Springer, Cassels–Pfister | nothing directly: these are quadratic, ours are bilinear forms | quadratic forms in characteristic two |
| Bilinear Witt ring `W_b`, `I_b` | – | `QuadraticFormInvariantsPartII` §0.4 | roadmap only | anisotropic representatives, Pfister generators; identified with `GW(F)/(h)` in §1.6 | these facts again |
| Milnor homomorphism, Milnor conjecture for the Witt ring, Kato in characteristic two, Hauptsatz | – | `QuadraticFormInvariantsPartII` §§3.2, 3.5, 3.6, 2.11 | roadmap only | the deep input of Layer 4 | proofs of these |
| Presentation of `Iⁿ` for all `n` (Arason–Elman) | nobody | found in no roadmap | missing | – | left out: Layer 4 does not need it; it proves `K_*ᵂ ≅ I^*` directly. The chain theorem for bilinear Pfister spaces, also in no roadmap, is a target (§4.2) |
| Unramified Witt sheaves | – | `QuadraticFormInvariantsPartII` §3.3 | roadmap only; Zariski, perfect base, characteristic not two | nothing; the boundary is stated under Scope | purity of the Witt group |
| `GW`, `W` of exact categories; second residue | – | `GeometryOfNumbersAndQuadraticArithmetic` §6.4; Part II §0.3 | roadmap only | comparison in §1.9 and §2.3; a dimension bound (§6.10) in §4.4 | Witt groups of exact categories or Dedekind domains |
| Grothendieck–Witt spectra | – | `HermitianKTheoryOfPoincareCategories` | roadmap only | nothing | higher Grothendieck–Witt groups |
| Nisnevich topology, sheaves | several | `SchemeAndStackFoundations` §§2.12, 2.13; `Scheme.smallNisnevichTopology` | topology and its description by residue fields done | the site of §6.2 | a topology of its own |
| Normal schemes, codimension one | several | `SchemeAndStackFoundations` §0.30; `Scheme/Normal.lean` | done | §6.1 | – |
| Sheaves with transfers, strict homotopy invariance | – | `MotivesAndAlgebraicCycles` §§4.3, 4.5 | roadmap only; for transfers in Voevodsky's sense, which Milnor–Witt K-theory does not have | nothing | cohomology of the sheaf |
| ∞-sheaves, ∞-categories | robin-carlier, others | TauCetiRoadmap #5273 (open), `EnhancedDerivedSheaves` | in progress | nothing: Layer 6 is a sheaf of groups | anything ∞-categorical |
| Unstable motivic homotopy | kim-em | TauCetiRoadmap #7211 (open, waits for its author and for other roadmaps) | six roadmaps; Milnor–Witt K-theory is not mentioned | a later roadmap on homotopy sheaves would need it | homotopy sheaves, spheres |
| Stable motivic homotopy | CBirkbeck | TauCetiRoadmap #6633 (open, in review) | ∞-categorical; states no homotopy t-structure over a field | the same | the same |
| Galois cohomology, index two | several | `ContCohomology/Corestriction/IndexTwo/CupExact.lean` | the exact sequence with cup product by `(−1)` is proved | §4.4 | this sequence |
| Mathlib | – | no pull request on Milnor–Witt K-theory, Grothendieck–Witt rings or the Nisnevich topology found | – | – | – |

## Which statements were read at the source

Every statement cited in `README.md` was read at its locator in the version its References name, with these limits. Morel's book was read in
the author's manuscript, and Elman–Karpenko–Merkurjev in the preprint of December 2007; neither was compared with the printed book. Of Kato's paper only the
statement of the theorem was read.

## What the first roadmap contains, and why it stops there

Layers 1 to 5 are the theory over fields; Layer 6 is the sheaf that needs nothing but them and the Nisnevich topology that exists. Morel's sheaf on all of
`Sm/k` is left out: its pullback along closed immersions contains a hard theorem (his axiom (A4)), and its cohomology and its meaning as a homotopy
sheaf depend on roadmaps that are still open (#6633, #7211).
