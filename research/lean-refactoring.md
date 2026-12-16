# Refactoring the Lean code towards mathlib

> **Note, 2026-12-16. The clean-up is built** (packages K1–K8 in `lean-next-steps.md` §2): §2, §3.1–3.3, §3.5, §4.1, §4.5,
> §4.6 and the folders of §6 (`lean-upstream.md`). Nothing went upstream. Not built: §3.4, §4.2–4.4, §4.7, §4.8; what is left of the rest
> is in `TODO.md`. §7.2, §7.3 and §7.5 are still open. The text below describes the state before the clean-up. Konrad asked for a systematic review of
> our Lean code: what could be more elegant, in code and in mathematics, with mathlib as the end goal.
> The decisions that are his are in §7.

**What was read.** The 154 hand-written files of `lean/AtlasOfSpheres/` (about 30,400 lines), in seven groups, against the
pinned mathlib and TauCeti. The generated tables and statements were left out.

**How sure each point is.**
- **built**: the change was made in a copy of the library, and the whole library compiled with it;
- **checked**: the replacement compiles on its own against the present library, without `sorry`;
- **read**: both statements or proofs were compared, nothing was compiled;
- **guess**: a design idea, not tried.

Line savings are counted for *built* and estimated otherwise. Sizes: S is one or two files, M several files with
unchanged statements, L a redesign.

## 1. The result in short

- **No definition and no statement was found to be wrong.** Some docstrings are (§2.1).
- The layering is right: theories with residues, then unramified sheaves, then the sheaves on the smooth site. It should stay.
- The main weakness is **repetition**. Milnor K-theory was built first by hand and later again as a case of the general
  theory; the hand-made version is still there. The same holds for sphere models, fibrant replacements and presheaves of
  Grothendieck–Witt groups.
- The second weakness is **detours around equalities that hold only up to transport**: `eqToHom`, casts, `erw`. In each
  place examined there is a definition for which the equality holds by `rfl`.
- About 4,000 to 5,000 of the 30,400 lines look removable without losing a statement (estimate; 911 of them are *built*).

Two experiments on a copy, each a build of all modules:

1. **The option `backward.isDefEq.respectTransparency.types false`.** 78 files set it for the whole file, which mathlib would
   not accept. With named category instances for the two sites it is needed for 35 single declarations only (2 are marked that way today). No proof changed.
2. **Three proofs replaced** (§3.1, §3.2, §3.3 in part): 911 lines fewer. The replaced theorems keep their statements and use only the three
   standard axioms.

## 2. First: safe and small

Each point is a commit of its own, and none changes a statement.

1. **Documentation that is out of date** (read; S). `KMSm` and `KMWSm` are called placeholders, or axiom (A4) unproved, in
   `MilnorSections`, `MilnorNisnevich`, `MilnorSheaf`, `MilnorKM`, `MilnorSpecialization` and `MilnorWittSheaf`; both sheaves are defined in
   `SmKTheory.lean`. `MotivicSpace.lean:115` says that the sphere `S^{p,q}` for `q > p` is `S^{0,q}`; the definition gives `S^{q,q}`.
   `MotivicSpace`, `MotivicSuspension` and `MotivicHomotopy` describe an older state in their headers.
   `MotivicSpectrum` should name the hypothesis under which its `SH(S)` is the one of the literature (noetherian of finite
   dimension is enough; harmless over a field; the argument is ours, no source was checked).
2. **The transparency option** (built; S). Named instances `Category (SmSite S)` and `Category (SmFlat S)`, then the option
   only as `set_option … in` on the 35 declarations. This is how mathlib itself uses it.
3. **The three `maxHeartbeats`** in `MorelCompletionB5` (built; S). They are not needed: the dearest proof uses 121,593 of the
   default 200,000.
4. **One lemma: if `z` lies over `y`, the valuation of `z` extends that of `y`** (checked; S). It replaces eight inline proofs
   and removes superfluous hypotheses. Other points build on it.
5. **Things that mathlib or TauCeti already have** (checked unless marked; S each):
   regularity of localizations and `IsDomain` of regular local rings; localizations of localizations; the discrete valuation ring of a
   valuation and its uniformizer (`MorelB4`); distinguished polynomials (`MorelCompletionB5`); square classes (`GWtilde`);
   homotopy equivalences as a class of maps and the sign lemmas (`ComplexDuality`, `FreePerfectComplexes`); the homotopy fibre
   (`FibreHomotopy`, the whole file); Kan complexes from fibrations; `essentiallySmall_homologicalComplex` (read).
6. **Things we have twice** (checked; S each): `polyFiltration` and `symSubring`; `smScheme` and `SmSite.toScheme`; `ptSpace` and
   `point`; `smFtGlobal` and `smFtFunctions`; `flip_flip`; `circleCube` and `cubeRep 1`; the great-circle homotopy; the four Nisnevich
   sheafifications, which are one functor in the coefficients.
7. **Superfluous hypotheses** (checked; S): two axioms of `SerreDatum`; the field `injective` of `HA`; two fields of
   `SymmetricConflation`; biproducts in `FormFunctor.mapSymm`. The linters report 24 declarations with unused arguments, 9 fields
   without a docstring and 2 bad simp lemmas.

## 3. The large repetitions

1. **Milnor K-theory as a quotient of Milnor–Witt K-theory.** Two properties pass along a surjective map of theories that commutes
   with the residues, as `B4.of_surjective` already does for (B4).
   - *Substitution* and *Lifts*: `MorelSymbolTheories` goes from 1,197 to 751 lines (built; M).
   - The exact sequence (HA): about 100 lines make `MilnorExactSequence` and most of `MilnorExactSequenceHA` unnecessary, about 500 lines
     (checked; M). The first file is still worth offering to TauCeti.
   - The unramified sheaf: `K^M_n` is an instance of `UnramifiedTheory` in about 20 lines, and its sections, presheaf and
     sheaf are the present `KM k n` **by `rfl`** (checked). So `KM` stays Morel's sheaf, unchanged, and about 1,000 lines of copies go
     (read; M).
2. **Independence of the flag (Morel, Lemma 1.13)**, `MorelFlag`. The present proof goes through permutations, matrices and
   `SL_n = E_n`. A direct induction needs only Morel's axiom (A4)(ii): choose a parameter transversal to both first divisors
   and swap twice. 252 lines fewer, three imports fewer (built; S). This is also the better mathematics.
3. **Specialization along a homomorphism to a field.** `restrict` depends only on `χ : A → K` with kernel `y`. One naturality theorem
   then gives `map_restrict_of_parameter` and `restrict_localization`, and probably three more (checked in part; M).
   Proving (A4) at a point from (B5) falls from 160 to 58 lines (checked; S). The generation lemma 2.28 in `MorelB4Generation` needs no
   substitution `s = 1/(t - a)`: 210 lines fewer (built).
4. **The topological spheres as one-point compactifications.** With `S^V = V ∪ {∞}` and `x ∧ y = (x, y)`, the smash product is strictly
   associative, commutative and equivariant for every group, the collapse of the cube is multiplicative, and the
   comparison with TauCeti's suspension is an equality (checked). Today these are homotopies, because our smash product is stereographic and
   TauCeti's cube map radial. About 1,500 lines become 300 to 400 (estimate; L). Open: fixed points, `S⁰`, and
   the port of `ComplexRealization`.
5. **The homotopy presheaves on the pointed fibrant replacement**, `MotivicHomotopy.lean:188`. Today they use the unpointed one, and the
   base points agree only up to a proved equality. With the pointed one, suspension, `η` and their naturality need no
   `eqToHom` (checked; M). Do this before any other work on the motivic part.

## 4. Better notions

1. **`𝔾ₘ` without sheafification** (checked; S). The forgetful functor from smooth `S`-schemes to all `S`-schemes is continuous for
   the Nisnevich topology (about 70 lines). So `𝔾ₘ` on the smooth site is the restriction of TauCeti's sheaf, with sections `Γ(U)ˣ`
   by `rfl`, over every base. This also settles the open point on `𝔾ₘ` in `TODO.md`. Two generated statements use `GmSheaf`.
2. **The grading of `K^MW` from its universal property**, as mathlib grades the tensor algebra: 60 lines instead of 170
   (checked; M). And `GW(F) ≅ K^MW_0(F)` as an isomorphism of rings, today only of groups (checked; S).
3. **Duality.** With `dual` and `cone` reducible for instances and the differential given in all degrees, the main constructions of
   `ComplexDuality` and `BottForm` need no `erw` (checked; M; the last lemmas of both files were not tried). A duality on a functor category in general replaces the 124 hand-made
   lines for `Arr P` by 40 (checked; M).
4. **Symmetric forms as a functor** `X ↦ {φ : X → DX symmetric}` with its category of elements. Today a form is a dependent pair,
   the source of the `HEq`s (read; M). `FormCategory` should contain its axioms; then each Grothendieck–Witt presheaf is one composite
   instead of its own file section (read; L).
5. **Spectra of an endofunctor.** Nothing in `SpectrumColimits` is motivic. The category, colimits, shift and free spectra compile for any
   `T : C ⥤ C` (checked; M). Neither library has this.
6. **One small-object argument** for a small family of maps with presentable sources; it gives both of ours (checked; S).
7. **One smooth site.** The schemes of finite type form a dense subsite; the equivalence of the sheaf categories takes 25 lines
   (checked; S). To state everything on that site is L and touches the generated statements.
8. **Discrete valuation rings instead of arbitrary valuations** as the index of a theory (guess; L). Today a valuation without an element of order
   one makes every class unramified. That is consistent but a reviewer would object, and it is the reason for the
   transport lemmas between residue fields. The cleanest form would be one functor on the category of fields and discrete
   valuation rings. `ResidueTheory` is also close to Feld's Milnor–Witt cycle modules without transfers; whoever redesigns this should
   compare the two first.

## 5. Long proofs

76 declarations have more than 50 lines. After §3 the longest that remain are `residue_mem_unramified_of_transversalModel` (540 lines,
`MorelCompletionB5`) and `exists_transversalModel` (337, `MorelTransversalModel`). Both split into general lemmas: approximation of
power series by polynomials, double residues on the affine line, unramified extensions of discrete valuation rings,
lifting into power series along a formally smooth algebra (the last is checked, the others read; M each). `B4At_of_gauss`, `affineLine_H2Equiv` and
`mwBoundary_eq_apply` come next.

## 6. What upstream will ask for

**For all files** (none has it yet): the copyright header, `module` with `public import`, folders by subject instead of one flat folder,
the namespace of the subject instead of `AtlasOfSpheres`, and docstrings without our milestones, dates and names (16 files).
This is best done file by file when a file goes upstream, except the folders: `Algebra/`, `MilnorWitt/`, `Morel/`,
`Motivic/`, `Hermitian/`, `Equivariant/`, `Realization/`.

**Where.** TauCeti forbids every `set_option` in library code, takes new mathematics only if it is on its roadmap, and wants one
topic for each pull request. General algebra and category theory can go to mathlib directly.

**Ready first** (no counterpart found by text search in the pinned versions; search again in the current ones):

| To | What | From |
|---|---|---|
| mathlib | continuity of the forgetful functor for smooth morphisms | new, §4.1 |
| mathlib | schemes of finite type are essentially small (a mathlib TODO; needs a TauCeti lemma first) | `SmFtSite` |
| mathlib | the small-object lemma; all colimits of groups; `Functor.const` is monoidal | `MotivicFibrant`, `MotivicHomotopy` |
| mathlib | a section of a local homeomorphism | `NisnevichHomotopy` |
| mathlib | localization of a surjection, with its kernel | `MorelDivisor` |
| mathlib | sequential spectra of an endofunctor | new, §4.5 |
| TauCeti | regular systems of parameters and étale coordinates | `MorelFlag`, `MorelEtaleCoordinates` |
| TauCeti | equality of normalized valuations; orders in extensions | `MorelLocalComplex`, `MilnorUnramified` |
| TauCeti | `π_n` of simplicial sets: commutativity, homotopy invariance, loops, connecting map | `KanPiComm`, `PathHomotopy`, `PointedLoops`, `KanFibration` |
| TauCeti | smash products of one-point compactifications | new, §3.4 |
| later | `MilnorWittK` with grading and residues, after §3.1 and §4.2 | `MilnorWitt*` |

TauCeti's simplicial circle lives in universe 0 because mathlib's `SSet.S1` does. Making both polymorphic removes our `PointedCircle.lean`.

## 7. Decisions for Konrad

1. **Go ahead with §2 and the *built* parts of §3?** Recommended: yes, as separate commits. No statement changes.
2. **Orientation of the unstable realization maps.** The unstable and the stable complex and `C₂` realization use different
   orientations of the cube; they differ by the sign `(-1)^((n+1)(n+2)/2)`, as `SphereSuspension.lean` says. One orientation would be
   better, but it changes the sign of atlas maps in some degrees. Recommended: yes, the stable one.
3. **`GW_1`.** For `n ≥ 2` the sheaf uses `π_n` of the Grothendieck–Witt space, for `n = 1` the next delooping. If 2 is not
   invertible, the two are not known to fit. The uniform definition needs an H-space structure (L). Recommended: leave it, keep the warning.
4. **`𝔾ₘ` as in §4.1** in the two generated statements. Recommended: yes; the statements become sharper.
5. **The redesign of §4.8.** Recommended: not now, only when the theories go upstream.

## 8. Suggested order

1. §2, in the order given.
2. §3.2 and §3.1, beginning with the parts that are built; then §3.3.
3. §4.1, then the remainder of §3.1 (the unramified sheaf).
4. §3.5, then §4.5 and §4.6.
5. §4.2 and §4.3.
6. §3.4, on a branch of its own.
7. Upstream, from the table in §6, beginning with small lemmas to mathlib.

The seven detailed reports, the compiled test files and the two patches (they apply to `main` of 2026-12-16) are local and not in git.
