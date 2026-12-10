# Missing Lean lemmas that would unlock known proofs (parked)

> **Note, 2026-12-10. Nothing here is decided.** Konrad asked for this list to be kept ("we will get back to
> this"). It came out of a read-only survey of Lean formalization efforts on spheres and homotopy groups
> (outside mathlib and TauCeti) and of the non-Lean ones. He declined a TauCeti-style roadmap for now. Nothing
> below is compiled, nothing is in `lean/`, nothing is in `data/atlas.yaml`; the options at the end
> (where it should live) are his to pick.
>
> What the survey found, in short: of the Lean 4 projects on mathlib or TauCeti that touch spheres, none read
> offered code the atlas lacks beyond TauCeti. `FormalFrontier/sphere-topology` (Apache-2.0, mathlib `83abb3e`,
> last commit 2026-11-04; six files read, no `sorry`/`axiom` in the text received, not built) has the sphere
> pinch/fold bridge to `GenLoop.transAt` (`pinchFold_eq_sphereHomeomorph_transAt`) as the one piece that could
> matter for the C₂ files. Non-Lean: Isabelle `HOL-Homology/Brouwer_Degree.thy` (classical, excision-based, no
> licence header) and the cubical `Pi4S3` (Brunerie's route; HIT bookkeeping around classical content) are the two
> with a transferable plan.

> **Correction, 2026-12-10 (later the same day).** Checked by grep in the atlas's own TauCeti checkout
> (`lean/.lake/packages/TauCeti`, commit of 2026-12-06) and in the PaperLib catalog. Several items below are
> NOT missing:
> - L1 functoriality: `HomotopyGroup.map` exists (used in 132 TauCeti files; `Topology/Homotopy/HomotopyGroup/Map.lean`).
> - L3 suspension homomorphism for general based spaces: `Topology/Homotopy/HomotopyGroup/Suspension.lean`
>   (`GenLoop.suspension`, `suspension_map`, naturality).
> - L2 connectivity: `HomotopyGroup/ConnectedMap/` exists (not read).
> - relative homotopy groups: `RelHomotopyGroup` (29 TauCeti files); Puppe sequence for reduced mapping cones
>   (`Topology/Homotopy/ReducedMappingCone/Puppe.lean`); homotopy pullbacks; absolute Hurewicz for spheres.
> - G3 degree package: PaperLib `Sphere/Degree.lean` (`ContinuousMap.sphereDegree`: comp, homotopy invariance,
>   reflection = -1; read in full, no `sorry`/axiom in the text; built on TauCeti's reduced singular homology of
>   spheres), `HopfClassification.lean` (`homotopic_iff_sphereDegree_eq`). Not in TauCeti (no `sphereDegree`).
> - Whitehead product: PaperLib `HomotopyGroup.whiteheadProduct` (catalog only, source unread); not in TauCeti.
> - Excision / Mayer-Vietoris for singular homology: PaperLib `TopPair.isIso_singularHomologyMap_of_isExcisive`
>   (catalog only); TauCeti has only a private collar lemma.
> Still not found anywhere: Blakers-Massey, Freudenthal for general spaces, the long exact sequence of
> homotopy groups of a fibration as a named theorem, Hopf invariant of [iota2, iota2].
> What is left of the list below is therefore L4, L5, L6 (only if PaperLib's is not reused), L7, L8.

Status: NOT compiled, NOT in the repo. Sketches in the atlas's style (`SpherePi`, `HomotopyGroup`,
`Metric.sphere`), every body `sorry`. Names of mathlib/TauCeti declarations are from the atlas notes,
not re-verified against the pin. "Known proof" = a published proof that exists, in Lean-independent form.

Existing in the atlas already (stubs with `sorry`): `freudenthal_iso`, `freudenthal_edge` (Maps.lean:34-52),
for spheres only. The general lemmas below are what those two sorries (and others) wait for.

## Goal G1  Freudenthal on spheres  (closes freudenthal_iso / freudenthal_edge; then stable stems from unstable cells)
Known proofs: Blakers-Massey (Hatcher 4.23), or James + Serre/Hurewicz (TauCeti has James, Hurewicz).
Check first whether TauCeti's James reduced product + Hurewicz-mod-C gives Freudenthal for spheres without B-M.

L1 functoriality of homotopy groups (mathlib lacks it, atlas note on `mathlib_homotopy_group`):
```lean
noncomputable def HomotopyGroup.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} (N : Type*) [DecidableEq N] (f : C(X, Y)) :
    HomotopyGroup N X x → HomotopyGroup N Y (f x)
-- + map_id, map_comp, map_mul (N nonempty), homotopic maps give the same map
```
L2 connectivity of based spaces, by homotopy groups:
```lean
def IsConnectedTo (n : ℕ) (X : Type*) [TopologicalSpace X] (x : X) : Prop :=
  PathConnectedSpace X ∧ ∀ i, 1 ≤ i → i ≤ n → Subsingleton (HomotopyGroup (Fin i) X x)
```
L3 suspension homomorphism for arbitrary based spaces (TauCeti has it for spheres only):
```lean
noncomputable def HomotopyGroup.suspension (X) [..] (x : X) (i : ℕ) [NeZero i] :
    HomotopyGroup (Fin i) X x →* HomotopyGroup (Fin (i+1)) (Suspension X) (north)
```
L4 Freudenthal, general: X is n-connected (n ≥ 1) => suspension is bijective for i < 2n+1, surjective i = 2n+1.
```lean
theorem freudenthal {X} [..] (hX : IsConnectedTo n X x) (hn : 1 ≤ n) (i) (hi : i < 2*n+1) :
    Function.Bijective (HomotopyGroup.suspension X x i)
```
L5 Blakers-Massey (needed for L4 if no James route). Cheapest formulation avoids relative homotopy groups
(mathlib has none): pushout-square form. Needs homotopy pushout/homotopy fibre in TopCat: sub-lemma L5a
(homotopy fibre, comparison map) is itself missing. Do L5 last.

## Goal G2  pi_4(S^3) = Z/2  (Brunerie route, cubical Pi4S3 Route A; classical content only)
L6 Whitehead product (mathlib file TODO lists "Whitehead bracket"):
```lean
noncomputable def whiteheadProduct {X} [..] {x : X} {p q : ℕ} [NeZero p] [NeZero q] :
    HomotopyGroup (Fin p) X x → HomotopyGroup (Fin q) X x → HomotopyGroup (Fin (p+q-1)) X x
-- lemmas: well defined; bilinear (p,q ≥ 2); graded commutative; naturality in X;
-- vanishes on suspensions (needs L3)
```
L7 Hopf invariant homomorphism and its value (TauCeti has James-Hopf, Adams-Atiyah; check the exact name):
```lean
theorem hopfInvariant_whitehead_iota_two :
    hopfInvariant (whiteheadProduct (ι 2) (ι 2) : SpherePi 2 3) = 2   -- [iota_2, iota_2] = 2 eta
```
L8 the cokernel step (needs L1, L6, L7, LES of the Hopf fibration or of a pair):
```lean
theorem spherePi_three_four : Nonempty (Additive (SpherePi 3 4) ≃+ ZMod 2)
```
Then `serre_stem_1` ... follows with L4 (stem 1 = pi_{n+1}(S^n), n >= 3).
Not portable: cubical routes B and C (refl-normalisation through K(Z,2)).

## Goal G3  Brouwer degree package for S^n  (restate Isabelle HOL-Homology/Brouwer_Degree.thy)
Needs: H~_n(S^n) = Z in mathlib terms for all n (sphere-topology has n = 1, 2 only; TauCeti uses it internally).
```lean
theorem reducedSingularHomology_sphere (n) : Nonempty (TopCat.reducedSingularHomology (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) n ≅ ModuleCat.of ℤ ℤ)
def sphereDegree (n) (f : C(sphere .. 1, sphere .. 1)) : ℤ
-- degree_comp, degree_homotopic, degree_id, degree_reflection = -1, degree_const = 0
```
Excision is NOT needed if H~_n(S^n) comes from Mayer-Vietoris (sphere-topology route) or from TauCeti.

## Tracked elsewhere, do not duplicate
- Excision for singular homology: Riou, github.com/joelriou/excision (in progress, last push 2026-12-01).
- LES of a Kan/Serre fibration: Riou topcat-model-category; mathlib PR 42435 (homotopy groups of Kan complexes).
- Freudenthal/EHP/Toda brackets/Hopf invariant one: TauCetiRoadmap HomotopySpheres (no layer complete, 2026-12-05).

## Lemmas below the goals (small, each unlocks several)
- S^p * S^q = S^{p+q+1} (join) and S^3 = S^1 * S^1; atlas has the smash version `S^V ∧ S^W ≅ S^{V⊕W}` (RepSphereSmash.lean).
- suspension of an n-connected space is (n+1)-connected (L2 + L3).
- relative homotopy groups pi_n(X, A) and the LES of a pair (absent from mathlib).
- homotopy fibre and its LES (absent; Riou has the Kan version).
- pi_n(S^n) generator is the identity class, and degree = action on it (links G3 to TauCeti's pi_n(S^n) = Z).

## Where to record (needs Konrad)
Schema has no home for a "wanted lemma": `efforts.kind` is only formalization|tool; `entry.lean.status` stubs
come from atlas entries/rules. Options: (a) new `efforts` entries with status `announced` and a `wanted:` field;
(b) a `research/lean-wanted-lemmas.md` note plus a `lean/AtlasOfSpheres/Wanted.lean` of sorry-statements,
outside the generator; (c) a new collection `lean_goals` in the schema (a SPEC decision).

## Policy (Konrad, 2026-12-10): write against TauCeti, learn from PaperLib, don't vendor

Statements and definitions of the atlas are written by us in `AtlasOfSpheres.*`, on mathlib and TauCeti. PaperLib
(google-deepmind/formal-papers, Apache-2.0, machine-generated, agent-reviewed) is a source to read, not to copy:
a vendored copy declares in global namespaces (`ContinuousMap`, `TopCat.Hom`, `TauCeti`) and would clash when
TauCeti, and later mathlib, upstream the same names; our own definitions in the atlas namespace become an `abbrev`
or are deleted at that point (the way `SpherePi` and `StableStem` already wrap upstream). Write a lemma only when a
proof of an atlas item needs it. A prepared copy of three PaperLib files exists as reference only, outside the
repository (notes folder of the 2026-12-10 survey session, `paperlib-degree-patch/`); it is not to be applied.

PaperLib files to read per lemma, all at commit `91adefe6461210c45db016e24d90cbff62062886`, under
`PaperLib/AlgebraicTopology/` unless marked. "Opened" = the Lean source was read; "catalog" = known only from the
third-party catalog (github.com/JosiahPark/paper-lib-entire-catalog), path taken from the module name, not opened.

| Lemma | Read | Status |
|---|---|---|
| degree `sphereDegree`: definition, comp, homotopy invariance, reflection = -1, antipodal | `Sphere/Degree.lean` | opened, whole; no `sorry`/axiom in the text. Built on TauCeti's `reducedSingularHomologyFunctor` and the sphere isomorphism |
| self-maps of Sⁿ up to homotopy ≃ ℤ | `Sphere/HopfClassification.lean` (+ `Topology/Circle/Bruschlinsky.lean`) | opened, whole |
| Whitehead product, vanishing on H-spaces | `Homotopy/WhiteheadProduct.lean` | catalog only (34 theorems, 13 definitions); read first |
| excision, Mayer-Vietoris for singular homology | `SingularHomology/EilenbergSteenrod.lean` (`TopPair.isIso_singularHomologyMap_of_isExcisive`), `Singular/ExcisiveMayerVietoris.lean` | catalog only |
| Puppe sequence in homology of a mapping cone | `SingularHomology/PuppeSequence.lean` | catalog only |
| relative Hurewicz (simply connected subspace) | `Homotopy/RelativeHurewicz/Theorem.lean` | catalog only |
| homotopy pushout, mapping cone ≃ suspension (for L5a) | `Topology/Homotopy/CofiberGluing.lean`, `HomotopyLimit.lean` (under `PaperLib/Topology/`) | catalog only |
| Sᵖ∗Sᵠ ≅ Sᵖ⁺ᵠ⁺¹ (join), for S³ = S¹∗S¹ | `Topology/CWComplex/JoinSphere.lean` (`Metric.sphereJoinHomeomorph`) | catalog only |
| Hopf maps: complex, quaternionic, octonionic | `Sphere/DivisionHopf.lean`; π₃(S²), π₄(S⁴), π_{k+1}(S⁴) ≃ π_k(S³) in `Sphere/HopfHomotopy.lean` | opened (`DivisionHopf` first 53%, `HopfHomotopy` whole). TauCeti's pin already has `hopfHomotopyGroupMulEquiv`, `hopfBoundary`, `sphereMapOfDegree`; `classicalHopfMap` is not in the pin |
| Hopf-degree obstruction | `Sphere/HopfDegreeObstruction.lean` | catalog only; **rests on a megatheorem** (a Lean axiom): do not mirror its statement as proved |
| stable homotopy groups of a spectrum (already referenced by the atlas) | `Spectra/StableHomotopyGroup.lean` | read in the 2026-12-06 comparison |
| Steenrod squares, Adem relations (later, Adams-type entries) | `SteenrodAlgebra/Defs.lean`, `AdemExtension/*.lean` | catalog only; Defs flagged "2 formalization caveats" |

Not in PaperLib, nor in TauCeti at the pin, as far as read: Blakers-Massey, Freudenthal for general spaces, the long
exact sequence of homotopy groups of a fibration as one theorem, the Hopf invariant of [ι₂, ι₂]. These stay on the list above.
