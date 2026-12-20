import AtlasOfSpheres.Theory.Foundations.CubeSubdivision
import TauCeti.Topology.Homotopy.Lifting.OpenBox
import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction

/-!
# Squares that are cartesian up to a degree, and gluing them over an open cover

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

A commutative square from `f' : X' → Y'` to `f : X → Y` is *cartesian up to degree `n`*
(`IsCartesianUpTo`) if it has Hatcher's lifting property for cubes of the dimensions `1, …, n`. The
main result is Hatcher's Proposition 4K.1 for `p : X → Y` and `Y = U ∪ V` with `U`, `V` open: if the
two squares from the part of `p` over `U ∩ V` to the parts over `U` and over `V` are cartesian up to
degree `n`, then so are the squares from the parts over `U` and over `V` to `p`.

## Why this statement

It is the gluing step for a map of homotopy pushouts. A map of spans, from `X₀ ← X₀₁ → X₁` to `Y₀ ←
Y₀₁ → Y₁`, induces a map `p` of double mapping cylinders. These are covered by the two open sets
where the cylinder coordinate is `< 2/3` and `> 1/3`; the cover of the source is the preimage of the
cover of the target, and the parts of `p` over `U`, `V`, `U ∩ V` are equivalent to the given maps
`X₀ → Y₀`, `X₁ → Y₁`, `X₀₁ → Y₀₁`. So if the two squares of the map of spans are cartesian up to
degree `n`, then so is the square from `X₀ → Y₀` to `p`; if moreover `p` is a weak equivalence, then
`X₀ → Y₀` is highly connected. This is how Rezk proves the theorems of Freudenthal and of Blakers
and Massey (his diagrams (2.2) and (3.3), glued by his Lemma 1.16).

The hypothesis is on the inclusions `U ∩ V ⊆ U` and `U ∩ V ⊆ V`. It cannot be replaced by a
condition on the parts over `U`, `V` and `U ∩ V` of a given square over `Y' → Y`, one part at a
time. For `Y = [0, 1]`, `U = Y ∖ {1/2}`, `V = (1/4, 3/4)`, `Y' = {0, 1}` and `X = X' = {0}`, each of
the three parts is homotopy cartesian. The whole square is not: over `1 ∈ Y'` the homotopy fibre of
`X' → Y'` is empty and that of `X → Y` is not.

## Degrees, components, base points

Dimension `i` of the cube concerns `π_i` of the pair, that is `π_{i-1}` of the homotopy fibres. So
"cartesian up to degree `n`" should be read as: the maps of homotopy fibres are bijective on `π_j`
for `j < n - 1` and onto for `j = n - 1`. The cube of dimension `1` gives `π_0`
(`IsCartesianUpTo.exists_joinedIn`), including the case of empty fibres. There is no condition in
dimension `0`, on the components of `Y` that do not meet `Y'`, and none is needed. The condition is
on all cubes, so it covers all base points. The equivalence with the statement on homotopy fibres is
not proved here.

## The proof

A point of `MappingPathSpace p` is a point of `X` and a path in `Y`, and `pathsIn p W` is the set of
those whose path stays in `W`. So a lift of a cube to `MappingPathSpace p` is a homotopy to a map
that lifts to `X`.
* `exists_lift_pathsIn`: relative lifting inside `W`, from the fibration of endpoints over `W`.
* `exists_lift_cell`: one small cube, in `U` or in `V`.
* `exists_lift_of_cover`: subdivision, and induction over the cells. The invariant is Hatcher's (∗):
  over a cell that goes to `U`, or to `V`, the paths stay there.
* `relLift_of_cover`: the invariant holds at the start if the prescribed paths are constant. The
  general case follows by homotopy extension before, and relative homotopy lifting after.

## References

* A. Hatcher, *Algebraic Topology*, Section 4.K, Proposition 4K.1.
* C. Rezk, *Proof of the Blakers–Massey theorem*, 2015.
-/

open Set Topology unitInterval TauCeti

namespace AtlasOfSpheres

universe u v u' v'

section PathsIn

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X, Y))

/-- The points of the mapping-path space of `p : X → Y` whose path stays in `W ⊆ Y`. This is the
mapping-path space of the restriction `p⁻¹(W) → W`. -/
def pathsIn (W : Set Y) : Set (MappingPathSpace p) := {w | ∀ t, w.1.2 t ∈ W}

variable {p} {W W' : Set Y}

/-- A point lies in `pathsIn p W` if its path stays in `W`. -/
theorem mem_pathsIn {w : MappingPathSpace p} : w ∈ pathsIn p W ↔ ∀ t, w.1.2 t ∈ W := Iff.rfl

/-- `pathsIn p W` is monotone in `W`. -/
theorem pathsIn_mono (h : W ⊆ W') : pathsIn p W ⊆ pathsIn p W' := fun _ hw t ↦ h (hw t)

/-- `pathsIn p` takes intersections to intersections. -/
theorem mem_pathsIn_inter {w : MappingPathSpace p} :
    w ∈ pathsIn p (W ∩ W') ↔ w ∈ pathsIn p W ∧ w ∈ pathsIn p W' :=
  forall_and

/-- Every path stays in the whole space. -/
theorem mem_pathsIn_univ (w : MappingPathSpace p) : w ∈ pathsIn p univ := fun _ ↦ mem_univ _

/-- Restrict the target of a point of the mapping-path space whose path stays in `W`. -/
def pathsInRestrict (W : Set Y) :
    C(pathsIn p W, MappingPathSpace (p.restrictPreimage W)) where
  toFun w := ⟨(⟨w.1.1.1, by
      have h := w.2 0
      rw [w.1.2] at h
      exact h⟩,
    ⟨fun t ↦ ⟨w.1.1.2 t, w.2 t⟩, by fun_prop⟩), Subtype.ext w.1.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (by fun_prop) ?_) _
    refine ContinuousMap.continuous_of_continuous_uncurry _ (Continuous.subtype_mk ?_ _)
    exact (continuous_fst.subtypeVal.subtypeVal.snd).eval continuous_snd

/-- Forget that the path stays in `W`. -/
def pathsInInclusion (p : C(X, Y)) (W : Set Y) :
    C(MappingPathSpace (p.restrictPreimage W), MappingPathSpace p) :=
  MappingPathSpace.map (ContinuousMap.subtypeVal _) (ContinuousMap.subtypeVal _) rfl

/-- The inclusion takes values in the paths that stay in `W`. -/
theorem pathsInInclusion_mem (w : MappingPathSpace (p.restrictPreimage W)) :
    pathsInInclusion p W w ∈ pathsIn p W := fun t ↦ (w.1.2 t).2

/-- Restricting and then including is the identity. -/
theorem pathsInInclusion_restrict (w : pathsIn p W) :
    pathsInInclusion p W (pathsInRestrict W w) = w.1 := rfl

/-- **Relative lifting to mapping-path spaces, inside `W`.** A cube in `W` lifts to points of the
mapping-path space whose paths stay in `W`, with a prescribed lift on the bottom and the sides. -/
theorem exists_lift_pathsIn {N : Type} [Finite N] (φ : C(I × (N → I), Y)) (hφ : ∀ x, φ x ∈ W)
    {ψ : I × (N → I) → MappingPathSpace p} (hψ : ContinuousOn ψ (openBox N))
    (hψφ : ∀ x ∈ openBox N, MappingPathSpace.endpoint p (ψ x) = φ x)
    (hψW : ∀ x ∈ openBox N, ψ x ∈ pathsIn p W) :
    ∃ Ψ : C(I × (N → I), MappingPathSpace p), (∀ x, MappingPathSpace.endpoint p (Ψ x) = φ x) ∧
      (∀ x ∈ openBox N, Ψ x = ψ x) ∧ ∀ x, Ψ x ∈ pathsIn p W := by
  have hlift := (MappingPathSpace.isHurewiczFibration_endpoint.{0}
    (p.restrictPreimage W)).hasHomotopyLiftingProperty (Unit × (I × (N → I)))
  let ψ' : C(openBox N, pathsIn p W) :=
    ⟨fun x ↦ ⟨ψ x, hψW x x.2⟩, (continuousOn_iff_continuous_domRestrict.1 hψ).subtype_mk _⟩
  let f : C({y : Unit × (I × (N → I)) | y.2 ∈ openBox N},
      MappingPathSpace (p.restrictPreimage W)) :=
    ((pathsInRestrict W).comp ψ').comp ⟨fun y ↦ ⟨y.1.2, y.2⟩, by fun_prop⟩
  let H : C(Unit × (I × (N → I)), W) := ⟨fun y ↦ ⟨φ y.2, hφ _⟩, by fun_prop⟩
  obtain ⟨G, hG, hGf⟩ := hlift.exists_lift_openBox f H fun y ↦ Subtype.ext (hψφ _ y.2)
  refine ⟨(pathsInInclusion p W).comp (G.comp ⟨fun x ↦ ((), x), by fun_prop⟩), fun x ↦ ?_,
    fun x hx ↦ ?_, fun x ↦ pathsInInclusion_mem _⟩
  · exact congrArg Subtype.val (congrFun hG ((), x))
  · exact congrArg (pathsInInclusion p W) (hGf ⟨((), x), hx⟩)

end PathsIn

section Square

variable {X : Type u} {Y : Type v} {X' : Type u'} {Y' : Type v'} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']

/-- **Cartesian up to degree `n`.** Let `b ∘ f' = f ∘ a` be a commutative square, with `f' : X' →
Y'` on the left and `f : X → Y` on the right. A point of `MappingPathSpace f` is a point of `X` with
a path in `Y` from its image to the endpoint of the path.

The condition, for all cubes `I × I^i` of dimension `i + 1` with `1 ≤ i + 1 ≤ n`: given
* a map `φ` of the cube to `Y` whose restriction to the top face `{1} × I^i` comes from a map `φ'`
  to `Y'`,
* a lift `ψ` of `φ` to `MappingPathSpace f` on all the other faces (`openBox`),
* a lift `ψ'` of `φ'` to `MappingPathSpace f'` on the boundary of the top face, compatible with `ψ`,

there are extensions `Ψ` of `ψ` to the cube and `Ψ'` of `ψ'` to the top face, again lifts of `φ` and
`φ'` and compatible. No base points are chosen, and no fibre is assumed to be nonempty.

This is condition (ii) in the proof of Hatcher's Proposition 4K.1 for the pairs `(X, X')` and `(Y,
Y')`, with `X → Y` and `X' → Y'` replaced by path spaces and not by inclusions into mapping
cylinders. It is meant to say that for all `y'` in `Y'` the map from the homotopy fibre of `f'` over
`y'` to that of `f` over `b y'` is `(n - 1)`-connected, in the sense of `IsNConnected` (onto on
`π_j` for `j ≤ n - 1`, injective for `j < n - 1`). For `n = 0` the condition is empty. -/
def IsCartesianUpTo {f' : C(X', Y')} {f : C(X, Y)} {a : C(X', X)} {b : C(Y', Y)}
    (h : b.comp f' = f.comp a) (n : ℕ) : Prop :=
  ∀ i < n, ∀ (φ : C(I × (Fin i → I), Y)) (φ' : C(Fin i → I, Y'))
    (ψ : C(openBox (Fin i), MappingPathSpace f))
    (ψ' : C(Cube.boundary (Fin i), MappingPathSpace f')),
    (∀ z, φ (1, z) = b (φ' z)) →
    (∀ x, MappingPathSpace.endpoint f (ψ x) = φ x) →
    (∀ z, MappingPathSpace.endpoint f' (ψ' z) = φ' z) →
    (∀ z : Cube.boundary (Fin i),
      ψ ⟨(1, z), mem_cylinderExtensionDomain_of_mem z.2⟩ = MappingPathSpace.map a b h (ψ' z)) →
    ∃ (Ψ : C(I × (Fin i → I), MappingPathSpace f)) (Ψ' : C(Fin i → I, MappingPathSpace f')),
      (∀ x, MappingPathSpace.endpoint f (Ψ x) = φ x) ∧
      (∀ z, MappingPathSpace.endpoint f' (Ψ' z) = φ' z) ∧
      (∀ x : openBox (Fin i), Ψ x = ψ x) ∧ (∀ z : Cube.boundary (Fin i), Ψ' z = ψ' z) ∧
      ∀ z, Ψ (1, z) = MappingPathSpace.map a b h (Ψ' z)

/-- A square cartesian up to degree `n` is cartesian up to every degree `m ≤ n`. -/
theorem IsCartesianUpTo.mono {f' : C(X', Y')} {f : C(X, Y)} {a : C(X', X)} {b : C(Y', Y)}
    {h : b.comp f' = f.comp a} {m n : ℕ} (H : IsCartesianUpTo h n) (hmn : m ≤ n) :
    IsCartesianUpTo h m :=
  fun i hi ↦ H i (hi.trans_le hmn)

/-- The identity square is cartesian up to every degree. -/
theorem IsCartesianUpTo.refl (f : C(X, Y)) (n : ℕ) :
    IsCartesianUpTo (f' := f) (f := f) (a := .id X) (b := .id Y) rfl n := by
  classical
  intro i _ φ φ' ψ ψ' hφ hψφ _ hψψ'
  have hid (w : MappingPathSpace f) : MappingPathSpace.map (.id X) (.id Y) rfl w = w := rfl
  let ψ₀ : I × (Fin i → I) → MappingPathSpace f := fun x ↦
    if hx : x ∈ openBox (Fin i) then ψ ⟨x, hx⟩ else ψ ⟨(0, x.2), zero_mem_cylinderExtensionDomain _⟩
  have hψ₀ {x} (hx : x ∈ openBox (Fin i)) : ψ₀ x = ψ ⟨x, hx⟩ := dite_eq_left hx
  obtain ⟨Ψ, h₁, h₂, -⟩ := exists_lift_pathsIn (W := univ) (ψ := ψ₀) φ (fun _ ↦ mem_univ _)
    (continuousOn_iff_continuous_domRestrict.2 (ψ.continuous.congr fun x ↦ (hψ₀ x.2).symm))
    (fun x hx ↦ hψ₀ hx ▸ hψφ ⟨x, hx⟩) fun _ _ ↦ mem_pathsIn_univ _
  refine ⟨Ψ, Ψ.comp ⟨fun z ↦ (1, z), by fun_prop⟩, h₁, fun z ↦ (h₁ _).trans (hφ z),
    fun x ↦ (h₂ x x.2).trans (hψ₀ x.2), fun z ↦ ?_, fun z ↦ rfl⟩
  exact ((h₂ _ (mem_cylinderExtensionDomain_of_mem z.2)).trans (hψ₀ _)).trans
    ((hψψ' z).trans (hid _))

/-- **Degree `0` of the comparison of homotopy fibres.** In a square that is cartesian up to degree
`1`, each point of the homotopy fibre of `f` over `b y'` is joined, inside this fibre, to the image
of a point of the homotopy fibre of `f'` over `y'`. In particular the second fibre is nonempty if
the first one is. -/
theorem IsCartesianUpTo.exists_joinedIn {f' : C(X', Y')} {f : C(X, Y)} {a : C(X', X)}
    {b : C(Y', Y)} {h : b.comp f' = f.comp a} (H : IsCartesianUpTo h 1) (y' : Y')
    (w : MappingPathSpace f) (hw : MappingPathSpace.endpoint f w = b y') :
    ∃ w' : MappingPathSpace f', MappingPathSpace.endpoint f' w' = y' ∧
      JoinedIn {v | MappingPathSpace.endpoint f v = b y'} w (MappingPathSpace.map a b h w') := by
  have hempty (z : Cube.boundary (Fin 0)) : False := z.2.elim fun i _ ↦ i.elim0
  obtain ⟨Ψ, Ψ', h₁, h₂, h₃, -, h₅⟩ := H 0 one_pos (.const _ (b y')) (.const _ y') (.const _ w)
    ⟨fun z ↦ (hempty z).elim, continuous_of_const fun z ↦ (hempty z).elim⟩ (fun _ ↦ rfl)
    (fun _ ↦ hw) (fun z ↦ (hempty z).elim) fun z ↦ (hempty z).elim
  let o : Fin 0 → I := Fin.elim0
  exact ⟨Ψ' o, h₂ o, ⟨⟨fun t ↦ Ψ (t, o), by fun_prop⟩,
    h₃ ⟨(0, o), zero_mem_cylinderExtensionDomain o⟩, h₅ o⟩, fun t ↦ h₁ (t, o)⟩

end Square

section RelLift

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X, Y))

/-- The lifting condition of `IsCartesianUpTo` in one dimension, for the part of `p` over `S ⊆ T`,
written inside the mapping-path space of `p`. -/
def RelLift (S T : Set Y) (N : Type) : Prop :=
  ∀ φ : C(I × (N → I), Y), (∀ x, φ x ∈ T) → (∀ z, φ (1, z) ∈ S) →
    ∀ ψ : I × (N → I) → MappingPathSpace p, ContinuousOn ψ (openBox N) →
      (∀ x ∈ openBox N, MappingPathSpace.endpoint p (ψ x) = φ x) →
      (∀ x ∈ openBox N, ψ x ∈ pathsIn p T) →
      (∀ z ∈ Cube.boundary N, ψ (1, z) ∈ pathsIn p S) →
      ∃ Ψ : C(I × (N → I), MappingPathSpace p), (∀ x, MappingPathSpace.endpoint p (Ψ x) = φ x) ∧
        (∀ x ∈ openBox N, Ψ x = ψ x) ∧ (∀ x, Ψ x ∈ pathsIn p T) ∧ ∀ z, Ψ (1, z) ∈ pathsIn p S

variable {p} {S T : Set Y}

/-- Reindexing the directions of a cube preserves its bottom and sides. -/
theorem reindex_mem_openBox {N M : Type} (e : N ≃ M) {x : I × (M → I)} :
    (x.1, x.2 ∘ e) ∈ openBox N ↔ x ∈ openBox M := by
  simp only [openBox, mem_cylinderExtensionDomain_iff, Cube.boundary, mem_ofPred_eq,
    Function.comp_apply]
  exact or_congr_right (e.exists_congr_left.trans (by simp))

/-- The condition depends only on the number of directions. -/
theorem RelLift.reindex {N M : Type} (e : N ≃ M) (H : RelLift p S T N) : RelLift p S T M := by
  intro φ hT hS ψ hψ hψφ hψT hψS
  have hmem {x : I × (N → I)} : (x.1, x.2 ∘ e.symm) ∈ openBox M ↔ x ∈ openBox N :=
    reindex_mem_openBox e.symm
  obtain ⟨Ψ, h₁, h₂, h₃, h₄⟩ := H (φ.comp ⟨fun x ↦ (x.1, x.2 ∘ e.symm), by fun_prop⟩)
    (fun x ↦ hT _) (fun z ↦ hS _) (fun x ↦ ψ (x.1, x.2 ∘ e.symm))
    (hψ.comp (Continuous.continuousOn (by fun_prop)) fun x hx ↦ hmem.2 hx)
    (fun x hx ↦ hψφ _ (hmem.2 hx)) (fun x hx ↦ hψT _ (hmem.2 hx)) (fun z ⟨i, hi⟩ ↦
      hψS _ ⟨e i, by simpa using hi⟩)
  have hid (x : I × (M → I)) : (x.1, (x.2 ∘ e) ∘ e.symm) = x := by
    ext <;> simp
  refine ⟨Ψ.comp ⟨fun x ↦ (x.1, x.2 ∘ e), by fun_prop⟩, fun x ↦ (h₁ _).trans ?_,
    fun x hx ↦ (h₂ _ ((reindex_mem_openBox e).2 hx)).trans ?_, fun x ↦ h₃ _, fun z ↦ h₄ _⟩
  · exact congrArg φ (hid x)
  · exact congrArg ψ (hid x)

/-- The general condition, for the part of `p` over `S ⊆ T`, gives the one inside the mapping-path
space of `p`. -/
theorem IsCartesianUpTo.relLift {n : ℕ} (hST : S ⊆ T)
    (H : IsCartesianUpTo (f' := p.restrictPreimage S) (f := p.restrictPreimage T)
      (a := ContinuousMap.inclusion (preimage_mono hST)) (b := ContinuousMap.inclusion hST) rfl n)
    {N : Type} [Finite N] (hN : Nat.card N < n) : RelLift p S T N := by
  refine RelLift.reindex (Finite.equivFin N).symm ?_
  intro φ hT hS ψ hψ hψφ hψT hψS
  have hb {z : Fin (Nat.card N) → I} (hz : z ∈ Cube.boundary _) :
      ((1 : I), z) ∈ openBox (Fin (Nat.card N)) := mem_cylinderExtensionDomain_of_mem hz
  have hψc := continuousOn_iff_continuous_domRestrict.1 hψ
  have hψc' : Continuous fun z : Cube.boundary (Fin (Nat.card N)) ↦ ψ (1, z) :=
    hψ.comp_continuous (by fun_prop) fun z ↦ hb z.2
  obtain ⟨Ψ, Ψ', h₁, h₂, h₃, h₄, h₅⟩ := H _ hN ⟨fun x ↦ ⟨φ x, hT x⟩, by fun_prop⟩
    ⟨fun z ↦ ⟨φ (1, z), hS z⟩, by fun_prop⟩
    ((pathsInRestrict T).comp ⟨fun x ↦ ⟨ψ x, hψT x x.2⟩, hψc.subtype_mk _⟩)
    ((pathsInRestrict S).comp ⟨fun z ↦ ⟨ψ (1, z), hψS z z.2⟩, hψc'.subtype_mk _⟩)
    (fun z ↦ rfl) (fun x ↦ Subtype.ext (hψφ x x.2)) (fun z ↦ Subtype.ext (hψφ _ (hb z.2)))
    (fun z ↦ rfl)
  refine ⟨(pathsInInclusion p T).comp Ψ, fun x ↦ congrArg Subtype.val (h₁ x), fun x hx ↦ ?_,
    fun x ↦ pathsInInclusion_mem _, fun z t ↦ ?_⟩
  · exact congrArg (pathsInInclusion p T) (h₃ ⟨x, hx⟩)
  · have : pathsInInclusion p T (Ψ (1, z)) = pathsInInclusion p S (Ψ' z) :=
      congrArg (pathsInInclusion p T) (h₅ z)
    exact this ▸ pathsInInclusion_mem (Ψ' z) t

/-- The condition inside the mapping-path space of `p`, for `S ⊆ Y`, gives the general one. -/
theorem IsCartesianUpTo.of_relLift {n : ℕ} (H : ∀ i < n, RelLift p S univ (Fin i)) :
    IsCartesianUpTo (f' := p.restrictPreimage S) (f := p)
      (a := ContinuousMap.subtypeVal _) (b := ContinuousMap.subtypeVal _) rfl n := by
  classical
  intro i hi φ φ' ψ ψ' hφ hψφ hψφ' hψψ'
  let ψ₀ : I × (Fin i → I) → MappingPathSpace p := fun x ↦
    if hx : x ∈ openBox (Fin i) then ψ ⟨x, hx⟩ else ψ ⟨(0, x.2), zero_mem_cylinderExtensionDomain _⟩
  have hψ₀ {x} (hx : x ∈ openBox (Fin i)) : ψ₀ x = ψ ⟨x, hx⟩ := dite_eq_left hx
  obtain ⟨Ψ, h₁, h₂, -, h₄⟩ := H i hi φ (fun _ ↦ mem_univ _) (fun z ↦ hφ z ▸ (φ' z).2) ψ₀
    (continuousOn_iff_continuous_domRestrict.2 (ψ.continuous.congr fun x ↦ (hψ₀ x.2).symm))
    (fun x hx ↦ hψ₀ hx ▸ hψφ ⟨x, hx⟩) (fun _ _ ↦ mem_pathsIn_univ _) (fun z hz ↦ by
      rw [hψ₀ (mem_cylinderExtensionDomain_of_mem hz), hψψ' ⟨z, hz⟩]
      exact pathsInInclusion_mem _)
  refine ⟨Ψ, (pathsInRestrict S).comp ⟨fun z ↦ ⟨Ψ (1, z), h₄ z⟩, by fun_prop⟩, h₁,
    fun z ↦ Subtype.ext ((h₁ _).trans (hφ z)), fun x ↦ (h₂ x x.2).trans (hψ₀ x.2), fun z ↦ ?_,
    fun z ↦ rfl⟩
  have h : Ψ (1, z) = pathsInInclusion p S (ψ' z) :=
    ((h₂ _ (mem_cylinderExtensionDomain_of_mem z.2)).trans (hψ₀ _)).trans (hψψ' z)
  have h' : (⟨Ψ (1, z), h₄ z⟩ : pathsIn p S) =
      ⟨pathsInInclusion p S (ψ' z), pathsInInclusion_mem _⟩ := Subtype.ext h
  exact congrArg (pathsInRestrict S) h'

/-- **Filling one cell.** A cube that lies in `U` or in `V` gets a lift with a prescribed value on
the bottom and the sides. If the cube, or its top face, lies in `W = U` or `W = V`, then the paths
of the lift stay in `W` there, as soon as this holds for the prescribed values. -/
theorem exists_lift_cell {U V : Set Y} {N : Type} [Finite N] (hU : RelLift p (U ∩ V) U N)
    (hV : RelLift p (U ∩ V) V N) (φ : C(I × (N → I), Y))
    (hφ : (∀ x, φ x ∈ U) ∨ ∀ x, φ x ∈ V)
    {ψ : I × (N → I) → MappingPathSpace p} (hψ : ContinuousOn ψ (openBox N))
    (hψφ : ∀ x ∈ openBox N, MappingPathSpace.endpoint p (ψ x) = φ x)
    (hψW : ∀ W, W = U ∨ W = V → (∀ x, φ x ∈ W) → ∀ x ∈ openBox N, ψ x ∈ pathsIn p W)
    (hψW' : ∀ W, W = U ∨ W = V → (∀ z, φ (1, z) ∈ W) →
      ∀ z ∈ Cube.boundary N, ψ (1, z) ∈ pathsIn p W) :
    ∃ Ψ : C(I × (N → I), MappingPathSpace p), (∀ x, MappingPathSpace.endpoint p (Ψ x) = φ x) ∧
      (∀ x ∈ openBox N, Ψ x = ψ x) ∧
      (∀ W, W = U ∨ W = V → (∀ x, φ x ∈ W) → ∀ x, Ψ x ∈ pathsIn p W) ∧
      ∀ W, W = U ∨ W = V → (∀ z, φ (1, z) ∈ W) → ∀ z, Ψ (1, z) ∈ pathsIn p W := by
  by_cases hUV : (∀ x, φ x ∈ U) ∧ ∀ x, φ x ∈ V
  · obtain ⟨Ψ, h₁, h₂, h₃⟩ := exists_lift_pathsIn (W := U ∩ V) φ (fun x ↦ ⟨hUV.1 x, hUV.2 x⟩) hψ
      hψφ fun x hx ↦ mem_pathsIn_inter.2 ⟨hψW U (.inl rfl) hUV.1 x hx, hψW V (.inr rfl) hUV.2 x hx⟩
    have h (W) (hW : W = U ∨ W = V) (x) : Ψ x ∈ pathsIn p W := by
      rcases hW with rfl | rfl
      exacts [(mem_pathsIn_inter.1 (h₃ x)).1, (mem_pathsIn_inter.1 (h₃ x)).2]
    exact ⟨Ψ, h₁, h₂, fun W hW _ ↦ h W hW, fun W hW _ z ↦ h W hW _⟩
  -- By symmetry, let the cube lie in `A` but not in `B`, where `{A, B} = {U, V}`.
  obtain ⟨A, B, hA, hB, hAB, hAφ, hBφ, hrel⟩ : ∃ A B : Set Y, (A = U ∨ A = V) ∧ (B = U ∨ B = V) ∧
      (∀ W, W = U ∨ W = V → W = A ∨ W = B) ∧ (∀ x, φ x ∈ A) ∧ (¬ ∀ x, φ x ∈ B) ∧
      RelLift p (A ∩ B) A N := by
    rcases hφ with h | h
    · exact ⟨U, V, .inl rfl, .inr rfl, fun _ ↦ id, h, fun h' ↦ hUV ⟨h, h'⟩, hU⟩
    · exact ⟨V, U, .inr rfl, .inl rfl, fun _ ↦ Or.symm, h, fun h' ↦ hUV ⟨h', h⟩,
        inter_comm U V ▸ hV⟩
  by_cases hB' : ∀ z, φ (1, z) ∈ B
  · obtain ⟨Ψ, h₁, h₂, h₃, h₄⟩ := hrel φ hAφ (fun z ↦ ⟨hAφ _, hB' z⟩) ψ hψ hψφ (hψW A hA hAφ)
      fun z hz ↦ mem_pathsIn_inter.2
        ⟨hψW' A hA (fun _ ↦ hAφ _) z hz, hψW' B hB hB' z hz⟩
    refine ⟨Ψ, h₁, h₂, fun W hW hWφ x ↦ ?_, fun W hW _ z ↦ ?_⟩
    · rcases hAB W hW with rfl | rfl
      exacts [h₃ x, absurd hWφ hBφ]
    · rcases hAB W hW with rfl | rfl
      exacts [h₃ _, (mem_pathsIn_inter.1 (h₄ z)).2]
  · obtain ⟨Ψ, h₁, h₂, h₃⟩ := exists_lift_pathsIn φ hAφ hψ hψφ (hψW A hA hAφ)
    refine ⟨Ψ, h₁, h₂, fun W hW hWφ x ↦ ?_, fun W hW hWφ z ↦ ?_⟩
    · rcases hAB W hW with rfl | rfl
      exacts [h₃ x, absurd hWφ hBφ]
    · rcases hAB W hW with rfl | rfl
      exacts [h₃ _, absurd hWφ hB']

end RelLift

section Main

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X, Y)}
  {U V : Set Y} {N : Type}

/-- The state of the construction: a lift `ψ` of `φ` on a closed set `D`, whose paths stay in
`W = U` or `W = V` at each point of a cell that `φ` sends to `W`. -/
structure IsPartialLift (p : C(X, Y)) (U V : Set Y) (φ : C(I × (N → I), Y)) (M : ℕ)
    (D : Set (I × (N → I))) (ψ : I × (N → I) → MappingPathSpace p) : Prop where
  isClosed : IsClosed D
  continuousOn : ContinuousOn ψ D
  endpoint_eq : ∀ x ∈ D, MappingPathSpace.endpoint p (ψ x) = φ x
  mem_pathsIn : ∀ W, W = U ∨ W = V → ∀ a, gridCell M a ⊆ φ ⁻¹' W →
    ∀ x ∈ D, x ∈ gridCell M a → ψ x ∈ pathsIn p W

/-- **One more prism.** A partial lift extends over a prism that meets its domain in the bottom and
the sides. -/
theorem IsPartialLift.exists_union [Finite N] {φ : C(I × (N → I), Y)} {M : ℕ}
    {D : Set (I × (N → I))} {ψ : I × (N → I) → MappingPathSpace p} (H : IsPartialLift p U V φ M D ψ)
    {a : ℕ × (N → ℕ)} (ha : IsPrism M a) (hU : RelLift p (U ∩ V) U (gridDir a))
    (hV : RelLift p (U ∩ V) V (gridDir a))
    (hφ : gridCell M a ⊆ φ ⁻¹' U ∨ gridCell M a ⊆ φ ⁻¹' V)
    (hD : gridBox M a ⊆ D) (hD' : ∀ x ∈ gridCell M a, x ∈ D → x ∈ gridBox M a) :
    ∃ ψ', IsPartialLift p U V φ M (gridCell M a ∪ D) ψ' ∧ ∀ x ∈ D, ψ' x = ψ x := by
  classical
  obtain ⟨ha₁, ha₂, ha₃⟩ := id ha
  have hM : 0 < M := by omega
  have hmem := gridMap_mem hM ha₂.le fun o ↦ (ha₃ o).2.le
  have hinv {x} := gridMap_gridInv (x := x) hM ha₂.le fun o ↦ (ha₃ o).2.le
  have hbox {x} := gridMap_mem_gridBox (x := x) hM ha₂.le fun o ↦ (ha₃ o).2.le
  have htop (z) := gridMap_one_mem_gridCell ha z
  have htop' {x} (hx : x ∈ gridCell M a) (hx' : x ∈ gridCell M (a.1 + 1, a.2)) :
      gridInv M a x = (1, (gridInv M a x).2) := Prod.ext (gridInv_fst_eq_one ha hx hx') rfl
  have hcell {W : Set Y} (h : ∀ x, φ (gridMap M a x) ∈ W) : gridCell M a ⊆ φ ⁻¹' W := fun x hx ↦ by
    simpa [hinv hx] using h (gridInv M a x)
  have hface {W : Set Y} (h : ∀ z, φ (gridMap M a (1, z)) ∈ W) {x} (hx : x ∈ gridCell M a)
      (hx' : x ∈ gridCell M (a.1 + 1, a.2)) : φ x ∈ W := by
    have h1 := h (gridInv M a x).2
    rwa [← htop' hx hx', hinv hx] at h1
  have hsub : gridCell M (a.1 + 1, a.2) ⊆ gridCell M a := fun x hx ↦
    ⟨gridSeg_subset (by simp only; omega) hx.1, hx.2⟩
  obtain ⟨Ψ, h₁, h₂, h₃, h₄⟩ := exists_lift_cell hU hV (φ.comp (gridMap M a))
    (hφ.imp (fun h x ↦ h (hmem x)) fun h x ↦ h (hmem x)) (ψ := ψ ∘ gridMap M a)
    (H.continuousOn.comp (gridMap M a).continuous.continuousOn fun x hx ↦ hD (hbox hx))
    (fun x hx ↦ H.endpoint_eq _ (hD (hbox hx)))
    (fun W hW h x hx ↦ H.mem_pathsIn W hW a (hcell h) _ (hD (hbox hx)) (hmem x))
    (fun W hW h z hz ↦ H.mem_pathsIn W hW (a.1 + 1, a.2) (fun x hx ↦ hface h (hsub hx) hx) _
      (hD (hbox (mem_cylinderExtensionDomain_of_mem hz))) (htop z))
  have hagree : ∀ x ∈ gridCell M a, x ∈ D → Ψ (gridInv M a x) = ψ x := fun x hx hxD ↦ by
    rw [h₂ _ (gridInv_mem_openBox (hD' x hx hxD)), Function.comp_apply, hinv hx]
  have hD'' : ∀ x ∈ D, (gridCell M a).piecewise (Ψ ∘ gridInv M a) ψ x = ψ x := fun x hx ↦ by
    by_cases hxa : x ∈ gridCell M a
    · rw [piecewise_eq_of_mem _ _ _ hxa, Function.comp_apply, hagree x hxa hx]
    · rw [piecewise_eq_of_notMem _ _ _ hxa]
  refine ⟨(gridCell M a).piecewise (Ψ ∘ gridInv M a) ψ, ⟨isClosed_gridCell.union H.isClosed,
    continuousOn_piecewise_union isClosed_gridCell H.isClosed
      (Ψ.continuous.comp (gridInv M a).continuous).continuousOn H.continuousOn hagree, ?_, ?_⟩,
    hD''⟩
  · intro x hx
    by_cases hxa : x ∈ gridCell M a
    · rw [piecewise_eq_of_mem _ _ _ hxa, Function.comp_apply, h₁, ContinuousMap.comp_apply,
        hinv hxa]
    · have hxD := hx.resolve_left hxa
      rw [hD'' x hxD, H.endpoint_eq x hxD]
  · intro W hW b hb x hx hxb
    by_cases hxD : x ∈ D
    · rw [hD'' x hxD]
      exact H.mem_pathsIn W hW b hb x hxD hxb
    have hxa := hx.resolve_right hxD
    rw [piecewise_eq_of_mem _ _ _ hxa, Function.comp_apply]
    rcases gridCell_subset ha₁ hxa (fun h ↦ hxD (hD h)) hxb with h | ⟨hx', h⟩
    · exact h₃ W hW (fun y ↦ hb (h (hmem y))) _
    · rw [htop' hxa hx']
      exact h₄ W hW (fun z ↦ hb (h (htop z))) _

/-- **Filling the prisms one after the other.** A partial lift on the bottom and the sides extends
over the union with any finite set of prisms that contains, with each prism, all earlier ones in the
order of `gridKey`: by induction on the set, adding its last prism with
`IsPartialLift.exists_union`. -/
theorem IsPartialLift.exists_biUnion [Fintype N]
    (hU : ∀ N' : Type, Finite N' → Nat.card N' ≤ Nat.card N → RelLift p (U ∩ V) U N')
    (hV : ∀ N' : Type, Finite N' → Nat.card N' ≤ Nat.card N → RelLift p (U ∩ V) V N')
    {φ : C(I × (N → I), Y)} {M : ℕ} {ψ : I × (N → I) → MappingPathSpace p}
    (H : IsPartialLift p U V φ M (openBox N) ψ)
    (hcell : ∀ a, gridCell M a ⊆ φ ⁻¹' U ∨ gridCell M a ⊆ φ ⁻¹' V)
    (s : Finset (ℕ × (N → ℕ))) (hs : ∀ a ∈ s, IsPrism M a)
    (hs' : ∀ a ∈ s, ∀ b, IsPrism M b → gridKey b < gridKey a → b ∈ s) :
    ∃ ψ', IsPartialLift p U V φ M (openBox N ∪ ⋃ a ∈ s, gridCell M a) ψ' ∧
      ∀ x ∈ openBox N, ψ' x = ψ x := by
  classical
  have hdir (a : ℕ × (N → ℕ)) : Nat.card (gridDir a) ≤ Nat.card N :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  revert hs hs'
  refine Finset.induction_on_max_value gridKey s ?_ ?_
  · refine fun _ _ ↦ ⟨ψ, ?_, fun _ _ ↦ rfl⟩
    simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, union_empty] using H
  · intro a s has hmax ih hs hs'
    have ha := hs a (Finset.mem_insert_self a s)
    obtain ⟨ψ₁, h₁, h₁'⟩ := ih (fun b hb ↦ hs b (Finset.mem_insert_of_mem hb)) fun b hb c hc hcb ↦
      (Finset.mem_insert.1 (hs' b (Finset.mem_insert_of_mem hb) c hc hcb)).resolve_left fun h ↦
        absurd (h ▸ hcb) (hmax b hb).not_gt
    have hbox : gridBox M a ⊆ openBox N ∪ ⋃ b ∈ s, gridCell M b := fun x hx ↦ by
      rcases exists_of_mem_gridBox ha hx with h | ⟨b, hb, hba, hxb⟩
      · exact .inl h
      · refine .inr (mem_biUnion (x := b) ?_ hxb)
        exact (Finset.mem_insert.1 (hs' a (Finset.mem_insert_self a s) b hb hba)).resolve_left
          fun h ↦ absurd hba (h ▸ lt_irrefl _)
    have hbox' : ∀ x ∈ gridCell M a, x ∈ openBox N ∪ ⋃ b ∈ s, gridCell M b → x ∈ gridBox M a := by
      intro x hx hxD
      rcases hxD with h | h
      · exact mem_gridBox_of_mem_openBox ha hx h
      · obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 h
        exact mem_gridBox_of_mem_gridCell ha (hs b (Finset.mem_insert_of_mem hb))
          (fun h ↦ has (h ▸ hb)) (hmax b hb) hx hxb
    obtain ⟨ψ₂, h₂, h₂'⟩ := h₁.exists_union ha (hU _ inferInstance (hdir a))
      (hV _ inferInstance (hdir a)) (hcell a) hbox hbox'
    refine ⟨ψ₂, ?_, fun x hx ↦ (h₂' x (.inl hx)).trans (h₁' x hx)⟩
    rwa [Finset.set_biUnion_insert, union_left_comm]

/-- **Subdivision.** A map of a cube to `Y = U ∪ V` lifts to the mapping-path space of `p`, with a
prescribed lift on the bottom and the sides whose paths stay in `U` and in `V` as soon as they end
there (for instance constant paths). If the top face goes to `U`, the paths stay in `U` there, and
similarly for `V`. Subdivide the cube so finely that each cell goes to `U` or to `V`
(`exists_gridCell_subset`), and fill all prisms (`IsPartialLift.exists_biUnion`). -/
theorem exists_lift_of_cover [Finite N] (hUo : IsOpen U) (hVo : IsOpen V) (hUV : U ∪ V = univ)
    (hU : ∀ N' : Type, Finite N' → Nat.card N' ≤ Nat.card N → RelLift p (U ∩ V) U N')
    (hV : ∀ N' : Type, Finite N' → Nat.card N' ≤ Nat.card N → RelLift p (U ∩ V) V N')
    (φ : C(I × (N → I), Y)) {ψ : I × (N → I) → MappingPathSpace p}
    (hψ : ContinuousOn ψ (openBox N))
    (hψφ : ∀ x ∈ openBox N, MappingPathSpace.endpoint p (ψ x) = φ x)
    (hψW : ∀ W, W = U ∨ W = V → ∀ x ∈ openBox N, φ x ∈ W → ψ x ∈ pathsIn p W) :
    ∃ Ψ : C(I × (N → I), MappingPathSpace p), (∀ x, MappingPathSpace.endpoint p (Ψ x) = φ x) ∧
      (∀ x ∈ openBox N, Ψ x = ψ x) ∧
      ∀ W, W = U ∨ W = V → (∀ z, φ (1, z) ∈ W) → ∀ z, Ψ (1, z) ∈ pathsIn p W := by
  classical
  have := Fintype.ofFinite N
  obtain ⟨M, hM, hcell⟩ := exists_gridCell_subset hUo hVo hUV φ
  -- The prisms, as a finite set.
  let C : Finset (ℕ × (N → ℕ)) := (Finset.range (2 * M) ×ˢ
    Fintype.piFinset fun _ ↦ Finset.range (2 * M)).filter (IsPrism M)
  have hC {a} : a ∈ C ↔ IsPrism M a := by
    simp only [C, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Fintype.mem_piFinset,
      and_iff_right_iff_imp]
    exact fun h ↦ ⟨h.2.1, fun o ↦ (h.2.2 o).2⟩
  have H : IsPartialLift p U V φ M (openBox N) ψ :=
    ⟨isClosed_openBox N, hψ, hψφ, fun W hW a ha x hx hxa ↦ hψW W hW x hx (ha hxa)⟩
  obtain ⟨Ψ, h, h'⟩ := H.exists_biUnion hU hV hcell C (fun a ↦ hC.1) fun a _ b hb _ ↦ hC.2 hb
  have huniv (x) : x ∈ openBox N ∪ ⋃ a ∈ C, gridCell M a :=
    (exists_mem_gridCell hM x).imp id fun ⟨a, ha, hxa⟩ ↦ mem_biUnion (hC.2 ha) hxa
  refine ⟨⟨Ψ, continuousOn_univ.1 (h.continuousOn.mono fun x _ ↦ huniv x)⟩,
    fun x ↦ h.endpoint_eq x (huniv x), h', fun W hW hφW z ↦ ?_⟩
  obtain ⟨a, hza, ha⟩ := exists_gridCell_subset_top hM z
  exact h.mem_pathsIn W hW a (fun x hx ↦ by simpa [← ha x hx] using hφW x.2) _ (huniv _) hza

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The top face meets the bottom and the sides in its boundary. -/
private theorem mem_boundary_of_one_mem_openBox {N : Type*} {z : N → I}
    (h : ((1 : I), z) ∈ openBox N) : z ∈ Cube.boundary N :=
  (mem_cylinderExtensionDomain_iff.1 h).resolve_left one_ne_zero

/-- Contract the prescribed paths `ψ`, and extend this homotopy of the bottom and the sides to the
cube, inside `U` on the top face. -/
theorem exists_homotopy_contracting [Finite N] (φ : C(I × (N → I), Y)) (hφU : ∀ z, φ (1, z) ∈ U)
    {ψ : I × (N → I) → MappingPathSpace p} (hψ : ContinuousOn ψ (openBox N))
    (hψφ : ∀ x ∈ openBox N, MappingPathSpace.endpoint p (ψ x) = φ x)
    (hψU : ∀ z ∈ Cube.boundary N, ψ (1, z) ∈ pathsIn p U) :
    ∃ G : C(I × (I × (N → I)), Y), (∀ x, G (0, x) = φ x) ∧ (∀ t z, G (t, (1, z)) ∈ U) ∧
      ∀ t, ∀ x ∈ openBox N, G (t, x) = (ψ x).1.2 (σ t) := by
  have hbox {z : N → I} (hz : z ∈ Cube.boundary N) : ((1 : I), z) ∈ openBox N :=
    mem_cylinderExtensionDomain_of_mem hz
  have hψc : Continuous fun x : openBox N ↦ ψ x := continuousOn_iff_continuous_domRestrict.1 hψ
  have hpath : Continuous fun q : I × openBox N ↦ (ψ q.2).1.2 (σ q.1) :=
    ((hψc.comp continuous_snd).subtypeVal.snd).eval (by fun_prop)
  have hpath' : Continuous fun q : I × Cube.boundary N ↦ (ψ (1, q.2)).1.2 (σ q.1) := hpath.comp
    (g := fun q : I × openBox N ↦ (ψ q.2).1.2 (σ q.1))
    (f := fun q : I × Cube.boundary N ↦ (q.1, ⟨((1 : I), q.2.1), hbox q.2.2⟩)) (by fun_prop)
  -- The homotopy on the top face, inside `U`.
  obtain ⟨K, hK₀, hK⟩ := HasHomotopyExtensionProperty.exists_extension_of_isClosed
    Cube.isClosed_boundary (hasHomotopyExtensionProperty_cubeBoundary (N := N)) (Y := U)
    ⟨fun z ↦ ⟨φ (1, z), hφU z⟩, by fun_prop⟩
    ⟨fun q ↦ ⟨(ψ (1, q.2)).1.2 (σ q.1), hψU q.2 q.2.2 _⟩, hpath'.subtype_mk _⟩
    fun z ↦ Subtype.ext (by simpa using hψφ _ (hbox z.2))
  -- The homotopy on the whole boundary of the cube.
  have hbd : ∀ x ∈ Cube.prodBoundary N, x.1 = 1 ∨ x ∈ openBox N := by
    rintro x ((h | h) | h)
    exacts [.inr (.inl h), .inl h, .inr (.inr h)]
  have hKc : Continuous fun q : I × (I × (N → I)) ↦ (K (q.1, q.2.2) : Y) := by fun_prop
  have hpath'' : Continuous fun q : {q : I × (I × (N → I)) | q.2 ∈ openBox N} ↦
      (ψ q.1.2).1.2 (σ q.1.1) := hpath.comp
    (g := fun q : I × openBox N ↦ (ψ q.2).1.2 (σ q.1))
    (f := fun q : {q : I × (I × (N → I)) | q.2 ∈ openBox N} ↦ (q.1.1, ⟨q.1.2, q.2⟩)) (by fun_prop)
  have hpath₃ : ContinuousOn (fun q : I × (I × (N → I)) ↦ (ψ q.2).1.2 (σ q.1))
      {q | q.2 ∈ openBox N} := continuousOn_iff_continuous_domRestrict.2 hpath''
  obtain ⟨L, hLc, hL₁, hL₂⟩ := exists_continuousOn_union
    (A := {q : I × (I × (N → I)) | q.2.1 = 1}) (isClosed_eq (by fun_prop) (by fun_prop))
    ((isClosed_openBox N).preimage continuous_snd) hKc.continuousOn hpath₃ fun q hq hq' ↦ by
      obtain ⟨t, s, z⟩ := q
      obtain rfl : s = 1 := hq
      exact congrArg Subtype.val (hK t ⟨z, mem_boundary_of_one_mem_openBox hq'⟩)
  have hbdc : IsClosed (Cube.prodBoundary N) :=
    HasHomotopyExtensionProperty.isClosed hasHomotopyExtensionProperty_prodBoundary
  obtain ⟨G, hG₀, hG⟩ := HasHomotopyExtensionProperty.exists_extension_of_isClosed
    hbdc hasHomotopyExtensionProperty_prodBoundary φ
    ⟨fun q ↦ L (q.1, q.2), hLc.comp_continuous (by fun_prop) fun q ↦ hbd _ q.2.2⟩
    (by
      rintro ⟨⟨s, z⟩, hx⟩
      rcases hbd _ hx with h | h
      · obtain rfl : s = 1 := h
        exact (hL₁ (x := (0, (1, z))) rfl).trans (congrArg Subtype.val (hK₀ z))
      · exact (hL₂ (x := (0, (s, z))) h).trans (by simpa using hψφ _ h))
  refine ⟨G, hG₀, fun t z ↦ ?_, fun t x hx ↦ ?_⟩
  · have h : G (t, (1, z)) = K (t, z) := (hG t ⟨(1, z), .inl (.inr rfl)⟩).trans (hL₁ rfl)
    exact h ▸ (K (t, z)).2
  · exact (hG t ⟨x, hx.elim (fun h ↦ .inl (.inl h)) .inr⟩).trans (hL₂ hx)

/-- Contracting the paths of `ψ` is continuous in both variables. -/
private theorem continuousOn_shrinkHomotopy {T : Type*} [TopologicalSpace T] {D : Set T}
    {ψ : T → MappingPathSpace p} (hψ : ContinuousOn ψ D) :
    ContinuousOn (fun q : I × T ↦ MappingPathSpace.shrinkHomotopy p (q.1, ψ q.2))
      {q | q.2 ∈ D} :=
  (MappingPathSpace.shrinkHomotopy p).continuous.comp_continuousOn
    (continuousOn_fst.prodMk (hψ.comp continuousOn_snd fun _ ↦ id))

/-- Contracting a path to time `0` gives the constant path at its starting point. -/
private theorem shrinkHomotopy_zero (w : MappingPathSpace p) :
    MappingPathSpace.shrinkHomotopy p (0, w) =
      MappingPathSpace.incl p (MappingPathSpace.proj p w) :=
  (MappingPathSpace.shrinkHomotopy p).map_zero_left _

/-- The end point of a path contracted to time `t` is the point of the path at time `t`. -/
private theorem endpoint_shrinkHomotopy (t : I) (w : MappingPathSpace p) :
    MappingPathSpace.endpoint p (MappingPathSpace.shrinkHomotopy p (t, w)) = w.1.2 t := by
  rw [MappingPathSpace.endpoint_apply, MappingPathSpace.shrinkHomotopy_path, mul_one]

/-- `exists_lift_of_contracting` on the top face: lift the homotopy `g` inside `U`, with the lift
`f` at the beginning and the contraction of the paths `ψ` on the boundary. -/
private theorem exists_lift_top_of_contracting [Finite N] (g : C(I × (N → I), Y))
    (hg : ∀ q, g q ∈ U) {ψ : (N → I) → MappingPathSpace p}
    (hψ : ContinuousOn ψ (Cube.boundary N)) (hψU : ∀ z ∈ Cube.boundary N, ψ z ∈ pathsIn p U)
    (hgψ : ∀ t, ∀ z ∈ Cube.boundary N, g (t, z) = (ψ z).1.2 t)
    (f : C(N → I, MappingPathSpace p)) (h₁ : ∀ z, MappingPathSpace.endpoint p (f z) = g (0, z))
    (h₂ : ∀ z ∈ Cube.boundary N, f z = MappingPathSpace.incl p (MappingPathSpace.proj p (ψ z)))
    (h₃ : ∀ z, f z ∈ pathsIn p U) :
    ∃ Λ : C(I × (N → I), MappingPathSpace p), (∀ q, MappingPathSpace.endpoint p (Λ q) = g q) ∧
      (∀ z, Λ (0, z) = f z) ∧ (∀ t, ∀ z ∈ Cube.boundary N,
        Λ (t, z) = MappingPathSpace.shrinkHomotopy p (t, ψ z)) ∧ ∀ q, Λ q ∈ pathsIn p U := by
  obtain ⟨χ, hχc, hχ₁, hχ₂⟩ := exists_continuousOn_union (A := {q : I × (N → I) | q.1 = 0})
    (D := {q | q.2 ∈ Cube.boundary N}) (f := fun q ↦ f q.2)
    (g := fun q ↦ MappingPathSpace.shrinkHomotopy p (q.1, ψ q.2))
    (isClosed_eq (by fun_prop) (by fun_prop)) (Cube.isClosed_boundary.preimage continuous_snd)
    (Continuous.continuousOn (by fun_prop)) (continuousOn_shrinkHomotopy hψ) fun q hq hq' ↦ by
      obtain ⟨t, z⟩ := q
      obtain rfl : t = 0 := hq
      exact (h₂ z hq').trans (shrinkHomotopy_zero _).symm
  obtain ⟨Λ, hΛ₁, hΛ₂, hΛ₃⟩ := exists_lift_pathsIn (W := U) (ψ := χ) g hg hχc
    (by
      rintro ⟨t, z⟩ (h | h)
      · obtain rfl : t = 0 := h
        rw [hχ₁ rfl, h₁]
      · rw [hχ₂ h, endpoint_shrinkHomotopy, hgψ t z h])
    (by
      rintro ⟨t, z⟩ (h | h)
      · rw [hχ₁ h]
        exact h₃ z
      · rw [hχ₂ h]
        exact fun s ↦ hψU z h (t * s))
  exact ⟨Λ, hΛ₁, fun z ↦ (hΛ₂ _ (zero_mem_cylinderExtensionDomain z)).trans (hχ₁ rfl),
    fun t z hz ↦ (hΛ₂ _ (mem_cylinderExtensionDomain_of_mem hz)).trans (hχ₂ hz), hΛ₃⟩

/-- Lift a homotopy `g` of the cube, with a prescribed lift at its beginning and over the whole
boundary of the cube. -/
private theorem exists_lift_homotopy_prodBoundary [Finite N] (g : C(I × (I × (N → I)), Y))
    {χ : I × (I × (N → I)) → MappingPathSpace p}
    (hχ : ContinuousOn χ ({q | q.1 = 0} ∪ {q | q.2.1 = 1 ∨ q.2 ∈ openBox N}))
    (h₀ : ∀ x, MappingPathSpace.endpoint p (χ (0, x)) = g (0, x))
    (h : ∀ t x, x.1 = 1 ∨ x ∈ openBox N → MappingPathSpace.endpoint p (χ (t, x)) = g (t, x)) :
    ∃ Ψ : C(I × (N → I), MappingPathSpace p),
      (∀ x, MappingPathSpace.endpoint p (Ψ x) = g (1, x)) ∧
      ∀ x, x.1 = 1 ∨ x ∈ openBox N → Ψ x = χ (1, x) := by
  let e := piOptionEquivProdHomeomorph fun _ : Option N ↦ I
  have he {y : Option N → I} (hy : y ∈ Cube.boundary (Option N)) :
      (e y).1 = 1 ∨ e y ∈ openBox N := by
    rcases Cube.boundary_option_iff.1 hy with (h | h) | h
    exacts [.inr (.inl h), .inl h, .inr (.inr h)]
  have he' {x : I × (N → I)} (hx : x.1 = 1 ∨ x ∈ openBox N) :
      e.symm x ∈ Cube.boundary (Option N) := by
    refine Cube.boundary_option_iff.2 ?_
    rcases hx with h | h | h
    exacts [.inl (.inr h), .inl (.inl h), .inr h]
  obtain ⟨Θ, hΘ₁, hΘ₂, -⟩ := exists_lift_pathsIn (W := univ) (N := Option N)
    (ψ := fun q ↦ χ (q.1, e q.2))
    (g.comp ⟨fun q : I × (Option N → I) ↦ (q.1, e q.2), by fun_prop⟩) (fun _ ↦ mem_univ _)
    (hχ.comp (f := fun q : I × (Option N → I) ↦ (q.1, e q.2))
      (Continuous.continuousOn (by fun_prop)) fun q hq ↦ hq.imp id he)
    (by
      rintro ⟨t, y⟩ (ht | hy)
      · obtain rfl : t = 0 := ht
        exact h₀ _
      · exact h t _ (he hy))
    fun _ _ ↦ mem_pathsIn_univ _
  refine ⟨Θ.comp ⟨fun x ↦ (1, e.symm x), by fun_prop⟩, fun x ↦ (hΘ₁ _).trans ?_,
    fun x hx ↦ (hΘ₂ _ (mem_cylinderExtensionDomain_of_mem (he' hx))).trans ?_⟩
  · simp
  · simp only [Homeomorph.apply_symm_apply]

/-- Undo the homotopy of `exists_homotopy_contracting`: a lift of its end gives a lift of its
beginning, by relative homotopy lifting, first on the top face and then on the cube. -/
theorem exists_lift_of_contracting [Finite N] (G : C(I × (I × (N → I)), Y))
    (hG₁ : ∀ t z, G (t, (1, z)) ∈ U)
    {ψ : I × (N → I) → MappingPathSpace p} (hψ : ContinuousOn ψ (openBox N))
    (hψU : ∀ z ∈ Cube.boundary N, ψ (1, z) ∈ pathsIn p U)
    (hG₂ : ∀ t, ∀ x ∈ openBox N, G (t, x) = (ψ x).1.2 (σ t))
    (Ψ₁ : C(I × (N → I), MappingPathSpace p))
    (h₁ : ∀ x, MappingPathSpace.endpoint p (Ψ₁ x) = G (1, x))
    (h₂ : ∀ x ∈ openBox N, Ψ₁ x = MappingPathSpace.incl p (MappingPathSpace.proj p (ψ x)))
    (h₃ : ∀ z, Ψ₁ (1, z) ∈ pathsIn p U) :
    ∃ Ψ : C(I × (N → I), MappingPathSpace p), (∀ x, MappingPathSpace.endpoint p (Ψ x) = G (0, x)) ∧
      (∀ x ∈ openBox N, Ψ x = ψ x) ∧ ∀ z, Ψ (1, z) ∈ pathsIn p U := by
  have hbox {z : N → I} (hz : z ∈ Cube.boundary N) : ((1 : I), z) ∈ openBox N :=
    mem_cylinderExtensionDomain_of_mem hz
  have hG₂' (t) {x} (hx : x ∈ openBox N) : G (σ t, x) = (ψ x).1.2 t := by
    rw [hG₂ _ _ hx, symm_symm]
  -- The top face, inside `U`.
  obtain ⟨Λ, hΛ, hΛ₀, hΛψ, hΛU⟩ := exists_lift_top_of_contracting
    (G.comp ⟨fun q : I × (N → I) ↦ (σ q.1, (1, q.2)), by fun_prop⟩) (fun q ↦ hG₁ _ _)
    (hψ.comp (f := fun z ↦ ((1 : I), z)) (Continuous.continuousOn (by fun_prop)) fun _ ↦ hbox)
    hψU (fun t z hz ↦ hG₂' t (hbox hz)) ⟨fun z ↦ Ψ₁ (1, z), by fun_prop⟩
    (fun z ↦ (h₁ _).trans (by simp)) (fun z hz ↦ h₂ _ (hbox hz)) h₃
  -- The lift on the whole boundary of the cube.
  obtain ⟨χ₁, hχ₁c, hχ₁Λ, hχ₁ψ⟩ := exists_continuousOn_union
    (A := {q : I × (I × (N → I)) | q.2.1 = 1}) (D := {q | q.2 ∈ openBox N})
    (f := fun q ↦ Λ (q.1, q.2.2)) (g := fun q ↦ MappingPathSpace.shrinkHomotopy p (q.1, ψ q.2))
    (isClosed_eq (by fun_prop) (by fun_prop)) ((isClosed_openBox N).preimage continuous_snd)
    (Continuous.continuousOn (by fun_prop)) (continuousOn_shrinkHomotopy hψ) fun q hq hq' ↦ by
      obtain ⟨t, s, z⟩ := q
      obtain rfl : s = 1 := hq
      exact hΛψ t z (mem_boundary_of_one_mem_openBox hq')
  -- Together with the lift `Ψ₁` at the beginning.
  obtain ⟨χ, hχc, hχ₀, hχ⟩ := exists_continuousOn_union
    (A := {q : I × (I × (N → I)) | q.1 = 0}) (f := fun q ↦ Ψ₁ q.2)
    (isClosed_eq (by fun_prop) (by fun_prop)) ((isClosed_eq (by fun_prop) (by fun_prop)).union
      ((isClosed_openBox N).preimage continuous_snd))
    (Continuous.continuousOn (by fun_prop)) hχ₁c fun q hq hq' ↦ by
      obtain ⟨t, s, z⟩ := q
      obtain rfl : t = 0 := hq
      rcases hq' with h | h
      · obtain rfl : s = 1 := h
        exact ((hχ₁Λ rfl).trans (hΛ₀ z)).symm
      · exact (h₂ _ h).trans ((hχ₁ψ h).trans (shrinkHomotopy_zero _)).symm
  have hχΛ (t z) : χ (t, (1, z)) = Λ (t, z) := (hχ (.inl rfl)).trans (hχ₁Λ rfl)
  have hχψ (t) {x} (hx : x ∈ openBox N) :
      χ (t, x) = MappingPathSpace.shrinkHomotopy p (t, ψ x) := (hχ (.inr hx)).trans (hχ₁ψ hx)
  obtain ⟨Ψ, hΨ, hΨχ⟩ := exists_lift_homotopy_prodBoundary
    (G.comp ⟨fun q : I × (I × (N → I)) ↦ (σ q.1, q.2), by fun_prop⟩) hχc
    (fun x ↦ by rw [hχ₀ rfl, h₁]; simp) (by
      rintro t ⟨s, z⟩ (h | h)
      · obtain rfl : s = 1 := h
        rw [hχΛ, hΛ]
        rfl
      · rw [hχψ t h, endpoint_shrinkHomotopy]
        exact (hG₂' t h).symm)
  refine ⟨Ψ, fun x ↦ (hΨ x).trans (by simp), fun x hx ↦ ?_, fun z ↦ ?_⟩
  · rw [hΨχ x (.inr hx), hχψ 1 hx]
    exact (MappingPathSpace.shrinkHomotopy p).map_one_left _
  · rw [hΨχ _ (.inl rfl), hχΛ]
    exact hΛU _

/-- **The condition for `U ⊆ Y`.** First the prescribed paths are contracted, by homotopy extension;
then the cube is subdivided; then the contraction is undone, by relative homotopy lifting. -/
theorem relLift_of_cover [Finite N] (hUo : IsOpen U) (hVo : IsOpen V) (hUV : U ∪ V = univ)
    (hU : ∀ N' : Type, Finite N' → Nat.card N' ≤ Nat.card N → RelLift p (U ∩ V) U N')
    (hV : ∀ N' : Type, Finite N' → Nat.card N' ≤ Nat.card N → RelLift p (U ∩ V) V N') :
    RelLift p U univ N := by
  intro φ _ hφU ψ hψ hψφ _ hψU
  obtain ⟨G, hG₀, hG₁, hG₂⟩ := exists_homotopy_contracting φ hφU hψ hψφ hψU
  have hG₂' {x} (hx : x ∈ openBox N) : G (1, x) = p (ψ x).1.1 :=
    (hG₂ 1 x hx).trans (by simpa using (ψ x).2)
  obtain ⟨Ψ₁, h₁, h₂, h₃⟩ := exists_lift_of_cover hUo hVo hUV hU hV
    (G.comp ⟨fun x ↦ (1, x), by fun_prop⟩)
    (ψ := fun x ↦ MappingPathSpace.incl p (MappingPathSpace.proj p (ψ x)))
    ((MappingPathSpace.incl p).continuous.comp_continuousOn
      ((MappingPathSpace.proj p).continuous.comp_continuousOn hψ))
    (fun x hx ↦ (hG₂' hx).symm) fun W _ x hx hW t ↦ by
      have h : p (ψ x).1.1 ∈ W := hG₂' hx ▸ hW
      exact h
  obtain ⟨Ψ, h₄, h₅, h₆⟩ := exists_lift_of_contracting G hG₁ hψ hψU hG₂ Ψ₁ h₁ h₂
    (h₃ U (.inl rfl) fun z ↦ hG₁ 1 z)
  exact ⟨Ψ, fun x ↦ (h₄ x).trans (hG₀ x), h₅, fun _ ↦ mem_pathsIn_univ _, h₆⟩

/-- **Gluing over an open cover** (Hatcher, Proposition 4K.1). Let `Y = U ∪ V` with `U` and `V`
open, and `p : X → Y` continuous. If the squares of `p⁻¹(U ∩ V) ⊆ p⁻¹(U)` over `U ∩ V ⊆ U` and of
`p⁻¹(U ∩ V) ⊆ p⁻¹(V)` over `U ∩ V ⊆ V` are cartesian up to degree `n`, then so is the square of
`p⁻¹(U) ⊆ X` over `U ⊆ Y`. -/
theorem IsCartesianUpTo.of_isOpen_cover {n : ℕ} (hUo : IsOpen U) (hVo : IsOpen V)
    (hUV : U ∪ V = univ)
    (hU : IsCartesianUpTo (f' := p.restrictPreimage (U ∩ V)) (f := p.restrictPreimage U)
      (a := ContinuousMap.inclusion (preimage_mono inter_subset_left))
      (b := ContinuousMap.inclusion inter_subset_left) rfl n)
    (hV : IsCartesianUpTo (f' := p.restrictPreimage (U ∩ V)) (f := p.restrictPreimage V)
      (a := ContinuousMap.inclusion (preimage_mono inter_subset_right))
      (b := ContinuousMap.inclusion inter_subset_right) rfl n) :
    IsCartesianUpTo (f' := p.restrictPreimage U) (f := p)
      (a := ContinuousMap.subtypeVal _) (b := ContinuousMap.subtypeVal _) rfl n :=
  .of_relLift fun i hi ↦ relLift_of_cover hUo hVo hUV
    (fun _ _ h ↦ hU.relLift _ (by simpa using h.trans_lt (by simpa using hi)))
    fun _ _ h ↦ hV.relLift _ (by simpa using h.trans_lt (by simpa using hi))

/-- **Gluing over an open cover**, the conclusion for `V`. -/
theorem IsCartesianUpTo.of_isOpen_cover' {n : ℕ} (hUo : IsOpen U) (hVo : IsOpen V)
    (hUV : U ∪ V = univ)
    (hU : IsCartesianUpTo (f' := p.restrictPreimage (U ∩ V)) (f := p.restrictPreimage U)
      (a := ContinuousMap.inclusion (preimage_mono inter_subset_left))
      (b := ContinuousMap.inclusion inter_subset_left) rfl n)
    (hV : IsCartesianUpTo (f' := p.restrictPreimage (U ∩ V)) (f := p.restrictPreimage V)
      (a := ContinuousMap.inclusion (preimage_mono inter_subset_right))
      (b := ContinuousMap.inclusion inter_subset_right) rfl n) :
    IsCartesianUpTo (f' := p.restrictPreimage V) (f := p)
      (a := ContinuousMap.subtypeVal _) (b := ContinuousMap.subtypeVal _) rfl n :=
  .of_relLift fun i hi ↦ relLift_of_cover hVo hUo (union_comm U V ▸ hUV)
    (fun _ _ h ↦ inter_comm U V ▸ hV.relLift _ (by simpa using h.trans_lt (by simpa using hi)))
    fun _ _ h ↦ inter_comm U V ▸ hU.relLift _ (by simpa using h.trans_lt (by simpa using hi))

end Main

end AtlasOfSpheres
