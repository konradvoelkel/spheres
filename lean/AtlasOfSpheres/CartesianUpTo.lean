import TauCeti.Topology.Homotopy.Extension.Cube
import TauCeti.Topology.Homotopy.Lifting.OpenBox
import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction

open Set Topology unitInterval TauCeti

namespace AtlasOfSpheres

universe u v u' v'

section Glue

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

open Classical in
/-- Two maps that are continuous on closed sets and agree on the intersection glue. -/
theorem continuousOn_piecewise_union {A D : Set X} (hA : IsClosed A) (hD : IsClosed D)
    {f g : X → Y} (hf : ContinuousOn f A) (hg : ContinuousOn g D)
    (h : ∀ x ∈ A, x ∈ D → f x = g x) : ContinuousOn (A.piecewise f g) (A ∪ D) := by
  refine (hf.congr fun x hx ↦ piecewise_eq_of_mem _ _ _ hx).union_of_isClosed
    (hg.congr fun x hx ↦ ?_) hA hD
  by_cases hxA : x ∈ A
  · rw [piecewise_eq_of_mem _ _ _ hxA, h x hxA hx]
  · rw [piecewise_eq_of_notMem _ _ _ hxA]

end Glue

/-- The bottom and the sides of the cube `I × I^N`: all faces but `{1} × I^N`. -/
abbrev openBox (N : Type*) : Set (I × (N → I)) := cylinderExtensionDomain (Cube.boundary N)

theorem isClosed_openBox (N : Type*) [Finite N] : IsClosed (openBox N) :=
  isClosed_cylinderExtensionDomain Cube.isClosed_boundary

section PathsIn

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X, Y))

/-- The points of the mapping-path space of `p : X → Y` whose path stays in `W ⊆ Y`. This is the
mapping-path space of the restriction `p⁻¹(W) → W`. -/
def pathsIn (W : Set Y) : Set (MappingPathSpace p) := {w | ∀ t, w.1.2 t ∈ W}

variable {p} {W W' : Set Y}

theorem mem_pathsIn {w : MappingPathSpace p} : w ∈ pathsIn p W ↔ ∀ t, w.1.2 t ∈ W := Iff.rfl

theorem pathsIn_mono (h : W ⊆ W') : pathsIn p W ⊆ pathsIn p W' := fun _ hw t ↦ h (hw t)

theorem mem_pathsIn_inter {w : MappingPathSpace p} :
    w ∈ pathsIn p (W ∩ W') ↔ w ∈ pathsIn p W ∧ w ∈ pathsIn p W' :=
  forall_and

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

theorem pathsInInclusion_mem (w : MappingPathSpace (p.restrictPreimage W)) :
    pathsInInclusion p W w ∈ pathsIn p W := fun t ↦ (w.1.2 t).2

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

/-- DOC -/
def IsCartesianUpTo {f' : C(X', Y')} {f : C(X, Y)} {a : C(X', X)} {b : C(Y', Y)}
    (h : b.comp f' = f.comp a) (n : ℕ) : Prop :=
  ∀ i < n, ∀ (φ : C(I × (Fin i → I), Y)) (φ' : C(Fin i → I, Y'))
    (ψ : C(openBox (Fin i), MappingPathSpace f))
    (ψ' : C(Cube.boundary (Fin i), MappingPathSpace f')),
    (∀ z, φ (1, z) = b (φ' z)) →
    (∀ x, MappingPathSpace.endpoint f (ψ x) = φ x) →
    (∀ z, MappingPathSpace.endpoint f' (ψ' z) = φ' z) →
    (∀ z : Cube.boundary (Fin i), ψ ⟨(1, z), mem_cylinderExtensionDomain_of_mem z.2⟩ = MappingPathSpace.map a b h (ψ' z)) →
    ∃ (Ψ : C(I × (Fin i → I), MappingPathSpace f)) (Ψ' : C(Fin i → I, MappingPathSpace f')),
      (∀ x, MappingPathSpace.endpoint f (Ψ x) = φ x) ∧
      (∀ z, MappingPathSpace.endpoint f' (Ψ' z) = φ' z) ∧
      (∀ x : openBox (Fin i), Ψ x = ψ x) ∧ (∀ z : Cube.boundary (Fin i), Ψ' z = ψ' z) ∧
      ∀ z, Ψ (1, z) = MappingPathSpace.map a b h (Ψ' z)

theorem IsCartesianUpTo.mono {f' : C(X', Y')} {f : C(X, Y)} {a : C(X', X)} {b : C(Y', Y)}
    {h : b.comp f' = f.comp a} {m n : ℕ} (H : IsCartesianUpTo h n) (hmn : m ≤ n) :
    IsCartesianUpTo h m :=
  fun i hi ↦ H i (hi.trans_le hmn)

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

end AtlasOfSpheres
