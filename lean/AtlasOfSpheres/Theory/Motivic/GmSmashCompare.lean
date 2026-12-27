import AtlasOfSpheres.Theory.Motivic.GmSmash
import AtlasOfSpheres.Theory.Motivic.GmSmashSheaf

/-!
# `𝔾ₘ^{∧q}` and its local model `Q_q`: the comparison map

Over a field `k`, the vertices of the presheaf smash power `𝔾ₘ^{∧q}` (`gmSmashFt`) map to the
local model `Q_q` (`gmSmashModel`, `GmSmashModel.lean`): the base point to the base point, the
class of a tuple of points of `𝔾ₘ` to the section of the tuple of units (`gmSmashModel.ofUnits`),
which is live where no entry is locally `1`.

* `gmSmashToModel`: the map, well defined because a class has a tuple without an entry `1` as its
  only representative, or is the base point (`gmSmashVertex_injective`,
  `gmSmashVertex_eq_point_iff`); `gmSmashToModel_vertex`, `gmSmashToModel_point`.
* `gmSmashToModel_naturality`, and `gmSmashToModelNat`: a map of presheaves of sets on `SmFt/k`
  from the vertices of `𝔾ₘ^{∧q}` to `Q_q`.
* `gmSmashToModel_bijective`: *over a connected smooth `k`-scheme the map is a bijection.* There
  the locus of a unit is clopen, so empty or everything, and everything only for the unit `1`; a
  section of `Q_q` is the base point or live everywhere.

## Not here

That the map is a Nisnevich-local isomorphism (a smooth scheme of finite type is covered by its
connected components, on which it is a bijection); the `𝔸¹`-invariance of `Q_q`; the comparison of
homotopy sheaves along it.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite TauCeti Simplicial

noncomputable section

namespace AtlasOfSpheres

variable {k : Type u} [Field k]

local notation "𝒮" => Spec (CommRingCat.of k)

variable {q : ℕ}

/-! ### Points of `𝔾ₘ` as units -/

/-- The point `1` of `𝔾ₘ` is the unit `1`. -/
lemma gmPointsEquiv_gmOneAt (V : SmFtSite 𝒮) :
    gmPointsEquiv V (gmOneAt 𝒮 ((SmFtSite.toSm 𝒮).obj V)) = 1 :=
  (gmVertexIso 𝒮).point (op V)

/-- The unit `1` corresponds to the constant map to the point `1` of `𝔾ₘ`. -/
lemma gmPointsEquiv_eq_one_iff {V : SmFtSite 𝒮} (x : (SmFtSite.toSm 𝒮).obj V ⟶ gmSm 𝒮) :
    gmPointsEquiv V x = 1 ↔ x = gmOneAt 𝒮 ((SmFtSite.toSm 𝒮).obj V) := by
  rw [← gmPointsEquiv_gmOneAt V]
  exact (gmPointsEquiv V).injective.eq_iff

/-- Pulling a point of `𝔾ₘ` back pulls its unit back. -/
lemma gmPointsEquiv_naturality {V W : SmFtSite 𝒮} (f : W ⟶ V)
    (x : (SmFtSite.toSm 𝒮).obj V ⟶ gmSm 𝒮) :
    gmPointsEquiv W ((SmFtSite.toSm 𝒮).map f ≫ x) = unitsMap f.hom.left (gmPointsEquiv V x) :=
  (gmVertexIso 𝒮).naturality f.op x

/-! ### The map -/

/-- The vertices of `𝔾ₘ^{∧q}` over a smooth `k`-scheme of finite type. -/
abbrev GmSmashVertices (q : ℕ) (V : SmFtSite 𝒮) : Type u :=
  vertices 𝒮 (gmSmashPow 𝒮 q) (op ((SmFtSite.toSm 𝒮).obj V))

/-- Every vertex of `𝔾ₘ^{∧q}` is the base point or the class of a tuple without an entry `1`. -/
lemma gmSmashVertex_normal {V : SmFtSite 𝒮} (v : GmSmashVertices q V) :
    v = basepoint 𝒮 (gmSmashPow 𝒮 q) _ ∨
      ∃ t, (∀ i, t i ≠ gmOneAt 𝒮 ((SmFtSite.toSm 𝒮).obj V)) ∧ v = gmSmashVertex 𝒮 q t := by
  rcases gmSmashVertex_or_point v with h | ⟨t, rfl⟩
  · exact .inl h
  · by_cases h : ∃ i, t i = gmOneAt 𝒮 ((SmFtSite.toSm 𝒮).obj V)
    · exact .inl ((gmSmashVertex_eq_point_iff t).2 h)
    · exact .inr ⟨t, fun i hi ↦ h ⟨i, hi⟩, rfl⟩

open Classical in
/-- *The comparison map* `𝔾ₘ^{∧q} → Q_q` on vertices: the class of a tuple goes to the section of
its units, the base point to the base point. -/
def gmSmashToModel {V : SmFtSite 𝒮} (v : GmSmashVertices q V) : (gmSmashModel k q).obj (op V) :=
  if h : ∃ t, v = gmSmashVertex 𝒮 q t then
    gmSmashModel.ofUnits (V := op V) fun i ↦ gmPointsEquiv V (h.choose i)
  else gmSmashModel.point (op V)

/-- A tuple with an entry `1` gives the base point of `Q_q`. -/
lemma ofUnits_gmPointsEquiv_of_eq_one {V : SmFtSite 𝒮} {t : Fin q → _}
    (h : ∃ i, t i = gmOneAt 𝒮 ((SmFtSite.toSm 𝒮).obj V)) :
    gmSmashModel.ofUnits (k := k) (V := op V) (fun i ↦ gmPointsEquiv V (t i)) =
      gmSmashModel.point (op V) := by
  obtain ⟨i, hi⟩ := h
  exact gmSmashModel.ofUnits_eq_point_of_eq_one _ (i := i) ((gmPointsEquiv_eq_one_iff _).2 hi)

/-- *The class of a tuple goes to the section of its units.* -/
lemma gmSmashToModel_vertex {V : SmFtSite 𝒮} (t : Fin q → ((SmFtSite.toSm 𝒮).obj V ⟶ gmSm 𝒮)) :
    gmSmashToModel (k := k) (gmSmashVertex 𝒮 q t) =
      gmSmashModel.ofUnits (V := op V) fun i ↦ gmPointsEquiv V (t i) := by
  have h : ∃ t', gmSmashVertex 𝒮 q t = gmSmashVertex 𝒮 q t' := ⟨t, rfl⟩
  rw [gmSmashToModel, dite_eq_left_of_eq_true (eq_true h)]
  have he := h.choose_spec
  by_cases h₁ : ∃ i, t i = gmOneAt 𝒮 ((SmFtSite.toSm 𝒮).obj V)
  · have h₂ := (gmSmashVertex_eq_point_iff _).1 (he ▸ (gmSmashVertex_eq_point_iff t).2 h₁)
    rw [ofUnits_gmPointsEquiv_of_eq_one h₁, ofUnits_gmPointsEquiv_of_eq_one h₂]
  · rw [← gmSmashVertex_injective (fun i hi ↦ h₁ ⟨i, hi⟩) he]

/-- *The base point goes to the base point.* -/
lemma gmSmashToModel_point (V : SmFtSite 𝒮) :
    gmSmashToModel (k := k) (basepoint 𝒮 (gmSmashPow 𝒮 q) (op ((SmFtSite.toSm 𝒮).obj V))) =
      gmSmashModel.point (op V) := by
  classical
  by_cases h : ∃ t, basepoint 𝒮 (gmSmashPow 𝒮 q) (op ((SmFtSite.toSm 𝒮).obj V)) =
      gmSmashVertex 𝒮 q t
  · obtain ⟨t, ht⟩ := h
    rw [ht, gmSmashToModel_vertex]
    exact ofUnits_gmPointsEquiv_of_eq_one ((gmSmashVertex_eq_point_iff t).1 ht.symm)
  · rw [gmSmashToModel]
    exact dite_eq_right_iff.2 fun h' ↦ absurd h' h

/-- *The comparison map commutes with pulling back.* -/
theorem gmSmashToModel_naturality {V W : SmFtSite 𝒮} (f : W ⟶ V) (v : GmSmashVertices q V) :
    gmSmashToModel (k := k) (((gmSmashPow 𝒮 q).map ((SmFtSite.toSm 𝒮).map f).op).right.app _ v) =
      (gmSmashModel k q).map f.op (gmSmashToModel v) := by
  rcases gmSmashVertex_or_point v with rfl | ⟨t, rfl⟩
  · rw [PointedSSet.app_point, gmSmashToModel_point, gmSmashToModel_point,
      gmSmashModel.map_point]
  · rw [gmSmashVertex_naturality, gmSmashToModel_vertex, gmSmashToModel_vertex,
      gmSmashModel.ofUnits_naturality]
    exact congrArg _ (funext fun i ↦ gmPointsEquiv_naturality f (t i))

variable (k q) in
/-- *The comparison map as a map of presheaves of sets* on `SmFt/k`, from the vertices of
`𝔾ₘ^{∧q}` to `Q_q`. -/
def gmSmashToModelNat :
    gmSmashFt 𝒮 q ⋙ Under.forget _ ⋙ (evaluation _ _).obj (op ⦋0⦌) ⟶ gmSmashModel k q where
  app V := TypeCat.ofHom (gmSmashToModel (V := V.unop))
  naturality _ _ f := by
    ext v
    exact gmSmashToModel_naturality f.unop v

/-! ### Over a connected scheme -/

section Connected

/-- Over a connected smooth scheme a unit that is locally `1` somewhere is `1`. -/
lemma eq_one_of_unitLocus_nonempty {V : SmFtSite 𝒮} [ConnectedSpace V.scheme]
    {a : Γ(V.scheme, ⊤)ˣ} (h : (unitLocus a).Nonempty) : a = 1 := by
  have hu : unitLocus a = Set.univ :=
    ((isClopen_unitLocus _ V a).eq_univ h)
  refine Units.ext (TopCat.Presheaf.section_ext V.scheme.sheaf _ _ _ fun x _ ↦ ?_)
  have hx : x ∈ unitLocus a := hu ▸ Set.mem_univ x
  rw [Units.val_one, map_one]
  exact hx

/-- Over a connected smooth scheme a unit other than `1` is nowhere locally `1`. -/
lemma unitLocus_eq_empty {V : SmFtSite 𝒮} [ConnectedSpace V.scheme]
    {a : Γ(V.scheme, ⊤)ˣ} (h : a ≠ 1) : unitLocus a = ∅ :=
  Set.not_nonempty_iff_eq_empty.1 fun h' ↦ h (eq_one_of_unitLocus_nonempty h')

/-- The section of a tuple of units other than `1` is live everywhere. -/
lemma ofUnits_live {V : SmFtSite 𝒮} [ConnectedSpace V.scheme]
    {t : Fin q → Γ(V.scheme, ⊤)ˣ} (ht : ∀ i, t i ≠ 1) :
    (⋃ i, unitLocus (t i))ᶜ = Set.univ := by
  simp [unitLocus_eq_empty (ht _)]

/-- Two tuples of units other than `1` give the same section only if they are equal. -/
lemma ofUnits_injective {V : SmFtSite 𝒮} [ConnectedSpace V.scheme]
    {t t' : Fin q → Γ(V.scheme, ⊤)ˣ} (ht : ∀ i, t i ≠ 1)
    (h : gmSmashModel.ofUnits (k := k) (V := op V) t = gmSmashModel.ofUnits (V := op V) t') :
    t = t' := by
  obtain ⟨-, h₂⟩ := Quotient.exact h
  refine funext fun i ↦ ?_
  have hi : (unitLocus (t i * (t' i)⁻¹)).Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty V.scheme)
    refine ⟨x, h₂ i ?_⟩
    change x ∈ (⋃ i, unitLocus (t i))ᶜ
    rw [ofUnits_live ht]
    trivial
  exact mul_inv_eq_one.1 (eq_one_of_unitLocus_nonempty hi)

/-- The section of a tuple of units other than `1` is not the base point. -/
lemma ofUnits_ne_point {V : SmFtSite 𝒮} [ConnectedSpace V.scheme]
    {t : Fin q → Γ(V.scheme, ⊤)ˣ} (ht : ∀ i, t i ≠ 1) :
    gmSmashModel.ofUnits (k := k) (V := op V) t ≠ gmSmashModel.point (op V) := fun h ↦ by
  obtain ⟨h₁, -⟩ := Quotient.exact h
  obtain ⟨x⟩ := (inferInstance : Nonempty V.scheme)
  have hx : x ∈ (⋃ i, unitLocus (t i))ᶜ := by rw [ofUnits_live ht]; trivial
  have hx' : x ∈ (GmSmashRep.point (k := k) (q := q) V).live := by
    rw [← h₁]
    exact hx
  exact hx'

/-- *Over a connected smooth `k`-scheme, the comparison map `𝔾ₘ^{∧q} → Q_q` is a bijection.* -/
theorem gmSmashToModel_bijective {V : SmFtSite 𝒮} [ConnectedSpace V.scheme] :
    Function.Bijective (gmSmashToModel (k := k) (q := q) (V := V)) := by
  have hne (t : Fin q → ((SmFtSite.toSm 𝒮).obj V ⟶ gmSm 𝒮))
      (ht : ∀ i, t i ≠ gmOneAt 𝒮 ((SmFtSite.toSm 𝒮).obj V)) (i : Fin q) :
      gmPointsEquiv V (t i) ≠ 1 := fun h ↦ ht i ((gmPointsEquiv_eq_one_iff _).1 h)
  refine ⟨fun v v' h ↦ ?_, fun s ↦ ?_⟩
  · rcases gmSmashVertex_normal v with rfl | ⟨t, ht, rfl⟩ <;>
      rcases gmSmashVertex_normal v' with rfl | ⟨t', ht', rfl⟩
    · rfl
    · rw [gmSmashToModel_point, gmSmashToModel_vertex] at h
      exact absurd h.symm (ofUnits_ne_point (hne t' ht'))
    · rw [gmSmashToModel_point, gmSmashToModel_vertex] at h
      exact absurd h (ofUnits_ne_point (hne t ht))
    · rw [gmSmashToModel_vertex, gmSmashToModel_vertex] at h
      have := ofUnits_injective (hne t ht) h
      exact congrArg _ (funext fun i ↦ (gmPointsEquiv V).injective (congrFun this i))
  · induction s using Quotient.inductionOn with | h r => ?_
    rcases isClopen_iff.1 r.isClopen_live with h | h
    · refine ⟨basepoint 𝒮 (gmSmashPow 𝒮 q) _, (gmSmashToModel_point V).trans ?_⟩
      refine Quotient.sound ⟨h.symm, fun i x hx ↦ ?_⟩
      exact absurd hx (Set.notMem_empty x)
    · have hr (i : Fin q) : r.entry i ≠ 1 := fun h₁ ↦ by
        obtain ⟨x⟩ := (inferInstance : Nonempty V.scheme)
        refine Set.disjoint_left.1 (r.disjoint i) (h ▸ Set.mem_univ x) ?_
        rw [h₁, unitLocus_one]
        trivial
      refine ⟨gmSmashVertex 𝒮 q fun i ↦ (gmPointsEquiv V).symm (r.entry i), ?_⟩
      rw [gmSmashToModel_vertex]
      simp only [Equiv.apply_symm_apply]
      refine Quotient.sound ⟨(ofUnits_live hr).trans h.symm, fun i x _ ↦ ?_⟩
      change x ∈ unitLocus (r.entry i * (r.entry i)⁻¹)
      rw [mul_inv_cancel, unitLocus_one]
      trivial

end Connected

end AtlasOfSpheres

end
