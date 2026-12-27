import AtlasOfSpheres.Theory.Motivic.MotivicFibrantCoproduct
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component

/-!
# The product of a presheaf over connected components

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `k` be a field. A smooth `k`-scheme `V` of finite type has finitely many connected components
`V_c`, all open. For a simplicial presheaf `R` on these schemes, `SPsh.componentsPresheaf R` is

`V ↦ ∏_c R(V_c)`,

with the restriction maps given by the maps `V'_{c'} ⟶ V_{f(c')}` that `f : V' ⟶ V` induces. The
restrictions to the components are a map `R ⟶ componentsPresheaf R` (`SPsh.toComponents`); it is a
weak homotopy equivalence at every `V` when `R` is motivically fibrant
(`SPsh.IsMotivicFibrant.isWeakHomotopyEquivalence_toComponents`).

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite HomotopicalAlgebra SSet
  SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

variable {k : Type u} [Field k]

local notation "𝒮" => Spec (CommRingCat.of k)

/-- The schemes of the site over a noetherian ring are locally noetherian. -/
instance (V : SmFtSite 𝒮) : IsLocallyNoetherian V.obj.left :=
  have : IsLocallyNoetherian 𝒮 := isLocallyNoetherian_Spec.2 (inferInstanceAs (IsNoetherianRing k))
  LocallyOfFiniteType.isLocallyNoetherian (Y := 𝒮) V.obj.hom

/-- A smooth `k`-scheme of finite type has finitely many connected components. -/
instance (V : SmFtSite 𝒮) : Finite (ConnectedComponents V.obj.left) :=
  have : CompactSpace (ConnectedComponents V.obj.left) := Quotient.compactSpace
  finite_of_compact_of_discrete

namespace SmFtSite

variable (V : SmFtSite (Spec (CommRingCat.of k))) (c : ConnectedComponents ↥V.obj.left)

/-- A connected component, as an open subscheme. -/
abbrev componentOpen : V.obj.left.Opens := c.opens

/-- A connected component is quasi-compact. -/
instance : CompactSpace (componentOpen V c).toScheme :=
  have h : IsCompact (c.opens : Set V.obj.left) := c.isClopen_opens.isClosed.isCompact
  isCompact_iff_compactSpace.1 h

/-- A connected component is separated. -/
instance : (componentOpen V c).toScheme.IsSeparated := .of_hom (componentOpen V c).ι

/-- A connected component, as an object of the site. -/
def component : SmFtSite 𝒮 := SmFtSite.mk' ((componentOpen V c).ι ≫ V.obj.hom)

/-- The inclusion of a connected component. -/
def componentι : V.component c ⟶ V := SmFtSite.homMk (componentOpen V c).ι rfl

/-- The inclusion of a connected component is an open immersion. -/
instance : IsOpenImmersion (V.componentι c).hom.left :=
  inferInstanceAs (IsOpenImmersion (componentOpen V c).ι)

/-- The inclusion of a connected component is a monomorphism of the site. -/
instance : Mono (V.componentι c) where
  right_cancellation _ _ h := SmFtSite.hom_ext ((cancel_mono (V.componentι c).hom.left).1
    (congrArg (fun t ↦ t.hom.left) h))

/-- The points of a component. -/
lemma mem_range_componentι (x : V.obj.left) :
    x ∈ Set.range (V.componentι c).hom.left ↔ ConnectedComponents.mk x = c := by
  change x ∈ Set.range (componentOpen V c).ι ↔ _
  rw [Scheme.Opens.range_ι]
  exact ConnectedComponents.mem_opens

/-- The component of a point of `V_c`. -/
lemma mk_componentι (x : (component V c).obj.left) :
    ConnectedComponents.mk ((V.componentι c).hom.left x) = c :=
  (V.mem_range_componentι c _).1 ⟨x, rfl⟩

/-- A component has a point. -/
instance : Nonempty (component V c).obj.left := by
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, -⟩ := (V.mem_range_componentι c x).2 hx
  exact ⟨y⟩

variable {V}

/-- The map of connected components of a morphism of the site. -/
def mapComponents {V' : SmFtSite 𝒮} (f : V' ⟶ V) :
    ConnectedComponents V'.obj.left → ConnectedComponents V.obj.left :=
  f.hom.left.continuous.connectedComponentsMap

/-- The map that a morphism induces on a connected component. -/
def componentMap {V' : SmFtSite 𝒮} (f : V' ⟶ V) (c : ConnectedComponents V'.obj.left) :
    V'.component c ⟶ V.component (mapComponents f c) :=
  have h : Set.range (V'.componentι c ≫ f).hom.left ⊆
      Set.range (V.componentι (mapComponents f c)).hom.left := by
    rintro _ ⟨x, rfl⟩
    rw [mem_range_componentι]
    exact congrArg (mapComponents f) (V'.mk_componentι c x)
  SmFtSite.homMk (IsOpenImmersion.lift (V.componentι (mapComponents f c)).hom.left
    (V'.componentι c ≫ f).hom.left h) (by
      have h₁ := IsOpenImmersion.lift_fac (V.componentι (mapComponents f c)).hom.left
        (V'.componentι c ≫ f).hom.left h
      refine Eq.trans (Category.assoc _ _ _).symm ?_
      exact (congrArg (· ≫ V.obj.hom) h₁).trans
        ((V'.componentι c ≫ f).hom.w.trans (Category.comp_id _)))

/-- The induced map on a component is compatible with the inclusions. -/
lemma componentMap_ι {V' : SmFtSite 𝒮} (f : V' ⟶ V) (c : ConnectedComponents V'.obj.left) :
    componentMap f c ≫ V.componentι (mapComponents f c) = V'.componentι c ≫ f :=
  SmFtSite.hom_ext (IsOpenImmersion.lift_fac _ _ _)

/-- A map between components over `f` is a map to the component given by `f`. -/
lemma eq_mapComponents {V' : SmFtSite 𝒮} (f : V' ⟶ V) {c : ConnectedComponents V'.obj.left}
    {d : ConnectedComponents V.obj.left} (m : V'.component c ⟶ V.component d)
    (h : m ≫ V.componentι d = V'.componentι c ≫ f) : d = mapComponents f c := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (component V' c).obj.left)
  have h₁ : (V.componentι d).hom.left (m.hom.left x) = f.hom.left ((V'.componentι c).hom.left x) :=
    congrArg (fun t ↦ t.hom.left x) h
  rw [← V.mk_componentι d (m.hom.left x), h₁]
  exact congrArg (mapComponents f) (V'.mk_componentι c x)

/-- The components of `V` are a disjoint cover. -/
lemma isDisjointCover_componentι (V : SmFtSite 𝒮) : SPsh.IsDisjointCover V.componentι where
  isOpenImmersion c := inferInstance
  eq_of_eq {c d} x y h := by rw [← V.mk_componentι c x, ← V.mk_componentι d y, h]
  exists_eq x := ⟨ConnectedComponents.mk x, (V.mem_range_componentι _ x).2 rfl⟩

end SmFtSite

/-- A component of a composite with a map to a product. -/
lemma comp_piLift_π {ι : Type u} {X Z : SSet.{u}} {Y : ι → SSet.{u}} (f : X ⟶ Z) (g : ∀ c, Z ⟶ Y c)
    (c : ι) : (f ≫ Pi.lift g) ≫ Pi.π Y c = f ≫ g c := by simp

namespace SPsh

open SmFtSite

variable (R : SPsh (Spec (CommRingCat.of k)))

/-- The restriction to a component, along any map over `f`. -/
lemma π_comp_componentMap {V V' : SmFtSite 𝒮} (f : V' ⟶ V) {c : ConnectedComponents V'.obj.left}
    {d : ConnectedComponents V.obj.left} (m : V'.component c ⟶ V.component d)
    (h : m ≫ V.componentι d = V'.componentι c ≫ f) :
    Pi.π (fun c ↦ R.obj (op (component V c))) (mapComponents f c) ≫ R.map (componentMap f c).op =
      Pi.π (fun c ↦ R.obj (op (component V c))) d ≫ R.map m.op := by
  obtain rfl := eq_mapComponents f m h
  rw [(cancel_mono (V.componentι _)).1 (h.trans (componentMap_ι f c).symm)]

/-- *The product of the values on the connected components.* -/
def componentsPresheaf : SPsh 𝒮 where
  obj V := ∏ᶜ fun c ↦ R.obj (op (V.unop.component c))
  map {V V'} f := Pi.lift fun c ↦ Pi.π (fun c ↦ R.obj (op (V.unop.component c)))
    (mapComponents f.unop c) ≫ R.map (componentMap f.unop c).op
  map_id V := by
    refine Pi.hom_ext _ _ fun c ↦ (limit.lift_π _ _).trans ?_
    refine (R.π_comp_componentMap (𝟙 V.unop) (𝟙 _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)).trans ?_
    rw [op_id, R.map_id, Category.comp_id, Category.id_comp]
  map_comp {V V' V''} f g := by
    refine Pi.hom_ext _ _ fun c ↦ (limit.lift_π _ _).trans ?_
    refine (R.π_comp_componentMap (g.unop ≫ f.unop)
      (componentMap g.unop c ≫ componentMap f.unop _) ?_).trans ?_
    · rw [Category.assoc, componentMap_ι, ← Category.assoc, componentMap_ι, Category.assoc]
    · rw [op_comp, R.map_comp]
      refine Eq.symm ((comp_piLift_π _ _ c).trans ?_)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R.map (componentMap g.unop c).op)
        (limit.lift_π _ (Discrete.mk (mapComponents g.unop c)))).trans (Category.assoc _ _ _))

/-- *The restrictions to the connected components.* -/
def toComponents : R ⟶ R.componentsPresheaf where
  app V := Pi.lift fun c ↦ R.map (V.unop.componentι c).op
  naturality V V' f := by
    refine Pi.hom_ext _ _ fun c ↦ ?_
    refine (comp_piLift_π _ _ c).trans (Eq.symm ((comp_piLift_π _ _ c).trans ?_))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R.map (componentMap f.unop c).op)
      (limit.lift_π _ (Discrete.mk (mapComponents f.unop c)))).trans ?_)
    refine (R.map_comp _ _).symm.trans (Eq.trans ?_ (R.map_comp _ _))
    exact congrArg (fun t ↦ R.map t.op) (componentMap_ι f.unop c)

variable {R}

/-- The values of the product over the components are Kan complexes. -/
lemma IsMotivicFibrant.kanComplex_componentsPresheaf (hR : IsMotivicFibrant R)
    (V : (SmFtSite 𝒮)ᵒᵖ) : KanComplex (R.componentsPresheaf.obj V) :=
  (hR.isWeakHomotopyEquivalence_pi _ _ (isDisjointCover_componentι V.unop)).1

/-- *The restriction to the connected components is a weak homotopy equivalence* for a motivically
fibrant presheaf. -/
theorem IsMotivicFibrant.isWeakHomotopyEquivalence_toComponents (hR : IsMotivicFibrant R)
    (V : (SmFtSite 𝒮)ᵒᵖ) : IsWeakHomotopyEquivalence (R.toComponents.app V) :=
  (hR.isWeakHomotopyEquivalence_pi _ _ (isDisjointCover_componentι V.unop)).2

end SPsh

end AtlasOfSpheres

end
