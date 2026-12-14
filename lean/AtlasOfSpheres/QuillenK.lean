import TauCeti.CategoryTheory.Exact.QConstruction.Functor
import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv
import TauCeti.CategoryTheory.GrothendieckGroup.Exact
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Quillen's K-groups of an exact category

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

TauCeti has Quillen's category `Q(E)` of an exact category (`ExactStructure.QConstruction`, with
the functor of an exact functor), the classifying space of a category and the homotopy groups
with their change of base point. This file puts them together:

* `QuillenK E n` is `K_n(E) = π_{n+1}(BQ(E), [0])`, written additively: a group for every `n`,
  an abelian group for `n ≥ 1` (the instance is on `QuillenK E (n + 1)`).
* `QuillenK.map hF n` is the map of an exact functor `F`. The functor `Q(F)` sends the base
  point `[0]` to `[F 0]`, so the map is followed by the change of base point along the edge of
  the isomorphism `F 0 ≅ 0`.
* `QuillenK.map_id`, `QuillenK.map_comp`: functoriality. `QuillenK.map_congr`: naturally
  isomorphic exact functors induce the same map, so a pseudofunctor into exact categories (such as
  pullback of vector bundles) gives a functor into groups. `QuillenK.mapEquiv`: an equivalence
  of exact categories induces an isomorphism.

The proofs rest on three statements about `π_N(BA, [a])` for a category `A`
(`classifyingPiMap_id`, `classifyingPiMap_comp`, `classifyingPiMap_natTrans`) and on the fact
that `Q(E)` has at most one arrow into the zero object, which makes every choice of the
isomorphism `F 0 ≅ 0` irrelevant.

Not here:

* that `K_0(E)` is abelian and is the Grothendieck group of `E` (Quillen's Theorem 1): stated as
  the `Prop` `QuillenK.ZeroIsGrothendieckGroup`, neither proved nor assumed;
* functors between categories in different universes (`E` and `E'` live in the same ones here);
* any computation of a K-group, and every theorem of higher K-theory (additivity, resolution,
  dévissage, localization).

The definition `K_n(E) = π_{n+1}(BQ(E), 0)` and Theorem 1 are Quillen's (*Higher algebraic
K-theory: I*, Lecture Notes in Mathematics 341, 1973, §2); the paper was not reread for this
file, the references are those of TauCeti's `QConstruction` file and my memory of the paper.
-/

open CategoryTheory CategoryTheory.Limits TauCeti TauCeti.CategoryTheory
open TauCeti.CategoryTheory.classifyingSpace
open scoped Topology ZeroObject

namespace AtlasOfSpheres

universe w v u

/-! ## Homotopy groups of classifying spaces, at vertices -/

section ClassifyingSpace

variable {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
variable {A B B' : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} B']

omit [DecidableEq N] [Nonempty N] in
/-- Transport along a path whose source was rewritten. -/
theorem transport_cast_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : C(X, Y)) {x : X} {y z : Y} (h : F x = y) (P : Path y z) (a : HomotopyGroup N X x) :
    homotopyGroupTransport (P.cast h rfl) (HomotopyGroup.map F rfl a) =
      homotopyGroupTransport P (HomotopyGroup.map F h a) := by
  subst h
  rfl

/-- The map `π_N(BA, [a]) → π_N(BB, [b])` of a functor `Φ : A ⥤ B` and an arrow
`f : Φ a ⟶ b`: the map induced by `BΦ`, then the change of base point along the edge of `f`. -/
noncomputable def classifyingPiMap (Φ : A ⥤ B) {a : A} {b : B} (f : Φ.obj a ⟶ b) :
    HomotopyGroup N (classifyingSpace A) (vertex a) →*
      HomotopyGroup N (classifyingSpace B) (vertex b) :=
  (homotopyGroupMulEquivOfPath (edge f)).toMonoidHom.comp
    (HomotopyGroup.mapHom Φ.classifyingSpaceMap.hom (Φ.classifyingSpaceMap_vertex a))

theorem classifyingPiMap_apply (Φ : A ⥤ B) {a : A} {b : B} (f : Φ.obj a ⟶ b)
    (x : HomotopyGroup N (classifyingSpace A) (vertex a)) :
    classifyingPiMap Φ f x =
      homotopyGroupTransport (edge f)
        (HomotopyGroup.map Φ.classifyingSpaceMap.hom (Φ.classifyingSpaceMap_vertex a) x) := by
  simp [classifyingPiMap]

/-- The identity functor and the identity arrow give the identity. -/
theorem classifyingPiMap_id (a : A) :
    classifyingPiMap (N := N) (𝟭 A) (𝟙 a) = MonoidHom.id _ := by
  ext x
  rw [classifyingPiMap_apply,
    show edge (𝟙 a : (𝟭 A).obj a ⟶ a) = Path.refl (vertex a) from edge_id a]
  refine (congrFun homotopyGroupTransport_refl _).trans ?_
  exact (HomotopyGroup.map_congr (by rw [Functor.classifyingSpaceMap_id]; rfl) _ rfl x).trans
    (HomotopyGroup.map_id_apply x)

/-- Composition: the functors compose, and the arrows compose after applying the second
functor to the first arrow. -/
theorem classifyingPiMap_comp (Φ : A ⥤ B) (Ψ : B ⥤ B') {a : A} {b : B} {c : B'}
    (f : Φ.obj a ⟶ b) (g : Ψ.obj b ⟶ c) :
    (classifyingPiMap (N := N) Ψ g).comp (classifyingPiMap Φ f) =
      classifyingPiMap (Φ ⋙ Ψ) (Ψ.map f ≫ g) := by
  ext x
  rw [MonoidHom.comp_apply, classifyingPiMap_apply, classifyingPiMap_apply,
    classifyingPiMap_apply]
  rw [map_homotopyGroupTransport_of_homotopic Ψ.classifyingSpaceMap.hom (edge f)
      (Ψ.classifyingSpaceMap_vertex b)
      (P := (edge (Ψ.map f)).cast (Ψ.classifyingSpaceMap_vertex _) rfl)
      (by rw [map_edge]; exact Path.Homotopic.refl _),
    transport_cast_map, HomotopyGroup.map_comp_apply,
    ← homotopyGroupTransport_congr (edge_trans_homotopic (Ψ.map f) g),
    homotopyGroupTransport_trans]
  refine congrArg _ (congrArg _ ?_)
  exact HomotopyGroup.map_congr (by rw [Functor.classifyingSpaceMap_comp]; rfl) _ _ x

/-- A natural transformation `η : Φ ⟶ Φ'` changes nothing: the homotopy `Bη` moves the base
point along the edge of `η.app a`. -/
theorem classifyingPiMap_natTrans {Φ Φ' : A ⥤ B} (η : Φ ⟶ Φ') {a : A} {b : B}
    (f : Φ'.obj a ⟶ b) :
    classifyingPiMap (N := N) Φ (η.app a ≫ f) = classifyingPiMap Φ' f := by
  ext x
  rw [classifyingPiMap_apply, classifyingPiMap_apply,
    ← homotopyGroupTransport_congr (edge_trans_homotopic (η.app a) f),
    homotopyGroupTransport_trans, Function.comp_apply]
  refine congrArg _ ?_
  have H := homotopyGroupTransport_map (N := N) η.classifyingSpaceHomotopy
    (Φ.classifyingSpaceMap_vertex a) (Φ'.classifyingSpaceMap_vertex a) x
  rw [← H]
  congr 1
  ext t
  simp

/-- Equal functors: the arrow is carried along the equality. -/
theorem classifyingPiMap_congr {Φ Φ' : A ⥤ B} (h : Φ = Φ') {a : A} {b : B} (f : Φ.obj a ⟶ b) :
    classifyingPiMap (N := N) Φ f = classifyingPiMap Φ' (eqToHom (by rw [h]) ≫ f) := by
  subst h
  simp

end ClassifyingSpace

/-! ## Quillen's K-groups of an exact category -/

section K

open ExactStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- **Quillen's K-groups** of an exact category: `K_n(E) = π_{n+1}(BQ(E), [0])`, written
additively (Quillen, *Higher algebraic K-theory: I*, §2). A group for every `n`, abelian for
`n ≥ 1`. -/
def QuillenK (E : ExactStructure C) (n : ℕ) : Type _ :=
  Additive (π_ (n + 1) (classifyingSpace E.QConstruction) (vertex (QConstruction.mk E 0)))

noncomputable instance (E : ExactStructure C) (n : ℕ) : AddGroup (QuillenK E n) :=
  inferInstanceAs (AddGroup (Additive _))

noncomputable instance (E : ExactStructure C) (n : ℕ) : AddCommGroup (QuillenK E (n + 1)) :=
  inferInstanceAs (AddCommGroup (Additive
    (π_ (n + 1 + 1) (classifyingSpace E.QConstruction) (vertex (QConstruction.mk E 0)))))

/-- In `Q(E)` there is at most one arrow into the zero object. -/
instance (E : ExactStructure C) (Z : E.QConstruction) :
    Subsingleton (Z ⟶ QConstruction.mk E 0) := by
  induction Z using QConstruction.obj_induction with
  | h X =>
    refine ⟨fun f g => ?_⟩
    induction f using QConstruction.hom_induction with
    | h M p hp i hi =>
      induction g using QConstruction.hom_induction with
      | h M' p' hp' i' hi' =>
        have hM : IsZero M := by
          have := hi.mono
          exact IsZero.of_mono i (isZero_zero C)
        have hM' : IsZero M' := by
          have := hi'.mono
          exact IsZero.of_mono i' (isZero_zero C)
        exact QConstruction.homMk_eq_homMk_iff.2
          ⟨hM.iso hM', hM.eq_of_src _ _, hM.eq_of_src _ _⟩

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  {E : ExactStructure C} {E' : ExactStructure D} {F : C ⥤ D} [F.Additive]

/-- The map `K_n(E) → K_n(E')` of an exact functor. -/
noncomputable def QuillenK.map (hF : E.IsConflationExact E' F) (n : ℕ) :
    QuillenK E n →+ QuillenK E' n :=
  MonoidHom.toAdditive
    (classifyingPiMap (QConstruction.map hF) (QConstruction.ofIso F.mapZeroObject).hom)

/-- The identity functor induces the identity. -/
theorem QuillenK.map_id (E : ExactStructure C) (n : ℕ) :
    QuillenK.map (IsConflationExact.id (E := E)) n = AddMonoidHom.id _ := by
  have h := classifyingPiMap_congr (N := Fin (n + 1)) (QConstruction.map_id E)
    (a := QConstruction.mk E 0) (b := QConstruction.mk E 0)
    (QConstruction.ofIso (𝟭 C).mapZeroObject).hom
  exact congrArg MonoidHom.toAdditive (h.trans ((congrArg
    (classifyingPiMap (N := Fin (n + 1)) (𝟭 E.QConstruction) (a := QConstruction.mk E 0)
      (b := QConstruction.mk E 0)) (Subsingleton.elim _ _)).trans (classifyingPiMap_id _)))

/-- A composite of exact functors induces the composite. -/
theorem QuillenK.map_comp {K : Type u} [Category.{v} K] [Preadditive K] [HasZeroObject K]
    [HasBinaryBiproducts K] {E'' : ExactStructure K} {G : D ⥤ K} [G.Additive]
    (hF : E.IsConflationExact E' F) (hG : E'.IsConflationExact E'' G) (n : ℕ) :
    QuillenK.map (hF.comp hG) n = (QuillenK.map hG n).comp (QuillenK.map hF n) := by
  have h := classifyingPiMap_congr (N := Fin (n + 1)) (QConstruction.map_comp hF hG)
    (a := QConstruction.mk E 0) (b := QConstruction.mk E'' 0)
    (QConstruction.ofIso (F ⋙ G).mapZeroObject).hom
  have h2 := classifyingPiMap_comp (N := Fin (n + 1)) (QConstruction.map hF)
    (QConstruction.map hG) (a := QConstruction.mk E 0) (b := QConstruction.mk E' 0)
    (c := QConstruction.mk E'' 0) (QConstruction.ofIso F.mapZeroObject).hom
    (QConstruction.ofIso G.mapZeroObject).hom
  exact congrArg MonoidHom.toAdditive (h.trans ((congrArg
    (classifyingPiMap (N := Fin (n + 1)) (QConstruction.map hF ⋙ QConstruction.map hG)
      (a := QConstruction.mk E 0) (b := QConstruction.mk E'' 0))
    (Subsingleton.elim _ _)).trans h2.symm))

/-- Naturally isomorphic exact functors induce the same map. -/
theorem QuillenK.map_congr {G : C ⥤ D} [G.Additive] (hF : E.IsConflationExact E' F)
    (hG : E.IsConflationExact E' G) (e : F ≅ G) (n : ℕ) :
    QuillenK.map hF n = QuillenK.map hG n := by
  have h := classifyingPiMap_natTrans (N := Fin (n + 1)) (QConstruction.mapNatIso hF hG e).hom
    (a := QConstruction.mk E 0) (b := QConstruction.mk E' 0)
    (QConstruction.ofIso G.mapZeroObject).hom
  exact congrArg MonoidHom.toAdditive ((congrArg _ (Subsingleton.elim _ _)).trans h)

/-- An equivalence of exact categories, exact in both directions, induces an isomorphism of
the K-groups. -/
noncomputable def QuillenK.mapEquiv {G : D ⥤ C} [G.Additive] (hF : E.IsConflationExact E' F)
    (hG : E'.IsConflationExact E G) (η : F ⋙ G ≅ 𝟭 C) (ε : G ⋙ F ≅ 𝟭 D) (n : ℕ) :
    QuillenK E n ≃+ QuillenK E' n where
  toFun := QuillenK.map hF n
  invFun := QuillenK.map hG n
  left_inv x := by
    have h := (QuillenK.map_comp hF hG n).symm.trans
      ((QuillenK.map_congr (hF.comp hG) IsConflationExact.id η n).trans (QuillenK.map_id E n))
    exact DFunLike.congr_fun h x
  right_inv x := by
    have h := (QuillenK.map_comp hG hF n).symm.trans
      ((QuillenK.map_congr (hG.comp hF) IsConflationExact.id ε n).trans (QuillenK.map_id E' n))
    exact DFunLike.congr_fun h x
  map_add' := map_add _

/-- **Quillen's Theorem 1 as a statement**: `K_0(E) = π_1(BQ(E))` is the Grothendieck group
of `E` (*Higher algebraic K-theory I*, §2, Theorem 1). Neither proved nor assumed here; only
the existence of an isomorphism is stated, not Quillen's map. -/
def QuillenK.ZeroIsGrothendieckGroup (E : ExactStructure C) [EssentiallySmall.{w} C] : Prop :=
  Nonempty (QuillenK E 0 ≃+ ExactK0.{w} E)

end K

end AtlasOfSpheres
