import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.KanComplex.MayerVietoris
import AtlasOfSpheres.Theory.Motivic.AffinePoints
import AtlasOfSpheres.Theory.Motivic.MotivicFibrantCoproduct
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopySet
import AtlasOfSpheres.Theory.Simplicial.WeakEquivalenceBijective

/-!
# Mayer–Vietoris for maps from a distinguished square

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Let `W` be a presheaf of Kan complexes with a base point, and `D` a distinguished square
$`U \to X \leftarrow V` with corner $`U \times_X V`. The maps to `W` from the homotopy pushout of
the square (`hoPushout D`) are a pullback along a Kan fibration (`isPullback_hoPushout`). If maps to
`W` see the comparison map $`\mathrm{hoPushout}(D) \to X` as a weak equivalence, the homotopy groups
of the values of `W` have

* a boundary $`\pi_{n+1}(U \times_X V) \to \pi_n(X)` (`sqδ`), natural in the square
  (`sqδ_natural`) and trivial on classes from `U` (`sqδ_left`);
* exactness: a class with trivial boundary is a product of classes from `U` and `V`
  (`exists_mul_of_sqδ_eq`);
* gluing (`exists_glue_sq`).

The statements on simplicial sets are in `KanComplex/MayerVietoris.lean`.

## Generality

The base is quasi-compact and separated, so that $`y S` is a terminal object with which the base
points are chosen (`mapsPt`). The squares are all distinguished squares, not only those of two
opens.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial
  HomotopicalAlgebra SSet SSet.KanComplex SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

open Steinberg

variable {S : Scheme.{u}}

namespace SPsh

/-! ## Base points of the simplicial sets of maps -/

section Points
variable [CompactSpace S] [S.IsSeparated] {W : SPsh S} (y : W.BasePoint)

omit [CompactSpace S] [S.IsSeparated] in
/-- There is one map of the site to the base. -/
lemma toBase_unique [CompactSpace S] [S.IsSeparated] {U : SmFtSite S} (f g : U ⟶ base S) :
    f = g := by
  have h (f : U ⟶ base S) : f.hom.left = U.str :=
    (Category.comp_id _).symm.trans (MorphismProperty.Over.w f.hom)
  exact SmFtSite.hom_ext ((h f).trans (h g).symm)

variable (S) in

/-- The presheaf represented by the base is terminal. -/
def isTerminalRepBase : IsTerminal ((rep S).obj (base S)) :=
  IsTerminal.ofUniqueHom
    (fun A ↦
      { app := fun V ↦
          { app := fun _ ↦ TypeCat.ofHom fun _ ↦ toBase S V.unop
            naturality := fun _ _ _ ↦ rfl }
        naturality := fun V V' f ↦ by
          ext n x
          exact toBase_unique _ _ })
    fun A m ↦ by
      ext V n x
      exact toBase_unique _ _

/-- The base point of `Map(A, W)`: the constant map to the base point of `W`. -/
def mapsPt (A : SPsh S) : ((maps W).obj (op A)) _⦋0⦌ :=
  ((maps W).map ((isTerminalRepBase S).from A).op).app _
    ((repIso W (base S)).inv.app _ (y.pt (op (base S))))

/-- Restriction along a map preserves the constant maps to the base point. -/
lemma map_mapsPt {A B : SPsh S} (f : A ⟶ B) :
    ((maps W).map f.op).app _ (mapsPt y B) = mapsPt y A := by
  have h : (maps W).map ((isTerminalRepBase S).from B).op ≫ (maps W).map f.op =
      (maps W).map ((isTerminalRepBase S).from A).op := by
    rw [← Functor.map_comp, ← op_comp, (isTerminalRepBase S).comp_from]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _

/-- The comparison of `Map(y U, W)` with `W(U)` preserves the base points. -/
lemma repIso_mapsPt (U : SmFtSite S) :
    (repIso W U).hom.app _ (mapsPt y ((rep S).obj U)) = y.pt (op U) := by
  have e : (isTerminalRepBase S).from ((rep S).obj U) = (rep S).map (toBase S U) :=
    (isTerminalRepBase S).hom_ext _ _
  have h : (repIso W (base S)).inv ≫ (maps W).map ((isTerminalRepBase S).from ((rep S).obj U)).op ≫
      (repIso W U).hom = W.map (toBase S U).op := by
    rw [e, map_repIso_hom, Iso.inv_hom_id_assoc]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) _).trans (y.map_pt _)

end Points

/-! ## Functoriality of the homotopy pushout -/

/-- The cylinder of a map. -/
def cylMap {A A' : SPsh S} (a : A ⟶ A') : cyl A ⟶ cyl A' := a ▷ _

/-- The cylinder of an isomorphism is an isomorphism. -/
instance {A A' : SPsh S} (a : A ⟶ A') [IsIso a] : IsIso (cylMap a) := by
  have h : ∀ {B C : SPsh S} (f : A ⟶ B) (g : B ⟶ C), cylMap f ≫ cylMap g = cylMap (f ≫ g) :=
    fun f g ↦ (MonoidalCategory.comp_whiskerRight f g _).symm
  have h' : ∀ {B C : SPsh S} (f : A' ⟶ B) (g : B ⟶ C), cylMap f ≫ cylMap g = cylMap (f ≫ g) :=
    fun f g ↦ (MonoidalCategory.comp_whiskerRight f g _).symm
  have h₁ (B : SPsh S) : cylMap (𝟙 B) = 𝟙 _ := MonoidalCategory.id_whiskerRight _ _
  exact ⟨cylMap (inv a), by rw [h, IsIso.hom_inv_id, h₁], by rw [h', IsIso.inv_hom_id, h₁]⟩

/-- The ends of the cylinder are natural. -/
lemma cylι_map {A A' : SPsh S} (a : A ⟶ A') (i : Fin 2) :
    a ≫ cylι A' i = cylι A i ≫ cylMap a := by
  ext V n x
  rfl

/-- The projection of the cylinder is natural. -/
lemma cylMap_π {A A' : SPsh S} (a : A ⟶ A') : cylMap a ≫ cylπ A' = cylπ A ≫ a := by
  ext V n x
  rfl

section
variable {A B A' B' : SPsh S} {s : A ⟶ B} {s' : A' ⟶ B'} (a : A ⟶ A') (b : B ⟶ B')
    (h : a ≫ s' = s ≫ b)

/-- The map of mapping cylinders of a commutative square. -/
def mapCylMap : mapCyl s ⟶ mapCyl s' :=
  pushout.map _ _ _ _ (cylMap a) b a (cylι_map a 1) h

/-- `mapCylMap` on the cylinder. -/
lemma mapCylInl_map : mapCylInl s ≫ mapCylMap a b h = cylMap a ≫ mapCylInl s' :=
  pushout.inl_desc _ _ _

/-- `mapCylMap` on the target. -/
lemma mapCylInr_map : mapCylInr s ≫ mapCylMap a b h = b ≫ mapCylInr s' :=
  pushout.inr_desc _ _ _

/-- `mapCylMap` on the free end. -/
lemma mapCylι_map : mapCylι s ≫ mapCylMap a b h = a ≫ mapCylι s' := by
  rw [← mapCylι_eq, ← mapCylι_eq, Category.assoc, mapCylInl_map, ← Category.assoc,
    ← cylι_map, Category.assoc]

/-- The projection of the mapping cylinder is natural. -/
lemma mapCylMap_π : mapCylMap a b h ≫ mapCylπ s' = mapCylπ s ≫ b := by
  refine pushout.hom_ext ?_ ?_
  · change mapCylInl s ≫ _ = mapCylInl s ≫ _
    rw [← Category.assoc, mapCylInl_map, Category.assoc, mapCylInl_π, ← Category.assoc, cylMap_π,
      ← Category.assoc, mapCylInl_π, Category.assoc, Category.assoc, h]
  · change mapCylInr s ≫ _ = mapCylInr s ≫ _
    rw [← Category.assoc, mapCylInr_map, Category.assoc, mapCylInr_π, ← Category.assoc,
      mapCylInr_π, Category.comp_id, Category.id_comp]

/-- The map of mapping cylinders of an isomorphism of arrows is an isomorphism. -/
lemma isIso_mapCylMap [IsIso a] [IsIso b] : IsIso (mapCylMap a b h) :=
  @pushout.map_isIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cylMap a) b a (cylι_map a 1) h
    inferInstance inferInstance inferInstance

end

/-- A map of distinguished squares. -/
structure SquareMap (D D' : SmFtSite.DistSquare S) where
  /-- The map of the schemes that are covered. -/
  fX : D.X ⟶ D'.X
  /-- The map of the opens `U`. -/
  fU : D.U ⟶ D'.U
  /-- The map of the étale neighbourhoods `V`. -/
  fV : D.V ⟶ D'.V
  /-- The map of the corners. -/
  fW : D.W ⟶ D'.W
  hU : fU ≫ D'.j = D.j ≫ fX
  hV : fV ≫ D'.p = D.p ≫ fX
  hWU : fW ≫ D'.wu = D.wu ≫ fU
  hWV : fW ≫ D'.wv = D.wv ≫ fV

section
variable {D D' : SmFtSite.DistSquare S} (f : SquareMap D D')

/-- The map of the mapping cylinders of the maps $`U \times_X V \to U`. -/
def cylOf : mapCyl ((rep S).map D.wu) ⟶ mapCyl ((rep S).map D'.wu) :=
  mapCylMap ((rep S).map f.fW) ((rep S).map f.fU) (by
    rw [← Functor.map_comp, ← Functor.map_comp, f.hWU])

/-- The map of homotopy pushouts of a map of squares. -/
def hoMap : hoPushout D ⟶ hoPushout D' :=
  pushout.map _ _ _ _ (cylOf f) ((rep S).map f.fV) ((rep S).map f.fW)
    (mapCylι_map _ _ _).symm (by rw [← Functor.map_comp, ← Functor.map_comp, f.hWV])

/-- `hoMap` on the mapping cylinder. -/
lemma hoInl_hoMap : hoInl D ≫ hoMap f = cylOf f ≫ hoInl D' := pushout.inl_desc _ _ _

/-- `hoMap` on `V`. -/
lemma hoInr_hoMap : hoInr D ≫ hoMap f = (rep S).map f.fV ≫ hoInr D' := pushout.inr_desc _ _ _

/-- The comparison map of the homotopy pushout is natural in the square. -/
lemma hoMap_π : hoMap f ≫ hoPushoutπ D' = hoPushoutπ D ≫ (rep S).map f.fX := by
  refine pushout.hom_ext ?_ ?_
  · change hoInl D ≫ _ = hoInl D ≫ _
    rw [← Category.assoc, hoInl_hoMap, Category.assoc, hoInl_π, ← Category.assoc, cylOf,
      mapCylMap_π, ← Category.assoc, hoInl_π, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp, f.hU]
  · change hoInr D ≫ _ = hoInr D ≫ _
    rw [← Category.assoc, hoInr_hoMap, Category.assoc, hoInr_π, ← Category.assoc, hoInr_π,
      ← Functor.map_comp, ← Functor.map_comp, f.hV]

/-- An isomorphism of squares gives an isomorphism of homotopy pushouts. -/
lemma isIso_hoMap [IsIso f.fU] [IsIso f.fV] [IsIso f.fW] : IsIso (hoMap f) := by
  have : IsIso (cylOf f) := isIso_mapCylMap _ _ _
  have hU : IsIso ((rep S).map f.fV) := inferInstance
  have hW : IsIso ((rep S).map f.fW) := inferInstance
  exact @pushout.map_isIso _ _ _ _ _ _ _ _ _ _ _ _ _ _ (cylOf f) ((rep S).map f.fV)
    ((rep S).map f.fW) (mapCylι_map _ _ _).symm
    (by rw [← Functor.map_comp, ← Functor.map_comp, f.hWV]) this hU hW

end

/-! ## Mayer–Vietoris -/

section MayerVietoris
variable [CompactSpace S] [S.IsSeparated] {W : SPsh S} (y : W.BasePoint)
  [hW : ∀ V, KanComplex (W.obj V)]

variable (W) in

/-- The presheaf `V ↦ Map(y V, W)`, which is `W` up to the isomorphism `repIso`. -/
def mapsRep : SPsh S := (rep S).op ⋙ maps W

/-- The values of `mapsRep W` are Kan complexes. -/
instance (V : (SmFtSite S)ᵒᵖ) : KanComplex ((mapsRep W).obj V) :=
  kanComplex_maps_rep (fun U ↦ hW (op U)) V.unop

/-- The maps from a representable presheaf to `W` form a Kan complex. -/
instance (U : SmFtSite S) : KanComplex ((maps W).obj (op ((rep S).obj U))) :=
  kanComplex_maps_rep (fun U ↦ hW (op U)) U

/-- The base point of `mapsRep W`: the constant maps to the base point. -/
def mapsRepPt : (mapsRep W).BasePoint where
  pt V := mapsPt y ((rep S).obj V.unop)
  map_pt f := map_mapsPt y ((rep S).map f.unop)

variable (D : SmFtSite.DistSquare S)

omit [CompactSpace S] [S.IsSeparated] in
/-- Restriction of maps from the mapping cylinder to its free end is a Kan fibration. -/
instance : Fibration ((maps W).map (mapCylι ((rep S).map D.wu)).op) := fibration_map_mapCylι _

omit [CompactSpace S] [S.IsSeparated] in
/-- Restriction of maps from the homotopy pushout to `V` is a Kan fibration. -/
instance : Fibration ((maps W).map (hoInr D).op) :=
  have h := (fibration_iff _).1 (inferInstanceAs
    (Fibration ((maps W).map (mapCylι ((rep S).map D.wu)).op)))
  (fibration_iff _).2 (MorphismProperty.of_isPullback (isPullback_hoPushout D) h)

omit [CompactSpace S] [S.IsSeparated] in
/-- The maps from the homotopy pushout to `W` form a Kan complex. -/
instance : KanComplex ((maps W).obj (op (hoPushout D))) :=
  isFibrant_of_fibration ((maps W).map (hoInr D).op)

omit [CompactSpace S] [S.IsSeparated] in
/-- The maps from the mapping cylinder to `W` form a Kan complex. -/
instance : KanComplex ((maps W).obj (op (mapCyl ((rep S).map D.wu)))) :=
  isFibrant_of_fibration ((maps W).map (mapCylι ((rep S).map D.wu)).op)

/-- The boundary with values in the homotopy groups of the maps from the homotopy pushout. -/
def hoδ (n : ℕ) (w : π (n + 1) ((maps W).obj (op ((rep S).obj D.W))) (mapsPt y _)) :
    π n ((maps W).obj (op (hoPushout D))) (mapsPt y _) :=
  pullbackδ (isPullback_hoPushout D) (map_mapsPt y _) (map_mapsPt y _) (map_mapsPt y _)
    (map_mapsPt y _) n w

variable (hD : IsWeakHomotopyEquivalence ((maps W).map (hoPushoutπ D).op))

/-- *The boundary* $`\pi_{n+1}(U \times_X V) \to \pi_n(X)` of a distinguished square, when maps to
`W` see the comparison map of the homotopy pushout as a weak equivalence. -/
def sqδ (n : ℕ) (w : π (n + 1) ((maps W).obj (op ((rep S).obj D.W))) (mapsPt y _)) :
    π n ((maps W).obj (op ((rep S).obj D.X))) (mapsPt y _) :=
  (Equiv.ofBijective _ (bijective_π_map ((maps W).map (hoPushoutπ D).op) n
    (map_mapsPt y _))).symm (hoδ y D n w)

/-- The boundary `sqδ`, restricted to the homotopy pushout, is `hoδ`. -/
lemma map_sqδ (n : ℕ) (w : π (n + 1) ((maps W).obj (op ((rep S).obj D.W))) (mapsPt y _)) :
    π.map ((maps W).map (hoPushoutπ D).op) (map_mapsPt y _) (sqδ y D hD n w) = hoδ y D n w :=
  (Equiv.ofBijective _ (bijective_π_map ((maps W).map (hoPushoutπ D).op) n
    (map_mapsPt y _))).apply_symm_apply _

omit hW in

/-- Restriction on homotopy groups along a composite. -/
lemma maps_π_comp {A B C : SPsh S} (f : A ⟶ B) (g : B ⟶ C) {n : ℕ}
    (a : π n ((maps W).obj (op C)) (mapsPt y C)) :
    π.map ((maps W).map f.op) (map_mapsPt y f) (π.map ((maps W).map g.op) (map_mapsPt y g) a) =
      π.map ((maps W).map (f ≫ g).op) (map_mapsPt y _) a := by
  rw [π.map_map]
  exact pi_map_congr (by rw [← Functor.map_comp, ← op_comp]) _ _

/-- The boundary is natural in the square. -/
lemma sqδ_natural {D D' : SmFtSite.DistSquare S} (f : SquareMap D D')
    (hD : IsWeakHomotopyEquivalence ((maps W).map (hoPushoutπ D).op))
    (hD' : IsWeakHomotopyEquivalence ((maps W).map (hoPushoutπ D').op)) (n : ℕ)
    (w : π (n + 1) ((maps W).obj (op ((rep S).obj D'.W))) (mapsPt y _)) :
    sqδ y D hD n (π.map ((maps W).map ((rep S).map f.fW).op) (map_mapsPt y _) w) =
      π.map ((maps W).map ((rep S).map f.fX).op) (map_mapsPt y _) (sqδ y D' hD' n w) := by
  apply injective_π_map ((maps W).map (hoPushoutπ D).op) n (map_mapsPt y _)
  rw [map_sqδ, maps_π_comp]
  have e : hoPushoutπ D ≫ (rep S).map f.fX = hoMap f ≫ hoPushoutπ D' := (hoMap_π f).symm
  have h := maps_π_comp y (hoMap f) (hoPushoutπ D') (sqδ y D' hD' n w)
  rw [map_sqδ] at h
  have h' : π.map ((maps W).map (hoPushoutπ D ≫ (rep S).map f.fX).op) (map_mapsPt y _)
      (sqδ y D' hD' n w) = π.map ((maps W).map (hoMap f ≫ hoPushoutπ D').op) (map_mapsPt y _)
      (sqδ y D' hD' n w) := pi_map_congr (by rw [e]) _ _
  rw [h', ← h]
  refine (pullbackδ_natural _ _ _ _ _ _ _ _ _ _ ((maps W).map (hoMap f).op)
    ((maps W).map (cylOf f).op) ((maps W).map ((rep S).map f.fV).op)
    ((maps W).map ((rep S).map f.fW).op) ?_ ?_ ?_ (map_mapsPt y _) (map_mapsPt y _)
    (map_mapsPt y _) (map_mapsPt y _) n w).symm
  · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hoInl_hoMap]
  · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, hoInr_hoMap]
  · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun t ↦ (maps W).map (Quiver.Hom.op t)) (mapCylι_map _ _ _)

omit hW in

/-- Restriction from `U` to the corner factors through the mapping cylinder. -/
lemma map_wu_eq (n : ℕ) (u : π n ((maps W).obj (op ((rep S).obj D.U))) (mapsPt y _)) :
    π.map ((maps W).map ((rep S).map D.wu).op) (map_mapsPt y _) u =
      π.map ((maps W).map (mapCylι ((rep S).map D.wu)).op) (map_mapsPt y _)
        (π.map ((maps W).map (mapCylπ ((rep S).map D.wu)).op) (map_mapsPt y _) u) := by
  rw [maps_π_comp]
  exact pi_map_congr (by rw [mapCylι_π]) _ _

/-- The boundary `hoδ` of the trivial class is trivial. -/
lemma hoδ_one (n : ℕ) : hoδ y D n (1 : π (n + 1) _ _) = 1 := by
  rw [hoδ, pullbackδ, HomotopySequence.δ_one, π.map_one]

/-- The boundary of a class that comes from `U` is trivial. -/
lemma sqδ_left (n : ℕ) (u : π (n + 1) ((maps W).obj (op ((rep S).obj D.U))) (mapsPt y _)) :
    sqδ y D hD n (π.map ((maps W).map ((rep S).map D.wu).op) (map_mapsPt y _) u) =
      sqδ y D hD n 1 := by
  apply injective_π_map ((maps W).map (hoPushoutπ D).op) n (map_mapsPt y _)
  rw [map_sqδ, map_sqδ, hoδ_one, map_wu_eq, hoδ]
  exact pullbackδ_map _ _ _ _ _ _ _

/-- *Exactness*: a class on the corner with trivial boundary is the product of a class from `U` and
a class from `V`. -/
lemma exists_mul_of_sqδ_eq (n : ℕ)
    (w : π (n + 1) ((maps W).obj (op ((rep S).obj D.W))) (mapsPt y _))
    (h : sqδ y D hD n w = sqδ y D hD n 1) :
    ∃ u v, w = π.map ((maps W).map ((rep S).map D.wu).op) (map_mapsPt y _) u *
      π.map ((maps W).map ((rep S).map D.wv).op) (map_mapsPt y _) v := by
  have h' := congrArg (π.map ((maps W).map (hoPushoutπ D).op) (map_mapsPt y _)) h
  rw [map_sqδ, map_sqδ, hoδ_one] at h'
  obtain ⟨a, v, hw⟩ := exists_mul_of_pullbackδ_eq_one _ _ _ _ _ n w h'
  have := isWeakHomotopyEquivalence_map_mapCylπ (W := W) ((rep S).map D.wu)
  obtain ⟨u, rfl⟩ := (bijective_π_map ((maps W).map (mapCylπ ((rep S).map D.wu)).op)
    (n + 1) (map_mapsPt y _)).2 a
  exact ⟨u, v, by rw [map_wu_eq]; exact hw⟩

include hD in
/-- *Gluing*: classes on `U` and `V` that agree on the corner come from a class on `X`. -/
lemma exists_glue_sq (n : ℕ) (u : π (n + 1) ((maps W).obj (op ((rep S).obj D.U))) (mapsPt y _))
    (v : π (n + 1) ((maps W).obj (op ((rep S).obj D.V))) (mapsPt y _))
    (h : π.map ((maps W).map ((rep S).map D.wu).op) (map_mapsPt y _) u =
      π.map ((maps W).map ((rep S).map D.wv).op) (map_mapsPt y _) v) :
    ∃ x, π.map ((maps W).map ((rep S).map D.j).op) (map_mapsPt y _) x = u ∧
      π.map ((maps W).map ((rep S).map D.p).op) (map_mapsPt y _) x = v := by
  rw [map_wu_eq] at h
  obtain ⟨x', h₁, h₂⟩ := exists_of_map_eq (isPullback_hoPushout D) (map_mapsPt y _)
    (map_mapsPt y _) (map_mapsPt y _) (map_mapsPt y _) n _ _ h
  obtain ⟨x, rfl⟩ := (bijective_π_map ((maps W).map (hoPushoutπ D).op) (n + 1)
    (map_mapsPt y _)).2 x'
  have := isWeakHomotopyEquivalence_map_mapCylπ (W := W) ((rep S).map D.wu)
  rw [maps_π_comp] at h₁ h₂
  refine ⟨x, ?_, ?_⟩
  · apply injective_π_map ((maps W).map (mapCylπ ((rep S).map D.wu)).op) (n + 1)
      (map_mapsPt y _)
    rw [maps_π_comp, ← h₁]
    exact pi_map_congr (by rw [hoInl_π]) _ _
  · rw [← h₂]
    exact pi_map_congr (by rw [hoInr_π]) _ _

end MayerVietoris

end SPsh

end AtlasOfSpheres
