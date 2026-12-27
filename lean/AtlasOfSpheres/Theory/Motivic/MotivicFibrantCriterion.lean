import AtlasOfSpheres.ForMathlib.CategoryTheory.Monoidal.ConstFunctor
import AtlasOfSpheres.Theory.Simplicial.MappingObject
import AtlasOfSpheres.Theory.Motivic.MotivicCotensor

/-!
# A criterion for motivic fibrancy

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A simplicial presheaf `W` on the smooth `S`-schemes of finite type with Kan complexes as values has
the right lifting property against the generating maps `motivicJBase S`
(`SPsh.rlp_motivicJBase_of_descent`) if

* `W(∅)` is weakly contractible,
* `W(U) ⟶ W(U × 𝔸¹)` is a weak homotopy equivalence,
* for every distinguished square, `W(X)` is weakly equivalent to the homotopy pullback of
  `W(U) ⟶ W(U ×_X V) ⟵ W(V)` (`SPsh.SquareDescent`: an object with the universal property of
  `W(U) ×_{W(U ×_X V)} W(U ×_X V)^{Δ[1]} ×_{W(U ×_X V)} W(V)`, and a weak homotopy equivalence from
  `W(X)` that is the restriction to `U`, to `V`, and the constant path).

The proof: the pushout product of a map `c` with `∂Δ[n] ⟶ Δ[n]` lifts against `W ⟶ *` exactly when
the boundary inclusion lifts against `Map(c, W)` (`MappingObject.lean`). For the mapping cylinder
inclusion `c` of a localizing map `s`, `Map(c, W)` is the mapping path fibration of `Map(s, W)`,
which is a trivial fibration if `Map(s, W)` is a weak homotopy equivalence (`MappingPath.lean`).
And `Map(y U, W) ≅ W(U)`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen


noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- A map into an iterated pullback. -/
lemma exists_lift_of_isPullback_of_isPullback {𝒞 : Type*} [Category* 𝒞] {T N P E X Y Z : 𝒞}
    {a : P ⟶ E} {b : P ⟶ Y} {e₀ e₁ : E ⟶ X} {f : Y ⟶ X} {c : N ⟶ P} {d : N ⟶ Z} {q : P ⟶ X}
    {g : Z ⟶ X} (sq₁ : IsPullback a b e₁ f) (sq₂ : IsPullback c d q g) (hq : q = a ≫ e₀)
    (x : T ⟶ E) (y : T ⟶ Y) (z : T ⟶ Z) (h₁ : x ≫ e₁ = y ≫ f) (h₀ : x ≫ e₀ = z ≫ g) :
    ∃ l : T ⟶ N, l ≫ c ≫ a = x ∧ l ≫ c ≫ b = y ∧ l ≫ d = z :=
  ⟨sq₂.lift (sq₁.lift x y h₁) z (by simp [hq, h₀]), by simp, by simp, by simp⟩

/-- A terminal simplicial set is a Kan complex. -/
lemma kanComplex_of_isTerminal {X : SSet.{u}} (hX : IsTerminal X) : KanComplex X :=
  (isFibrant_iff_of_isTerminal (𝟙 X) hX).2 inferInstance

namespace SPsh

open SSet.KanComplex

variable (S) in
/-- The constant presheaf is left adjoint to the global sections. -/
abbrev constAdj : const S ⊣ (lim : SPsh S ⥤ SSet.{u}) := constLimAdj

/-- The simplicial set of maps `A ⟶ W`. -/
abbrev maps (W : SPsh S) : (SPsh S)ᵒᵖ ⥤ SSet.{u} := mapObj lim W

/-! ## Maps out of a representable presheaf -/

variable (W : SPsh S)

/-- Maps `y U ⊗ K ⟶ W` are maps `K ⟶ W(U)`. -/
def repEquiv (U : SmFtSite S) (K : SSet.{u}) :
    ((rep S).obj U ⊗ (const S).obj K ⟶ W) ≃ (K ⟶ W.obj (op U)) where
  toFun φ :=
    { app := fun n ↦ TypeCat.ofHom fun k ↦ (φ.app (op U)).app n ((𝟙 U, k))
      naturality := fun n m f ↦ by
        ext k
        exact ConcreteCategory.congr_hom ((φ.app (op U)).naturality f)
          (show (((rep S).obj U ⊗ (const S).obj K).obj (op U)).obj n from (𝟙 U, k)) }
  invFun g :=
    { app := fun V ↦
        { app := fun n ↦ TypeCat.ofHom fun x ↦ (W.map (Quiver.Hom.op x.1)).app n (g.app n x.2)
          naturality := fun n m f ↦ by
            ext x
            exact (congrArg _ (ConcreteCategory.congr_hom (g.naturality f) x.2)).trans
              (ConcreteCategory.congr_hom ((W.map (Quiver.Hom.op x.1)).naturality f) _) }
      naturality := fun V V' v ↦ by
        ext n x
        exact ConcreteCategory.congr_hom (congrArg (fun t ↦ t.app n)
          (W.map_comp (Quiver.Hom.op x.1) v)) (g.app n x.2) }
  left_inv φ := by
    ext V n x
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality (Quiver.Hom.op x.1)) n)
      (show (((rep S).obj U ⊗ (const S).obj K).obj (op U)).obj n from (𝟙 U, x.2))
    refine h.symm.trans (congrArg (fun t ↦ (φ.app V).app n (t, x.2)) ?_)
    exact Category.comp_id x.1
  right_inv g := by
    ext n k
    exact ConcreteCategory.congr_hom (congrArg (fun t ↦ t.app n) (W.map_id (op U))) (g.app n k)

variable {W}

/-- `repEquiv` is natural in the simplicial set. -/
lemma repEquiv_comp {U : SmFtSite S} {K K' : SSet.{u}} (k : K ⟶ K')
    (φ : (rep S).obj U ⊗ (const S).obj K' ⟶ W) :
    repEquiv W U K ((rep S).obj U ◁ (const S).map k ≫ φ) = k ≫ repEquiv W U K' φ := rfl

/-- `repEquiv` is natural in the object of the site. -/
lemma repEquiv_map {U V : SmFtSite S} (f : U ⟶ V) {K : SSet.{u}}
    (φ : (rep S).obj V ⊗ (const S).obj K ⟶ W) :
    repEquiv W U K ((rep S).map f ▷ (const S).obj K ≫ φ) = repEquiv W V K φ ≫ W.map f.op := by
  ext n k
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality f.op) n)
      (show (((rep S).obj V ⊗ (const S).obj K).obj (op V)).obj n from (𝟙 V, k))
  refine Eq.trans (congrArg (fun t ↦ (φ.app (op U)).app n (t, k)) ?_) h
  exact (Category.id_comp f).trans (Category.comp_id f).symm

variable (W) in
/-- `Map(y U, W) ≅ W(U)`. -/
def repIso (U : SmFtSite S) : (maps W).obj (op ((rep S).obj U)) ≅ W.obj (op U) where
  hom := repEquiv W U _ (MapObj.homEquiv (constAdj S) _ _ (𝟙 _))
  inv := (MapObj.homEquiv (constAdj S) _ _).symm ((repEquiv W U _).symm (𝟙 _))
  hom_inv_id := by
    apply (MapObj.homEquiv (constAdj S) _ _).injective
    apply (repEquiv W U _).injective
    rw [MapObj.homEquiv_comp, Equiv.apply_symm_apply, repEquiv_comp, Equiv.apply_symm_apply,
      Category.comp_id]
  inv_hom_id := by
    rw [← repEquiv_comp, ← MapObj.homEquiv_comp, Category.comp_id, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

/-- A map to `Map(y U, W)`, followed by `Map(y U, W) ≅ W(U)`, is the adjoint of the corresponding
map `y U ⊗ K ⟶ W`. -/
lemma comp_repIso_hom {U : SmFtSite S} {K : SSet.{u}}
    (g : K ⟶ (maps W).obj (op ((rep S).obj U))) :
    g ≫ (repIso W U).hom = repEquiv W U K (MapObj.homEquiv (constAdj S) _ _ g) := by
  rw [repIso, ← repEquiv_comp, ← MapObj.homEquiv_comp, Category.comp_id]

/-- The isomorphism `Map(y U, W) ≅ W(U)` is natural in `U`. -/
@[reassoc]
lemma map_repIso_hom {U V : SmFtSite S} (f : U ⟶ V) :
    (maps W).map ((rep S).map f).op ≫ (repIso W U).hom = (repIso W V).hom ≫ W.map f.op := by
  rw [comp_repIso_hom, ← Category.id_comp ((maps W).map _), MapObj.homEquiv_map, repEquiv_map]
  rfl

/-! ## The mapping cylinder -/

/-- The cylinder in the mapping cylinder. -/
def mapCylInl {A B : SPsh S} (s : A ⟶ B) : cyl A ⟶ mapCyl s := pushout.inl _ _

/-- The target in the mapping cylinder. -/
def mapCylInr {A B : SPsh S} (s : A ⟶ B) : B ⟶ mapCyl s := pushout.inr _ _

/-- The mapping cylinder is a pushout of the cylinder and the map. -/
lemma isPushout_mapCyl {A B : SPsh S} (s : A ⟶ B) :
    IsPushout (cylι A 1) s (mapCylInl s) (mapCylInr s) := IsPushout.of_hasPushout _ _

/-- The start of the cylinder, in the mapping cylinder. -/
lemma mapCylι_eq {A B : SPsh S} (s : A ⟶ B) : cylι A 0 ≫ mapCylInl s = mapCylι s := rfl

/-- The cylinder in the mapping cylinder, followed by the projection, is the projection of the
cylinder followed by the map. -/
lemma mapCylInl_π {A B : SPsh S} (s : A ⟶ B) : mapCylInl s ≫ mapCylπ s = cylπ A ≫ s :=
  pushout.inl_desc _ _ _

/-- The target in the mapping cylinder, followed by the projection, is the identity. -/
lemma mapCylInr_π {A B : SPsh S} (s : A ⟶ B) : mapCylInr s ≫ mapCylπ s = 𝟙 B :=
  pushout.inr_desc _ _ _

/-- The mapping cylinder in the homotopy pushout. -/
def hoInl (D : SmFtSite.DistSquare S) : mapCyl ((rep S).map D.wu) ⟶ hoPushout D := pushout.inl _ _

/-- The object `V` in the homotopy pushout. -/
def hoInr (D : SmFtSite.DistSquare S) : (rep S).obj D.V ⟶ hoPushout D := pushout.inr _ _

/-- The homotopy pushout of a distinguished square is a pushout of the mapping cylinder and `y V`.
-/
lemma isPushout_hoPushout (D : SmFtSite.DistSquare S) :
    IsPushout (mapCylι ((rep S).map D.wu)) ((rep S).map D.wv) (hoInl D) (hoInr D) :=
  IsPushout.of_hasPushout _ _

/-- The mapping cylinder in the homotopy pushout, followed by the comparison map, is the projection
followed by `y U ⟶ y X`. -/
lemma hoInl_π (D : SmFtSite.DistSquare S) :
    hoInl D ≫ hoPushoutπ D = mapCylπ _ ≫ (rep S).map D.j := pushout.inl_desc _ _ _

/-- `y V` in the homotopy pushout, followed by the comparison map, is `y V ⟶ y X`. -/
lemma hoInr_π (D : SmFtSite.DistSquare S) :
    hoInr D ≫ hoPushoutπ D = (rep S).map D.p := pushout.inr_desc _ _ _

/-- The end `i` of the cylinder is the unit of the constant presheaf followed by the vertex `δ i`.
-/
lemma cylι_eq (A : SPsh S) (i : Fin 2) :
    cylι A i = MapObj.unitEnd (const S) A ≫ A ◁ (const S).map (stdSimplex.δ i) := by
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg ((ρ_ A).inv ≫ ·) ?_
  refine Eq.trans ?_ (MonoidalCategory.whiskerLeft_comp _ _ _)
  exact congrArg (A ◁ ·) (((const S).map_comp _ _).trans
    (congrArg (· ≫ _) (Category.id_comp _).symm))

/-- The maps out of the cylinder are the paths in `Map(A, W)`. -/
abbrev cylIso (W A : SPsh S) : (maps W).obj (op (cyl A)) ≅ (ihom Δ[1]).obj ((maps W).obj (op A)) :=
  MapObj.tensorIso (constAdj S) W Δ[1] A

/-- Restricting maps along the end `i` of the cylinder is the end `i` of the path object, through
`Map(A ⊗ Δ[1], W) ≅ Map(A, W)^{Δ[1]}`. -/
lemma map_cylι_toPoints (A : SPsh S) (i : Fin 2) :
    (maps W).map (cylι A i).op ≫ toPoints _ =
      (cylIso W A).hom ≫ (pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ := by
  refine Eq.trans ?_ (MapObj.tensorIso_hom_pre (constAdj S) (stdSimplex.δ i) A).symm
  rw [← MapObj.map_unitEnd_toPoints, ← Category.assoc, ← Functor.map_comp, ← op_comp, cylι_eq]
  rfl

/-- The projection of the cylinder corresponds to the constant paths. -/
lemma map_cylπ (A : SPsh S) : (maps W).map (cylπ A).op ≫ (cylIso W A).hom =
    toPoints _ ≫ constPath _ := by
  have h₀ := MapObj.map_unitEnd_toPoints (W := W) (constAdj S) A
  have : IsIso ((mapObj lim W).map (MapObj.unitEnd (const S) A).op) := by
    rw [← IsIso.eq_comp_inv] at h₀
    rw [h₀]
    infer_instance
  rw [← cancel_epi ((mapObj lim W).map (MapObj.unitEnd (const S) A).op)]
  have e : cylπ A ≫ MapObj.unitEnd (const S) A =
      A ◁ (const S).map (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (A ◁ cylToUnit ≫ ·) ((ρ_ A).hom_inv_id_assoc _)).trans ?_
    refine (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (A ◁ ·) ?_)
    refine (congrArg (cylToUnit ≫ ·) (Category.id_comp _)).trans ?_
    exact ((const S).map_comp _ _).symm.trans
      (congrArg (const S).map (stdSimplex.isTerminalObj₀.hom_ext _ _))
  have h₁ := MapObj.tensorIso_hom_pre (W := W) (constAdj S)
    (stdSimplex.σ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[0]) A
  rw [← Category.assoc, ← Functor.map_comp, ← op_comp, e]
  refine h₁.symm.trans ?_
  rw [← h₀, Category.assoc]
  rfl

/-- Maps out of the mapping cylinder are a pullback of maps out of its two pieces. -/
lemma isPullback_mapCyl {A B : SPsh S} (s : A ⟶ B) :
    IsPullback ((maps W).map (mapCylInl s).op) ((maps W).map (mapCylInr s).op)
      ((maps W).map (cylι A 1).op) ((maps W).map s.op) :=
  MapObj.isPullback_of_isPushout (constAdj S) (isPushout_mapCyl s)

variable {A B : SPsh S} (s : A ⟶ B) [KanComplex ((maps W).obj (op A))]
  [KanComplex ((maps W).obj (op B))]

omit [KanComplex ((maps W).obj (op A))] [KanComplex ((maps W).obj (op B))] in
/-- Restriction along the free end of the mapping cylinder, as a composite. -/
lemma map_mapCylι : (maps W).map (mapCylι s).op =
    (maps W).map (mapCylInl s).op ≫ (maps W).map (cylι A 0).op :=
  (congrArg (maps W).map op_comp).trans ((maps W).map_comp _ _)

/-- Restriction along the free end of the mapping cylinder is a Kan fibration. -/
theorem fibration_map_mapCylι : Fibration ((maps W).map (mapCylι s).op) := by
  rw [map_mapCylι]
  exact fibration_mappingPath (map_cylι_toPoints A 0) (map_cylι_toPoints A 1) (isPullback_mapCyl s)

/-- Restriction along the free end of the mapping cylinder of a map that induces a weak equivalence
on maps to `W` is a trivial fibration. -/
theorem rlp_map_mapCylι [IsWeakHomotopyEquivalence ((maps W).map s.op)] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((maps W).map (mapCylι s).op) := by
  rw [map_mapCylι]
  exact rlp_monomorphisms_mappingPath (map_cylι_toPoints A 0) (map_cylι_toPoints A 1)
    (isPullback_mapCyl s)

/-- The pushout product of the mapping cylinder inclusion of `s` with a boundary inclusion lifts
against `W ⟶ *` if `Map(s, W)` is a weak homotopy equivalence of Kan complexes. -/
theorem hasLiftingProperty_mapCylι [IsWeakHomotopyEquivalence ((maps W).map s.op)] (n : ℕ) :
    HasLiftingProperty ((MonoidalCategory.Arrow.pushoutProduct.obj (Arrow.mk (mapCylι s))).obj
      (Arrow.mk ((const S).map (SSet.boundary.{u} n).ι))).hom (terminal.from W) :=
  (MapObj.hasLiftingProperty_iff (constAdj S) (mapCylι s) (SSet.boundary.{u} n).ι).2
    (rlp_map_mapCylι s _ (MorphismProperty.monomorphisms.infer_property _))

/-! ## The empty presheaf and the homotopy pushout of a square -/

/-- `Map(∅, W)` is a point. -/
def isTerminalMapInitial : IsTerminal ((maps W).obj (op (⊥_ SPsh S))) := by
  have h (K : SSet.{u}) : Unique (K ⟶ (maps W).obj (op (⊥_ SPsh S))) := by
    refine (((MapObj.homEquiv (constAdj S) K (⊥_ SPsh S)).trans
      ((β_ _ _).homCongr (Iso.refl W))).trans
      ((ihom.adjunction ((const S).obj K)).homEquiv (⊥_ SPsh S) W)).unique
  exact IsTerminal.ofUnique _

/-- *Descent of `W` for a distinguished square `D`*: an object `M` with the universal property of
the homotopy pullback `W(U) ×_{W(U ×_X V)} W(U ×_X V)^{Δ[1]} ×_{W(U ×_X V)} W(V)`, and a weak
homotopy equivalence `W(X) ⟶ M` with the restrictions to `U` and `V` and the constant path as its
components. -/
structure SquareDescent (W : SPsh S) (D : SmFtSite.DistSquare S) where
  /-- The homotopy pullback. -/
  M : SSet.{u}
  /-- The component at `U`. -/
  toU : M ⟶ W.obj (op D.U)
  /-- The component at `V`. -/
  toV : M ⟶ W.obj (op D.V)
  /-- The path. -/
  path : M ⟶ (ihom Δ[1]).obj (W.obj (op D.W))
  path_one : path ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
    (toU ≫ W.map D.wu.op) ≫ toPoints _
  path_zero : path ≫ (pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
    (toV ≫ W.map D.wv.op) ≫ toPoints _
  /-- The universal property. -/
  lift {T : SSet.{u}} (a : T ⟶ W.obj (op D.U)) (b : T ⟶ W.obj (op D.V))
    (h : T ⟶ (ihom Δ[1]).obj (W.obj (op D.W)))
    (h₁ : h ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
      (a ≫ W.map D.wu.op) ≫ toPoints _)
    (h₀ : h ≫ (pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
      (b ≫ W.map D.wv.op) ≫ toPoints _) : ∃ l : T ⟶ M, l ≫ toU = a ∧ l ≫ toV = b ∧ l ≫ path = h
  hom_ext {T : SSet.{u}} {l l' : T ⟶ M} (hU : l ≫ toU = l' ≫ toU) (hV : l ≫ toV = l' ≫ toV)
    (hP : l ≫ path = l' ≫ path) : l = l'
  /-- The comparison map. -/
  φ : W.obj (op D.X) ⟶ M
  φ_toU : φ ≫ toU = W.map D.j.op
  φ_toV : φ ≫ toV = W.map D.p.op
  φ_path : φ ≫ path = W.map (D.wv ≫ D.p).op ≫ toPoints _ ≫ constPath _
  isWeakHomotopyEquivalence_φ : IsWeakHomotopyEquivalence φ

section Square

variable {D : SmFtSite.DistSquare S}

omit [KanComplex ((maps W).obj (op A))] [KanComplex ((maps W).obj (op B))] in
/-- Maps out of the homotopy pushout are a pullback of maps out of the mapping cylinder and out of
`y V`. -/
lemma isPullback_hoPushout (D : SmFtSite.DistSquare S) :
    IsPullback ((maps W).map (hoInl D).op) ((maps W).map (hoInr D).op)
      ((maps W).map (mapCylι ((rep S).map D.wu)).op)
      ((maps W).map ((rep S).map D.wv).op) :=
  MapObj.isPullback_of_isPushout (constAdj S) (isPushout_hoPushout D)

/-- `Map(y U ∪ y W × Δ[1] ∪ y V, W) ⟶ W(U)`. -/
def hoU (W : SPsh S) (D : SmFtSite.DistSquare S) :
    (maps W).obj (op (hoPushout D)) ⟶ W.obj (op D.U) :=
  (maps W).map (hoInl D).op ≫
    (maps W).map (mapCylInr ((rep S).map D.wu)).op ≫ (repIso W D.U).hom

/-- `Map(y U ∪ y W × Δ[1] ∪ y V, W) ⟶ W(V)`. -/
def hoV (W : SPsh S) (D : SmFtSite.DistSquare S) :
    (maps W).obj (op (hoPushout D)) ⟶ W.obj (op D.V) :=
  (maps W).map (hoInr D).op ≫
    (repIso W D.V).hom

/-- `Map(y U ∪ y W × Δ[1] ∪ y V, W) ⟶ W(U ×_X V)^{Δ[1]}`. -/
def hoPath (W : SPsh S) (D : SmFtSite.DistSquare S) :
    (maps W).obj (op (hoPushout D)) ⟶ (ihom Δ[1]).obj (W.obj (op D.W)) :=
  (maps W).map (hoInl D).op ≫
    (maps W).map (mapCylInl ((rep S).map D.wu)).op ≫
      (cylIso W _).hom ≫ (ihom Δ[1]).map (repIso W D.W).hom

/-- The ends of the path of a map out of the cylinder. -/
lemma cylIso_pre (i : Fin 2) (U : SmFtSite S) :
    ((cylIso W ((rep S).obj U)).hom ≫ (ihom Δ[1]).map (repIso W U).hom) ≫
      (pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
    ((maps W).map (cylι _ i).op ≫ (repIso W U).hom) ≫ toPoints _ := by
  rw [Category.assoc, (pre _).naturality, ← Category.assoc, ← map_cylι_toPoints, Category.assoc,
    toPoints_naturality, Category.assoc]

/-- The path of a map out of the homotopy pushout ends, at the vertex `δ 1`, at its restriction to
`U`. -/
lemma hoPath_one : hoPath W D ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
    (hoU W D ≫ W.map D.wu.op) ≫ toPoints _ := by
  simp only [hoPath, hoU, Category.assoc]
  have h := cylIso_pre (W := W) 1 D.W
  simp only [Category.assoc] at h
  rw [h, ← map_repIso_hom_assoc]
  have h' := congrArg (· ≫ (repIso W D.W).hom ≫ toPoints _)
    (isPullback_mapCyl (W := W) ((rep S).map D.wu)).w
  simp only [Category.assoc] at h'
  exact congrArg _ h'

/-- The path of a map out of the homotopy pushout ends, at the vertex `δ 0`, at its restriction to
`V`. -/
lemma hoPath_zero : hoPath W D ≫ (pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
    (hoV W D ≫ W.map D.wv.op) ≫ toPoints _ := by
  simp only [hoPath, hoV, Category.assoc]
  have h := cylIso_pre (W := W) 0 D.W
  simp only [Category.assoc] at h
  have h' := (isPullback_hoPushout (W := W) D).w
  rw [map_mapCylι] at h'
  rw [h, ← map_repIso_hom_assoc]
  have h'' := congrArg (· ≫ (repIso W D.W).hom ≫ toPoints _) h'
  simp only [Category.assoc] at h''
  exact h''

/-- Two maps into `Map(hoPushout D, W)` agree when their restrictions to `U`, to `V` and to the path
agree. -/
lemma ho_hom_ext {T : SSet.{u}} {l l' : T ⟶ (maps W).obj (op (hoPushout D))}
    (hU : l ≫ hoU W D = l' ≫ hoU W D) (hV : l ≫ hoV W D = l' ≫ hoV W D)
    (hP : l ≫ hoPath W D = l' ≫ hoPath W D) : l = l' := by
  simp only [hoU, hoV, hoPath, ← Category.assoc, cancel_mono] at hU hV hP
  refine (isPullback_hoPushout D).hom_ext ((isPullback_mapCyl _).hom_ext hP hU) hV

/-- A map into `Map(hoPushout D, W)` from maps to `W(U)`, `W(V)` and a path in `W(U ×_X V)` joining
their restrictions. -/
lemma ho_lift {T : SSet.{u}} (a : T ⟶ W.obj (op D.U)) (b : T ⟶ W.obj (op D.V))
    (h : T ⟶ (ihom Δ[1]).obj (W.obj (op D.W)))
    (h₁ : h ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
      (a ≫ W.map D.wu.op) ≫ toPoints _)
    (h₀ : h ≫ (pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
      (b ≫ W.map D.wv.op) ≫ toPoints _) :
    ∃ l : T ⟶ (maps W).obj (op (hoPushout D)),
      l ≫ hoU W D = a ∧ l ≫ hoV W D = b ∧ l ≫ hoPath W D = h := by
  let c : T ⟶ (maps W).obj (op (cyl ((rep S).obj D.W))) :=
    h ≫ inv ((cylIso W ((rep S).obj D.W)).hom ≫ (ihom Δ[1]).map (repIso W D.W).hom)
  have hc (i : Fin 2) : (c ≫ (maps W).map (cylι _ i).op) ≫ (repIso W D.W).hom ≫ toPoints _ =
      h ≫ (pre (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ := by
    have := cylIso_pre (W := W) i D.W
    have h' := congrArg (c ≫ ·) this
    simp only [← Category.assoc] at h' ⊢
    rw [← h']
    simp only [c, Category.assoc, IsIso.inv_hom_id_assoc, IsIso.inv_comp]
  have hu : c ≫ (maps W).map (cylι _ 1).op = (a ≫ (repIso W D.U).inv) ≫
      (maps W).map ((rep S).map D.wu).op := by
    rw [← cancel_mono ((repIso W D.W).hom ≫ toPoints _), hc, h₁]
    simp only [Category.assoc, map_repIso_hom_assoc, Iso.inv_hom_id_assoc]
  have hv : c ≫ (maps W).map (cylι _ 0).op = (b ≫ (repIso W D.V).inv) ≫
      (maps W).map ((rep S).map D.wv).op := by
    rw [← cancel_mono ((repIso W D.W).hom ≫ toPoints _), hc, h₀]
    simp only [Category.assoc, map_repIso_hom_assoc, Iso.inv_hom_id_assoc]
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_of_isPullback_of_isPullback
    (isPullback_mapCyl (W := W) ((rep S).map D.wu)) (isPullback_hoPushout D) (map_mapCylι _)
    c _ _ hu hv
  refine ⟨l, ?_, ?_, ?_⟩
  · have := congrArg (· ≫ (repIso W D.U).hom) hl₂
    simpa only [hoU, Category.assoc, Iso.inv_hom_id, Category.comp_id] using this
  · have := congrArg (· ≫ (repIso W D.V).hom) hl₃
    simpa only [hoV, Category.assoc, Iso.inv_hom_id, Category.comp_id] using this
  · have := congrArg (· ≫ (cylIso W _).hom ≫ (ihom Δ[1]).map (repIso W D.W).hom) hl₁
    refine Eq.trans ?_ (this.trans ?_)
    · simp only [hoPath, Category.assoc]
    · simp only [c, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

omit [KanComplex ((maps W).obj (op A))] [KanComplex ((maps W).obj (op B))] in
/-- The restriction of `Map(-, W)` along a composite. -/
lemma map_comp_of_eq {A₁ A₂ A₃ : SPsh S} (i : A₁ ⟶ A₂) (r : A₂ ⟶ A₃)
    (g : A₁ ⟶ A₃) (h : i ≫ r = g) : (maps W).map r.op ≫ (maps W).map i.op = (maps W).map g.op := by
  rw [← Functor.map_comp, ← op_comp, h]

/-- The comparison map of the homotopy pushout, on maps, followed by the restriction to `U`. -/
lemma map_hoPushoutπ_hoU : (maps W).map (hoPushoutπ D).op ≫ hoU W D =
    (repIso W D.X).hom ≫ W.map D.j.op := by
  rw [← map_repIso_hom, ← map_comp_of_eq (mapCylInr ((rep S).map D.wu))
      (mapCylπ _ ≫ (rep S).map D.j) ((rep S).map D.j)
      (by rw [← Category.assoc, mapCylInr_π, Category.id_comp]),
    ← map_comp_of_eq (hoInl D) (hoPushoutπ D) _ (hoInl_π D)]
  simp only [hoU, Category.assoc]

/-- The comparison map of the homotopy pushout, on maps, followed by the restriction to `V`. -/
lemma map_hoPushoutπ_hoV : (maps W).map (hoPushoutπ D).op ≫ hoV W D =
    (repIso W D.X).hom ≫ W.map D.p.op := by
  rw [← map_repIso_hom, ← map_comp_of_eq (hoInr D) (hoPushoutπ D) _ (hoInr_π D)]
  simp only [hoV, Category.assoc]

/-- The comparison map of the homotopy pushout, on maps, followed by the path: the constant path. -/
lemma map_hoPushoutπ_hoPath : (maps W).map (hoPushoutπ D).op ≫ hoPath W D =
    (repIso W D.X).hom ≫ W.map (D.wv ≫ D.p).op ≫ toPoints _ ≫ constPath _ := by
  have h : cylπ _ ≫ (rep S).map (D.wv ≫ D.p) =
      mapCylInl ((rep S).map D.wu) ≫ mapCylπ _ ≫ (rep S).map D.j := by
    rw [← Category.assoc, mapCylInl_π, ← D.comm, (rep S).map_comp, Category.assoc]
  have h₁ := map_comp_of_eq (W := W) (hoInl D) (hoPushoutπ D) _ (hoInl_π D)
  have h₂ := map_comp_of_eq (W := W) (mapCylInl ((rep S).map D.wu))
    (mapCylπ _ ≫ (rep S).map D.j) _ h.symm
  have h₃ := map_comp_of_eq (W := W) (cylπ _) ((rep S).map (D.wv ≫ D.p)) _ rfl
  have h₄ := congrArg (· ≫ (cylIso W _).hom ≫ (ihom Δ[1]).map (repIso W D.W).hom)
    ((congrArg (· ≫ (maps W).map (mapCylInl ((rep S).map D.wu)).op) h₁).trans
      (h₂.trans h₃.symm))
  simp only [Category.assoc] at h₄
  refine h₄.trans ?_
  have h₅ := congrArg (· ≫ (ihom Δ[1]).map (repIso W D.W).hom) (map_cylπ (W := W) ((rep S).obj D.W))
  simp only [Category.assoc] at h₅
  rw [h₅, constPath_naturality, toPoints_naturality_assoc, map_repIso_hom_assoc]

omit [KanComplex ((maps W).obj (op A))] [KanComplex ((maps W).obj (op B))] in
/-- Descent for a distinguished square makes the comparison map of its homotopy pushout a weak
equivalence on maps to `W`. -/
theorem SquareDescent.isWeakHomotopyEquivalence (h : SquareDescent W D) :
    IsWeakHomotopyEquivalence ((maps W).map (hoPushoutπ D).op) := by
  obtain ⟨ψ, hU, hV, hP⟩ := h.lift (hoU W D) (hoV W D) (hoPath W D) hoPath_one hoPath_zero
  obtain ⟨χ, hU', hV', hP'⟩ := ho_lift h.toU h.toV h.path h.path_one h.path_zero
  have : IsIso ψ := ⟨χ, ho_hom_ext (by simp [hU, hU']) (by simp [hV, hV']) (by simp [hP, hP']),
    h.hom_ext (by simp [hU, hU']) (by simp [hV, hV']) (by simp [hP, hP'])⟩
  have e : (maps W).map (hoPushoutπ D).op ≫ ψ = (repIso W D.X).hom ≫ h.φ := by
    apply h.hom_ext
    · rw [Category.assoc, Category.assoc, hU, h.φ_toU, map_hoPushoutπ_hoU]
    · rw [Category.assoc, Category.assoc, hV, h.φ_toV, map_hoPushoutπ_hoV]
    · rw [Category.assoc, Category.assoc, hP, h.φ_path, map_hoPushoutπ_hoPath]
  have := h.isWeakHomotopyEquivalence_φ
  have : IsWeakHomotopyEquivalence ((maps W).map (hoPushoutπ D).op ≫ ψ) := by
    rw [e]
    infer_instance
  exact .of_postcomp _ ψ

end Square

/-! ## The criterion -/

omit [KanComplex ((maps W).obj (op A))] [KanComplex ((maps W).obj (op B))] in
/-- For a presheaf of Kan complexes, `Map(y U, W) ≅ W(U)` is a Kan complex. -/
lemma kanComplex_maps_rep (hW : ∀ U : SmFtSite S, KanComplex (W.obj (op U))) (U : SmFtSite S) :
    KanComplex ((maps W).obj (op ((rep S).obj U))) := by
  have := hW U
  exact isFibrant_of_fibration (repIso W U).hom

variable (W) in
/-- For a presheaf whose value at the empty scheme is weakly contractible, restriction of maps to
`W` along `∅ ⟶ y ∅` is a weak equivalence. -/
lemma isWeakHomotopyEquivalence_map_initial
    [KanComplex ((maps W).obj (op ((rep S).obj (SmFtSite.empty S))))]
    (h₀ : IsWeaklyContractible (W.obj (op (SmFtSite.empty S)))) :
    IsWeakHomotopyEquivalence ((maps W).map (initial.to ((rep S).obj (SmFtSite.empty S))).op) := by
  let e : (maps W).obj (op (⊥_ SPsh S)) ≅ (Δ[0] : SSet.{u}) :=
    isTerminalMapInitial.uniqueUpToIso stdSimplex.isTerminalObj₀
  have : KanComplex ((maps W).obj (op (⊥_ SPsh S))) := kanComplex_of_isTerminal isTerminalMapInitial
  have h₁ := (isWeaklyContractible_iff_isWeakHomotopyEquivalence
    ((repIso W (SmFtSite.empty S)).inv ≫ (maps W).map
      (initial.to ((rep S).obj (SmFtSite.empty S))).op ≫ e.hom)).1 h₀
  have h₂ : IsWeakHomotopyEquivalence ((maps W).map
      (initial.to ((rep S).obj (SmFtSite.empty S))).op ≫ e.hom) :=
    .of_precomp (repIso W (SmFtSite.empty S)).inv _
  exact .of_postcomp _ e.hom

variable (W) in
/-- A presheaf of Kan complexes that satisfies descent for the empty scheme, for the distinguished
squares and for `𝔸¹`-projections has the right lifting property against the generating maps. -/
theorem rlp_motivicJBase_of_descent (hW : ∀ U : SmFtSite S, KanComplex (W.obj (op U)))
    (h₀ : IsWeaklyContractible (W.obj (op (SmFtSite.empty S))))
    (hA : ∀ U : SmFtSite S, IsWeakHomotopyEquivalence (W.map U.affineLineπ.op))
    (hD : ∀ D : SmFtSite.DistSquare S, Nonempty (SquareDescent W D)) :
    (motivicJBase S).rlp (terminal.from W) := by
  have hR := kanComplex_maps_rep hW
  rintro _ _ _ ⟨i⟩
  cases i with
  | horn n i U =>
    have hT : IsTerminal ((⊤_ SPsh S).obj (op ((SmFtSite.sk S).obj U))) :=
      terminalIsTerminal.isTerminalObj ((evaluation _ _).obj (op ((SmFtSite.sk S).obj U))) _
    have h : Fibration ((terminal.from W).app (op ((SmFtSite.sk S).obj U))) :=
      (isFibrant_iff_of_isTerminal _ hT).1 (hW _)
    exact ((evaluationAdjunctionRight SSet.{u} (op ((SmFtSite.sk S).obj U))).hasLiftingProperty_iff
      _ _).2 ((modelCategoryQuillen.fibration_iff _).1 h _ (by
        simp only [J, MorphismProperty.iSup_iff]
        exact ⟨n, ⟨i⟩⟩))
  | empty n =>
    have := hR (SmFtSite.empty S)
    have : KanComplex ((maps W).obj (op (⊥_ SPsh S))) :=
      kanComplex_of_isTerminal isTerminalMapInitial
    have := isWeakHomotopyEquivalence_map_initial W h₀
    exact hasLiftingProperty_mapCylι (initial.to ((rep S).obj (SmFtSite.empty S))) n
  | square D n =>
    have : KanComplex ((maps W).obj (op (hoPushout D.toDistSquare))) := by
      have := hR D.toDistSquare.U
      have := hR D.toDistSquare.V
      have := hR D.toDistSquare.W
      have hf := fibration_map_mapCylι (W := W) ((rep S).map D.toDistSquare.wu)
      have : Fibration ((maps W).map (hoInr D.toDistSquare).op) :=
        (modelCategoryQuillen.fibration_iff _).2 (J.rlp.of_isPullback
          (isPullback_hoPushout D.toDistSquare) ((modelCategoryQuillen.fibration_iff _).1 hf))
      exact isFibrant_of_fibration ((maps W).map (hoInr D.toDistSquare).op)
    have := hR D.toDistSquare.X
    have := (hD D.toDistSquare).some.isWeakHomotopyEquivalence
    exact hasLiftingProperty_mapCylι (hoPushoutπ D.toDistSquare) n
  | affineLine U n =>
    have := hR ((SmFtSite.sk S).obj U)
    have := hR ((SmFtSite.sk S).obj U).affineLine
    have : IsWeakHomotopyEquivalence ((maps W).map
        ((rep S).map ((SmFtSite.sk S).obj U).affineLineπ).op) := by
      have := hA ((SmFtSite.sk S).obj U)
      have e := map_repIso_hom (W := W) ((SmFtSite.sk S).obj U).affineLineπ
      have : IsWeakHomotopyEquivalence ((maps W).map
          ((rep S).map ((SmFtSite.sk S).obj U).affineLineπ).op ≫ (repIso W _).hom) := by
        rw [e]
        infer_instance
      exact .of_postcomp _ (repIso W _).hom
    exact hasLiftingProperty_mapCylι ((rep S).map ((SmFtSite.sk S).obj U).affineLineπ) n

end SPsh

end AtlasOfSpheres
