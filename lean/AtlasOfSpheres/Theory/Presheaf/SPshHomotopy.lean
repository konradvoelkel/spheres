import AtlasOfSpheres.Theory.Presheaf.SPshMaps
import AtlasOfSpheres.Theory.Simplicial.PointedZero
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.AddBasepoint
import AtlasOfSpheres.ForTauCeti.AlgebraicTopology.KanComplex.PathHomotopy

/-!
# Pointed homotopies in the frame, and how loops and homotopy fibres keep them

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Maps out of a smash product `E ∧ G(A)` for the loop-like functors `G` of `SPshMaps.lean`, and
with them the transport of pointed homotopies through `G`: the step that makes the homotopy
groups of iterated loop objects homotopy invariant.

## Main definitions and results

* `SPshFrame.evalConst`: the evaluation `K ∧ Map_*(K, A) ⟶ A`, with `curryConst_evalConst`,
  `mapsFrom_map_eq`, `whiskerLeft_mapsFromPre_evalConst` (dinaturality) and
  `whiskerLeft_toMapsFromBoundary_evalConst`.
* `SPshFrame.mapsFromHom L φ : E ∧ Map_*(L, A) ⟶ Map_*(L, B)` for `φ : E ∧ A ⟶ B`
  (`e ∧ γ ↦ (l ↦ φ(e ∧ γ(l)))`): natural in `E` (`whiskerRight_mapsFromHom`), the plain map of
  `g` for `E = S⁰` (`mapsFromHom_leftUnitor`), compatible with restriction and with
  `w ↦ (0 ↦ w, 1 ↦ *)`.
* `SPshFrame.homotopyFiberHom a b h : E ∧ F(f) ⟶ F(f')` for maps `a`, `b` out of `E ∧ -` over a
  square: the point by `a`, the path by `mapsFromHom b`; natural in `E`, and the map of homotopy
  fibres for `E = S⁰`.
* `SPshFrame.PtHomotopy C h h'`: a map `Δ[1]₊ ∧ A ⟶ W` that is `h` at the vertex `δ 0` and `h'`
  at `δ 1`; `PtHomotopy.mapsFrom` and `PtHomotopy.homotopyFiberMap`: based maps from `L`, and
  homotopy fibres of compatible homotopies, keep it.
* `SPshFrame.pathOfHomotopy` and `SPshFrame.homotopyOfPath`: a pointed homotopy
  `Δ[1]₊ ∧ A ⟶ W` of pointed simplicial sets is a path `A ⟶ Fun(Δ[1], W)` constant at the base
  point, and back. With them `PtHomotopy.π_map_eq`: pointed-homotopic maps agree on the homotopy
  groups (`SSet.KanComplex.π_map_eq_of_path`), and `PtHomotopy.ofPath`.
* `SPshFrame.exists_path_of_comp_eq` (lane M's `SPsh.exists_path_of_comp_eq` for any frame with
  `CotensorData`) and `SPshFrame.nonempty_ptHomotopy_of_comp_eq`: two maps from the fibrant
  replacement `R X` to a fibrant pointed space that agree on `X` are pointed homotopic.

## Generality

Any small category `C`, pointed simplicial presheaves on it; constant `L`, any `E`. The last
result needs a frame with `CotensorData` (the cotensor theorem), and `C` essentially small.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, §II.3 (simplicial model categories, homotopies through a cylinder).
-/

open CategoryTheory MonoidalCategory TauCeti Opposite Simplicial Limits MonoidalClosed

noncomputable section

universe u w

namespace AtlasOfSpheres

namespace SPshFrame

variable {C : Type w} [Category.{u} C]

/-- The evaluation `K ∧ Map_*(K, A) ⟶ A`. -/
def evalConst (K : PointedSSet.{u}) (A : Cᵒᵖ ⥤ PointedSSet.{u}) :
    (Functor.const Cᵒᵖ).obj K ⊗ (mapsFrom C K).obj A ⟶ A where
  app V := (ihom.ev K).app (A.obj V)
  naturality V W f := by
    change K ◁ (ihom K).map (A.map f) ≫ _ = _
    exact (ihom.ev K).naturality (A.map f)

/-- The adjoint followed by the evaluation is the map. -/
lemma curryConst_evalConst (K : PointedSSet.{u}) {E A : Cᵒᵖ ⥤ PointedSSet.{u}}
    (φ : (Functor.const Cᵒᵖ).obj K ⊗ E ⟶ A) :
    (Functor.const Cᵒᵖ).obj K ◁ curryConst K φ ≫ evalConst K A = φ := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  exact MonoidalClosed.whiskerLeft_curry_ihom_ev_app (A := K) (Y := E.obj V) (X := A.obj V)
    (φ.app V)

/-- The adjoint is natural in the target. -/
lemma curryConst_comp_map (K : PointedSSet.{u}) {E A B : Cᵒᵖ ⥤ PointedSSet.{u}}
    (φ : (Functor.const Cᵒᵖ).obj K ⊗ E ⟶ A) (g : A ⟶ B) :
    curryConst K φ ≫ (mapsFrom C K).map g = curryConst K (φ ≫ g) := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  exact (MonoidalClosed.curry_natural_right (φ.app V) (g.app V)).symm

/-- The map of based maps from `K` is the adjoint of the evaluation followed by the map. -/
lemma mapsFrom_map_eq (K : PointedSSet.{u}) {A B : Cᵒᵖ ⥤ PointedSSet.{u}} (g : A ⟶ B) :
    (mapsFrom C K).map g = curryConst K (evalConst K A ≫ g) := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  change (ihom K).map (g.app V) = MonoidalClosed.curry ((ihom.ev K).app (A.obj V) ≫ g.app V)
  rw [MonoidalClosed.curry_natural_right, ← MonoidalClosed.uncurry_id_eq_ev,
    MonoidalClosed.curry_uncurry]
  exact (Category.id_comp _).symm

/-- Moving a map to the unit past a braiding. -/
@[reassoc]
lemma braiding_whiskerRight_toUnit {D : Type*} [Category D] [MonoidalCategory D]
    [BraidedCategory D] {X E A : D} (b : X ⟶ 𝟙_ D) :
    (α_ X E A).inv ≫ (β_ X E).hom ▷ A ≫ (α_ E X A).hom ≫ E ◁ (b ▷ A ≫ (λ_ A).hom) =
      b ▷ (E ⊗ A) ≫ (λ_ (E ⊗ A)).hom := by
  rw [MonoidalCategory.whiskerLeft_comp, ← associator_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    ← associator_inv_naturality_left_assoc, braiding_tensorUnit_left]
  monoidal

/-- The evaluation is dinatural: restricting along `j : L' ⟶ L` and evaluating on `L'` is
evaluating on `L` after `j`. -/
lemma whiskerLeft_mapsFromPre_evalConst {L L' : PointedSSet.{u}} (j : L' ⟶ L)
    (A : Cᵒᵖ ⥤ PointedSSet.{u}) :
    (Functor.const Cᵒᵖ).obj L' ◁ (mapsFromPre j).app A ≫ evalConst L' A =
      (Functor.const Cᵒᵖ).map j ▷ (mapsFrom C L).obj A ≫ evalConst L A :=
  NatTrans.ext (funext fun V ↦ MonoidalClosed.id_tensor_pre_app_comp_ev j (A.obj V))

/-- `w ↦ (0 ↦ w, 1 ↦ *)` followed by the evaluation is the collapse `∂I ∧ A ⟶ S⁰ ∧ A ≅ A`. -/
lemma whiskerLeft_toMapsFromBoundary_evalConst (A : Cᵒᵖ ⥤ PointedSSet.{u}) :
    (Functor.const Cᵒᵖ).obj PtSSet.boundaryInterval ◁ toMapsFromBoundary A ≫
      evalConst PtSSet.boundaryInterval A =
      (Functor.const Cᵒᵖ).map PtSSet.boundaryIntervalToUnit ▷ A ≫ (λ_ A).hom := by
  have h := comp_toMapsFromBoundary (𝟙 A)
  rw [Category.id_comp] at h
  rw [h, curryConst_evalConst, Category.comp_id]

/-- The map `E ∧ Map_*(L, A) ⟶ Map_*(L, B)` of a map `φ : E ∧ A ⟶ B`, for constant `L`:
`e ∧ γ ↦ (l ↦ φ(e ∧ γ(l)))`. -/
def mapsFromHom (L : PointedSSet.{u}) {E A B : Cᵒᵖ ⥤ PointedSSet.{u}} (φ : E ⊗ A ⟶ B) :
    E ⊗ (mapsFrom C L).obj A ⟶ (mapsFrom C L).obj B :=
  curryConst L ((α_ _ _ _).inv ≫ (β_ ((Functor.const Cᵒᵖ).obj L) E).hom ▷ _ ≫ (α_ _ _ _).hom ≫
    E ◁ evalConst L A ≫ φ)

/-- The map of based maps is natural in the smash factor `E`. -/
lemma whiskerRight_mapsFromHom (L : PointedSSet.{u}) {E E' A B : Cᵒᵖ ⥤ PointedSSet.{u}}
    (e : E' ⟶ E) (φ : E ⊗ A ⟶ B) :
    e ▷ (mapsFrom C L).obj A ≫ mapsFromHom L φ = mapsFromHom L (e ▷ A ≫ φ) := by
  rw [mapsFromHom, mapsFromHom, comp_curryConst]
  congr 1
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc]

/-- For `E = S⁰` it is the map of based maps of `g`. -/
lemma mapsFromHom_leftUnitor (L : PointedSSet.{u}) {A B : Cᵒᵖ ⥤ PointedSSet.{u}} (g : A ⟶ B) :
    mapsFromHom L ((λ_ A).hom ≫ g) = (λ_ _).hom ≫ (mapsFrom C L).map g := by
  rw [mapsFromHom, mapsFrom_map_eq, comp_curryConst]
  congr 1
  rw [braiding_tensorUnit_right]
  simp only [comp_whiskerRight, Category.assoc]
  monoidal

/-- It commutes with restriction along `j : L' ⟶ L`. -/
lemma mapsFromHom_mapsFromPre {L L' : PointedSSet.{u}} (j : L' ⟶ L)
    {E A B : Cᵒᵖ ⥤ PointedSSet.{u}} (φ : E ⊗ A ⟶ B) :
    mapsFromHom L φ ≫ (mapsFromPre j).app B = E ◁ (mapsFromPre j).app A ≫ mapsFromHom L' φ := by
  rw [mapsFromHom, mapsFromHom, curryConst_mapsFromPre, comp_curryConst]
  congr 1
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_mapsFromPre_evalConst, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, MonoidalCategory.whiskerLeft_comp_assoc]

/-- It commutes with `w ↦ (0 ↦ w, 1 ↦ *)`. -/
lemma toMapsFromBoundary_mapsFromHom {E A B : Cᵒᵖ ⥤ PointedSSet.{u}} (φ : E ⊗ A ⟶ B) :
    E ◁ toMapsFromBoundary A ≫ mapsFromHom PtSSet.boundaryInterval φ =
      φ ≫ toMapsFromBoundary B := by
  rw [mapsFromHom, comp_curryConst, comp_toMapsFromBoundary]
  congr 1
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_toMapsFromBoundary_evalConst]
  exact braiding_whiskerRight_toUnit_assoc
    (b := ((Functor.const Cᵒᵖ).map PtSSet.boundaryIntervalToUnit : _ ⟶ 𝟙_ (Cᵒᵖ ⥤ PointedSSet.{u})))
    φ

/-- The map `E ∧ F(f) ⟶ F(f')` of homotopy fibres of maps `a : E ∧ Z ⟶ Z'`, `b : E ∧ W ⟶ W'` with
`(E ∧ f) ≫ b = a ≫ f'`: the point by `a`, the path by `b`. -/
def homotopyFiberHom {E Z W Z' W' : Cᵒᵖ ⥤ PointedSSet.{u}} {f : Z ⟶ W} {f' : Z' ⟶ W'}
    (a : E ⊗ Z ⟶ Z') (b : E ⊗ W ⟶ W') (h : E ◁ f ≫ b = a ≫ f') :
    E ⊗ homotopyFiber f ⟶ homotopyFiber f' :=
  pullback.lift (E ◁ homotopyFiberPath f ≫ mapsFromHom PtSSet.interval b)
    (E ◁ homotopyFiberπ f ≫ a) (by
      rw [Category.assoc, mapsFromHom_mapsFromPre, ← MonoidalCategory.whiskerLeft_comp_assoc,
        homotopyFiberPath_condition, MonoidalCategory.whiskerLeft_comp_assoc,
        MonoidalCategory.whiskerLeft_comp_assoc, toMapsFromBoundary_mapsFromHom,
        reassoc_of% h, Category.assoc])

/-- The path of the map of homotopy fibres is given by `b`. -/
@[reassoc]
lemma homotopyFiberHom_path {E Z W Z' W' : Cᵒᵖ ⥤ PointedSSet.{u}} {f : Z ⟶ W} {f' : Z' ⟶ W'}
    (a : E ⊗ Z ⟶ Z') (b : E ⊗ W ⟶ W') (h : E ◁ f ≫ b = a ≫ f') :
    homotopyFiberHom a b h ≫ homotopyFiberPath f' =
      E ◁ homotopyFiberPath f ≫ mapsFromHom PtSSet.interval b :=
  pullback.lift_fst _ _ _

/-- The map of homotopy fibres lies over `a`. -/
@[reassoc]
lemma homotopyFiberHom_π {E Z W Z' W' : Cᵒᵖ ⥤ PointedSSet.{u}} {f : Z ⟶ W} {f' : Z' ⟶ W'}
    (a : E ⊗ Z ⟶ Z') (b : E ⊗ W ⟶ W') (h : E ◁ f ≫ b = a ≫ f') :
    homotopyFiberHom a b h ≫ homotopyFiberπ f' = E ◁ homotopyFiberπ f ≫ a :=
  pullback.lift_snd _ _ _

/-- The map of homotopy fibres is natural in the smash factor `E`. -/
lemma whiskerRight_homotopyFiberHom {E E' Z W Z' W' : Cᵒᵖ ⥤ PointedSSet.{u}} {f : Z ⟶ W}
    {f' : Z' ⟶ W'} (e : E' ⟶ E) (a : E ⊗ Z ⟶ Z') (b : E ⊗ W ⟶ W') (h : E ◁ f ≫ b = a ≫ f') :
    e ▷ homotopyFiber f ≫ homotopyFiberHom a b h =
      homotopyFiberHom (e ▷ Z ≫ a) (e ▷ W ≫ b)
        (by rw [whisker_exchange_assoc, h, Category.assoc]) := by
  apply homotopyFiber_hom_ext
  · rw [Category.assoc, homotopyFiberHom_path, homotopyFiberHom_path, ← whisker_exchange_assoc,
      whiskerRight_mapsFromHom]
  · rw [Category.assoc, homotopyFiberHom_π, homotopyFiberHom_π, ← whisker_exchange_assoc]

/-- For `E = S⁰` it is the map of homotopy fibres of the square. -/
lemma homotopyFiberHom_leftUnitor {Z W Z' W' : Cᵒᵖ ⥤ PointedSSet.{u}} {f : Z ⟶ W} {f' : Z' ⟶ W'}
    (a : Z ⟶ Z') (b : W ⟶ W') (h : f ≫ b = a ≫ f') :
    homotopyFiberHom ((λ_ Z).hom ≫ a) ((λ_ W).hom ≫ b)
      (by rw [leftUnitor_naturality_assoc, h]; rfl) =
      (λ_ _).hom ≫ homotopyFiberMap a b h := by
  apply homotopyFiber_hom_ext
  · rw [homotopyFiberHom_path, mapsFromHom_leftUnitor, Category.assoc, homotopyFiberMap_path,
      leftUnitor_naturality_assoc]
  · rw [homotopyFiberHom_π, Category.assoc, homotopyFiberMap_π, leftUnitor_naturality_assoc]

/-! ### Pointed homotopies -/

/-- The cylinder `Δ[1]₊`, constant. -/
abbrev cylinder : Cᵒᵖ ⥤ PointedSSet.{u} :=
  (Functor.const Cᵒᵖ).obj (PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u}))

/-- The vertex `δ j` of `Δ[1]` (the vertex `1 - j`). -/
def cylinderVertex (j : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ :=
  (SSet.stdSimplex.δ j).app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌))

/-- The two ends `S⁰ ⟶ Δ[1]₊` of the cylinder, at the vertices `δ 0` and `δ 1`, as in
`SSet.KanComplex.π_map_eq_of_path`. -/
def cylinderι (j : Fin 2) : 𝟙_ (Cᵒᵖ ⥤ PointedSSet.{u}) ⟶ cylinder (C := C) :=
  (Functor.const Cᵒᵖ).map (PtSSet.ofVertex (some (cylinderVertex j)))

variable (C) in
/-- A **pointed homotopy** between `h` and `h'`: a map `Δ[1]₊ ∧ A ⟶ W` that is `h` at the vertex
`δ 0` and `h'` at the vertex `δ 1`. -/
structure PtHomotopy {A W : Cᵒᵖ ⥤ PointedSSet.{u}} (h h' : A ⟶ W) where
  /-- The homotopy. -/
  H : cylinder ⊗ A ⟶ W
  /-- It is `h` at the vertex `δ 0`. -/
  ι₀ : cylinderι 0 ▷ A ≫ H = (λ_ A).hom ≫ h
  /-- It is `h'` at the vertex `δ 1`. -/
  ι₁ : cylinderι 1 ▷ A ≫ H = (λ_ A).hom ≫ h'

namespace PtHomotopy

/-- A pointed homotopy induces one on the based maps from `L`. -/
def mapsFrom (L : PointedSSet.{u}) {A W : Cᵒᵖ ⥤ PointedSSet.{u}} {h h' : A ⟶ W}
    (P : PtHomotopy C h h') :
    PtHomotopy C ((SPshFrame.mapsFrom C L).map h) ((SPshFrame.mapsFrom C L).map h') where
  H := mapsFromHom L P.H
  ι₀ := by rw [whiskerRight_mapsFromHom, P.ι₀, mapsFromHom_leftUnitor]
  ι₁ := by rw [whiskerRight_mapsFromHom, P.ι₁, mapsFromHom_leftUnitor]

/-- Compatible pointed homotopies of the two maps of a commutative square induce one of the
maps of homotopy fibres. -/
def homotopyFiberMap {Z W Z' W' : Cᵒᵖ ⥤ PointedSSet.{u}} {f : Z ⟶ W} {f' : Z' ⟶ W'}
    {a a' : Z ⟶ Z'} {b b' : W ⟶ W'} (h : f ≫ b = a ≫ f') (h' : f ≫ b' = a' ≫ f')
    (Pa : PtHomotopy C a a') (Pb : PtHomotopy C b b') (hab : cylinder ◁ f ≫ Pb.H = Pa.H ≫ f') :
    PtHomotopy C (SPshFrame.homotopyFiberMap a b h) (SPshFrame.homotopyFiberMap a' b' h') where
  H := homotopyFiberHom Pa.H Pb.H hab
  ι₀ := by
    rw [whiskerRight_homotopyFiberHom, ← homotopyFiberHom_leftUnitor a b h]
    congr 1
    · exact Pa.ι₀
    · exact Pb.ι₀
  ι₁ := by
    rw [whiskerRight_homotopyFiberHom, ← homotopyFiberHom_leftUnitor a' b' h']
    congr 1
    · exact Pa.ι₁
    · exact Pb.ι₁

end PtHomotopy

/-! ### Pointed homotopies and paths -/

/-- `Δ[0]` has one simplex in each degree. -/
lemma stdSimplex_zero_eq {n : SimplexCategoryᵒᵖ} (w : (Δ[0] : SSet.{u}).obj n) :
    w = SSet.stdSimplex.const 0 0 n :=
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The path `A ⟶ Fun(Δ[1], W)` of a pointed homotopy `Δ[1]₊ ∧ A ⟶ W`. -/
def pathOfHomotopy {A W : PointedSSet.{u}}
    (H : PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u}) ⊗ A ⟶ W) :
    A.right ⟶ (ihom (Δ[1] : SSet.{u})).obj W.right :=
  curry ((PointedSSet.addBasepointForgetAdjunction.unit.app Δ[1] ▷ A.right) ≫
    PointedSSet.smashProj _ _ ≫ H.right)

/-- The path of a pointed homotopy ends at the map at the vertex `δ j`. -/
lemma pathOfHomotopy_pre {A W : PointedSSet.{u}}
    (H : PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u}) ⊗ A ⟶ W) (j : Fin 2) (g : A ⟶ W)
    (hj : PtSSet.ofVertex (some (cylinderVertex j)) ▷ A ≫ H = (λ_ A).hom ≫ g) :
    pathOfHomotopy H ≫ (pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app W.right =
      g.right ≫ SSet.KanComplex.toPoints W.right := by
  rw [pathOfHomotopy, curry_pre_app, SSet.KanComplex.toPoints, ← curry_natural_left]
  congr 1
  ext n ⟨w, a⟩
  obtain rfl := stdSimplex_zero_eq w
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg CommaMorphism.right hj) n)
    (PointedSSet.smashMk (PointedSSet.tensorUnitSimplex n) a)

/-- The path of a pointed homotopy is constant at the base point. -/
lemma hom_comp_pathOfHomotopy {A W : PointedSSet.{u}}
    (H : PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u}) ⊗ A ⟶ W) :
    A.hom ≫ pathOfHomotopy H = W.hom ≫ SSet.KanComplex.toPoints W.right ≫
      SSet.KanComplex.constPath W.right := by
  rw [pathOfHomotopy, ← curry_natural_left, SSet.KanComplex.toPoints,
    SSet.KanComplex.constPath, curry_pre_app, ← curry_natural_left]
  congr 1
  ext n ⟨v, w⟩
  obtain rfl := stdSimplex_zero_eq w
  exact (congrArg (H.right.app n) (PointedSSet.smashMk_point_right
    (X := PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u})) (Y := A) (some v))).trans
    (PointedSSet.app_point H n)

/-- The path of a pointed homotopy at the base point is the constant path. -/
lemma pathOfHomotopy_app_point {A W : PointedSSet.{u}}
    (H : PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u}) ⊗ A ⟶ W) :
    (pathOfHomotopy H).app _ (A.point (op ⦋0⦌)) = (SSet.KanComplex.constPath W.right).app _
      ((SSet.KanComplex.toPoints W.right).app _ (W.point (op ⦋0⦌))) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (hom_comp_pathOfHomotopy H) (op ⦋0⦌))
    (SSet.stdSimplex.const 0 0 (op ⦋0⦌))
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, PointedSSet.point] using h

/-- The adjoint `Δ[1] × T ⟶ X` of a path is natural in the degree. -/
lemma uncurry_map_simplex {T X : SSet.{u}} (H : T ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    {n m : SimplexCategoryᵒᵖ} (g : n ⟶ m) (p : ((Δ[1] : SSet.{u}) ⊗ T).obj n) :
    (uncurry H).app m (((Δ[1] : SSet.{u}) ⊗ T).map g p) = X.map g ((uncurry H).app n p) :=
  ConcreteCategory.congr_hom ((uncurry H).naturality g) p

/-- The map `Δ[1] × A ⟶ W` of a path that is constant at the base point, on simplices: `none` and
the base point go to the base point. -/
def homotopyOfPathApp {A W : PointedSSet.{u}} (H : A.right ⟶ (ihom (Δ[1] : SSet.{u})).obj W.right) :
    (PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u})).right ⊗ A.right ⟶ W.right where
  app n := TypeCat.ofHom fun p ↦ Option.elim p.1 (W.point n) (fun v ↦ (uncurry H).app n (v, p.2))
  naturality n m g := by
    ext ⟨x, a⟩
    cases x with
    | none => exact (W.map_point g).symm
    | some v => exact uncurry_map_simplex H g (v, a)

/-- The value of the adjoint of a path that is constant at the base point, at the base point. -/
lemma uncurry_app_point {A W : PointedSSet.{u}} (H : A.right ⟶ (ihom (Δ[1] : SSet.{u})).obj W.right)
    (hH : A.hom ≫ H = W.hom ≫ SSet.KanComplex.toPoints W.right ≫
      SSet.KanComplex.constPath W.right) (n : SimplexCategoryᵒᵖ) (v : (Δ[1] : SSet.{u}).obj n) :
    (uncurry H).app n (v, A.point n) = W.point n := by
  have e : (Δ[1] : SSet.{u}) ◁ A.hom ≫ uncurry H =
      (Δ[1] : SSet.{u}) ◁ W.hom ≫ SSet.stdSimplex.σ 0 ▷ W.right ≫
        SemiCartesianMonoidalCategory.snd _ _ := by
    rw [← uncurry_natural_left, hH, uncurry_natural_left, SSet.KanComplex.constPath,
      SSet.KanComplex.uncurry_comp_pre_app, SSet.KanComplex.toPoints, uncurry_curry]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e n)
    ((v, SSet.stdSimplex.const 0 0 n) : (Δ[1] : SSet.{u}).obj n × (Δ[0] : SSet.{u}).obj n)

/-- **The pointed homotopy `Δ[1]₊ ∧ A ⟶ W` of a path `A ⟶ Fun(Δ[1], W)` that is constant at the
base point.** -/
def homotopyOfPath {A W : PointedSSet.{u}} (H : A.right ⟶ (ihom (Δ[1] : SSet.{u})).obj W.right)
    (hH : A.hom ≫ H = W.hom ≫ SSet.KanComplex.toPoints W.right ≫
      SSet.KanComplex.constPath W.right) :
    PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u}) ⊗ A ⟶ W :=
  PointedSSet.smashLift (homotopyOfPathApp H) (fun _ _ ↦ rfl) (fun n x ↦ by
    cases x with
    | none => rfl
    | some v => exact uncurry_app_point H hH n v)

/-- The pointed homotopy of a path on `v ∧ a` is the path of `a` at `v`. -/
lemma homotopyOfPath_app_some {A W : PointedSSet.{u}}
    (H : A.right ⟶ (ihom (Δ[1] : SSet.{u})).obj W.right)
    (hH : A.hom ≫ H = W.hom ≫ SSet.KanComplex.toPoints W.right ≫
      SSet.KanComplex.constPath W.right) {n : SimplexCategoryᵒᵖ} (v : (Δ[1] : SSet.{u}).obj n)
    (a : A.right.obj n) :
    (homotopyOfPath H hH).right.app n
      (PointedSSet.smashMk (X := PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u})) (some v) a) =
      (uncurry H).app n (v, a) :=
  rfl

/-- The non-base-point simplex of `S⁰` goes to the vertex `δ j` of `Δ[1]₊`. -/
lemma ofVertex_cylinderVertex_app (j : Fin 2) (n : SimplexCategoryᵒᵖ) :
    (PtSSet.ofVertex (X := PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u}))
      (some (cylinderVertex.{u} j))).right.app n (PointedSSet.tensorUnitSimplex n) =
      (some ((SSet.stdSimplex.δ j).app n (SSet.stdSimplex.const 0 0 n)) :
        Option ((Δ[1] : SSet.{u}).obj n)) :=
  rfl

/-- The pointed homotopy of a path is the given map at the vertex `δ j` when the path is. -/
lemma homotopyOfPath_ι {A W : PointedSSet.{u}} (H : A.right ⟶ (ihom (Δ[1] : SSet.{u})).obj W.right)
    (hH : A.hom ≫ H = W.hom ≫ SSet.KanComplex.toPoints W.right ≫
      SSet.KanComplex.constPath W.right) (j : Fin 2) (g : A ⟶ W)
    (hj : H ≫ (pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app W.right =
      g.right ≫ SSet.KanComplex.toPoints W.right) :
    PtSSet.ofVertex (some (cylinderVertex j)) ▷ A ≫ homotopyOfPath H hH = (λ_ A).hom ≫ g := by
  refine PointedSSet.tensor_ext fun n s a ↦ ?_
  rcases PointedSSet.eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
  · exact (congrArg _ (PointedSSet.smashMk_point_left a)).trans ((PointedSSet.app_point _ n).trans
      ((PointedSSet.app_point _ n).symm.trans (congrArg _ (PointedSSet.smashMk_point_left a).symm)))
  · have e : (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ A.right ≫ uncurry H =
        SemiCartesianMonoidalCategory.snd _ _ ≫ g.right := by
      rw [← SSet.KanComplex.uncurry_comp_pre_app, hj, uncurry_natural_left,
        SSet.KanComplex.toPoints, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd]
    simp only [Under.comp_right, NatTrans.comp_app, ConcreteCategory.comp_apply,
      PointedSSet.whiskerRight_app_smashMk, ofVertex_cylinderVertex_app,
      PointedSSet.leftUnitor_hom_app_smashMk, homotopyOfPath_app_some]
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e n)
      ((SSet.stdSimplex.const 0 0 n, a) : (Δ[0] : SSet.{u}).obj n × A.right.obj n)
    simp only [NatTrans.comp_app, Monoidal.tensorObj_obj, Monoidal.whiskerRight_app,
      ConcreteCategory.comp_apply, SSet.whiskerRight_app_apply, Functor.Monoidal.snd_app] at e'
    exact e'


/-- **Pointed-homotopic maps agree on homotopy groups**, at each object where the target is a
Kan complex. -/
theorem PtHomotopy.π_map_eq {A W : Cᵒᵖ ⥤ PointedSSet.{u}} {h h' : A ⟶ W}
    (P : PtHomotopy C h h') (V : Cᵒᵖ) [SSet.KanComplex (W.obj V).right] {n : ℕ}
    (a : SSet.KanComplex.π (n + 1) (A.obj V).right ((A.obj V).point (op ⦋0⦌))) :
    SSet.KanComplex.π.map (h.app V).right (PointedSSet.app_point _ _) a =
      SSet.KanComplex.π.map (h'.app V).right (PointedSSet.app_point _ _) a :=
  SSet.KanComplex.π_map_eq_of_path _ _ (pathOfHomotopy (P.H.app V))
    (pathOfHomotopy_pre _ 0 _ (NatTrans.congr_app P.ι₀ V))
    (pathOfHomotopy_pre _ 1 _ (NatTrans.congr_app P.ι₁ V)) _ _ (pathOfHomotopy_app_point _) a

/-- **A path constant at the base point is a pointed homotopy**: a map `A ⟶ W ^ Δ[1]` of the
underlying presheaves, constant at the base point, with ends `h` and `h'`. -/
def PtHomotopy.ofPath {A W : Cᵒᵖ ⥤ PointedSSet.{u}} {h h' : A ⟶ W}
    (H : (forget C).obj A ⟶ ((cotensor C).obj (op (Δ[1] : SSet.{u}))).obj ((forget C).obj W))
    (hH : ∀ V, (A.obj V).hom ≫ H.app V = (W.obj V).hom ≫
      SSet.KanComplex.toPoints (W.obj V).right ≫ SSet.KanComplex.constPath (W.obj V).right)
    (h₀ : ∀ V, H.app V ≫
      (pre (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (W.obj V).right =
      (h.app V).right ≫ SSet.KanComplex.toPoints (W.obj V).right)
    (h₁ : ∀ V, H.app V ≫
      (pre (SSet.stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (W.obj V).right =
      (h'.app V).right ≫ SSet.KanComplex.toPoints (W.obj V).right) :
    PtHomotopy C h h' where
  H :=
    { app V := homotopyOfPath (H.app V) (hH V)
      naturality V V' f := by
        refine PointedSSet.tensor_ext fun n x a ↦ ?_
        cases x with
        | none =>
          have hp :
              PointedSSet.smashMk ((PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u})).point n) a =
              (PointedSSet.addBasepoint.obj (Δ[1] : SSet.{u}) ⊗ A.obj V).point n :=
            PointedSSet.smashMk_point_left a
          exact (congrArg _ hp).trans ((PointedSSet.app_point _ n).trans
            ((PointedSSet.app_point _ n).symm.trans (congrArg _ hp.symm)))
        | some v =>
          have e : (Δ[1] : SSet.{u}) ◁ (A.map f).right ≫ uncurry (H.app V') =
              uncurry (H.app V) ≫ (W.map f).right := by
            exact (uncurry_natural_left (A := (Δ[1] : SSet.{u})) (A.map f).right
              (H.app V')).symm.trans
              ((congrArg uncurry (H.naturality f)).trans
                (uncurry_natural_right (A := (Δ[1] : SSet.{u})) (H.app V) (W.map f).right))
          have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e n)
            ((v, a) : (Δ[1] : SSet.{u}).obj n × (A.obj V).right.obj n)
          simp only [NatTrans.comp_app, Monoidal.tensorObj_obj, Monoidal.whiskerLeft_app,
            ConcreteCategory.comp_apply, SSet.whiskerLeft_app_apply] at e'
          exact e' }
  ι₀ := NatTrans.ext (funext fun V ↦ homotopyOfPath_ι _ (hH V) 0 _ (h₀ V))
  ι₁ := NatTrans.ext (funext fun V ↦ homotopyOfPath_ι _ (hH V) 1 _ (h₁ V))

open SSet.KanComplex in
/-- Two maps to a fibrant presheaf that agree along a map with the left lifting property against
the `J`-fibrations are the ends of a map to the path object `Y ^ Δ[1]`, constant along that map
(the frame version of `SPsh.exists_path_of_comp_eq`). -/
theorem exists_path_of_comp_eq [MonoidalClosed (Cᵒᵖ ⥤ SSet.{u})] [HasLimitsOfShape Cᵒᵖ SSet.{u}]
    {F : SPshFrame C} (D : CotensorData F) {A B Y : Cᵒᵖ ⥤ SSet.{u}} (hY : F.IsFibrant Y)
    (i : A ⟶ B) (hi : F.J.rlp.llp i) (g g' : B ⟶ Y) (h : i ≫ g = i ≫ g') :
    ∃ H : B ⟶ ((cotensor C).obj (op (Δ[1] : SSet.{u}))).obj Y,
      (∀ V, H.app V ≫ (pre (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
        g.app V ≫ toPoints (Y.obj V)) ∧
      (∀ V, H.app V ≫ (pre (SSet.stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
        g'.app V ≫ toPoints (Y.obj V)) ∧
      ∀ V, i.app V ≫ H.app V = i.app V ≫ g.app V ≫ toPoints (Y.obj V) ≫ constPath (Y.obj V) := by
  let ends : B ⟶ ((cotensor C).obj (op (∂Δ[1] : SSet.{u}))).obj Y :=
    { app V := boundaryOnePair (g.app V ≫ toPoints (Y.obj V)) (g'.app V ≫ toPoints (Y.obj V))
      naturality V W f := boundaryOnePair_natural (B.map f) (Y.map f) _ _ _ _
        (comp_toPoints_natural _ _ _ _ (g.naturality f))
        (comp_toPoints_natural _ _ _ _ (g'.naturality f)) }
  let top : A ⟶ ((cotensor C).obj (op (Δ[1] : SSet.{u}))).obj Y :=
    { app V := (i ≫ g).app V ≫ toPoints (Y.obj V) ≫ constPath (Y.obj V)
      naturality V W f := comp_toPoints_constPath_natural (A.map f) (Y.map f) _ _
        ((i ≫ g).naturality f) }
  have hres := IsFibrant.rlp_cotensor_map D hY (SSet.boundary.{u} 1).ι
  have := hi _ hres
  have sq : CommSq top i (((cotensor C).map (SSet.boundary.{u} 1).ι.op).app Y) ends := ⟨by
    ext V : 2
    exact ((congrArg (· ≫ (pre (SSet.boundary.{u} 1).ι).app (Y.obj V))
      (Category.assoc _ _ _).symm).trans
      (comp_constPath_pre_boundary (i.app V) (g.app V ≫ toPoints (Y.obj V))
        (g'.app V ≫ toPoints (Y.obj V)) ((i ≫ g).app V ≫ toPoints (Y.obj V))
        (Category.assoc _ _ _).symm
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun t ↦ t.app V ≫ toPoints (Y.obj V)) h.symm))))⟩
  have hl (j : Fin 2) (V : Cᵒᵖ) :
      sq.lift.app V ≫ (pre (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app (Y.obj V) =
        ![g.app V ≫ toPoints (Y.obj V), g'.app V ≫ toPoints (Y.obj V)] j :=
    comp_pre_δ_of_comp_pre_boundary _ _ _ (congrArg (fun t ↦ t.app V) sq.fac_right) j
  exact ⟨sq.lift, hl 0, hl 1, fun V ↦
    (congrArg (fun t ↦ t.app V) sq.fac_left).trans (Category.assoc _ _ _)⟩

/-- **Two extensions to the fibrant replacement are pointed homotopic**: maps `R X ⟶ W` to a
fibrant pointed space that agree on `X`. -/
theorem nonempty_ptHomotopy_of_comp_eq [MonoidalClosed (Cᵒᵖ ⥤ SSet.{u})]
    [HasLimitsOfShape Cᵒᵖ SSet.{u}] [EssentiallySmall.{u} C] {F : SPshFrame C}
    (D : CotensorData F) {X W : Cᵒᵖ ⥤ PointedSSet.{u}} (hW : F.IsFibrant ((forget C).obj W))
    (l l' : F.pointedFibrantReplacement X ⟶ W)
    (h : F.toPointedFibrantReplacement X ≫ l = F.toPointedFibrantReplacement X ≫ l') :
    Nonempty (PtHomotopy C l l') := by
  obtain ⟨H, h₀, h₁, hA⟩ := exists_path_of_comp_eq D hW
    (F.toFibrantReplacement.app ((forget C).obj X)) (F.toFibrantReplacement_mem _)
    ((forget C).map l) ((forget C).map l') (congrArg (fun t ↦ (forget C).map t) h)
  refine ⟨PtHomotopy.ofPath H (fun V ↦ ?_) h₀ h₁⟩
  rw [← Under.w ((F.toPointedFibrantReplacement X).app V)]
  change ((X.obj V).hom ≫ (F.toFibrantReplacement.app ((forget C).obj X)).app V) ≫ H.app V = _
  refine (Category.assoc _ _ _).trans ((congrArg _ (hA V)).trans ?_)
  have hw := Under.w ((F.toPointedFibrantReplacement X ≫ l).app V)
  calc _ = ((X.obj V).hom ≫ (F.toFibrantReplacement.app ((forget C).obj X)).app V ≫
        (l.app V).right) ≫ SSet.KanComplex.toPoints (W.obj V).right ≫
          SSet.KanComplex.constPath (W.obj V).right := by simp only [Category.assoc]; rfl
    _ = _ := congrArg (· ≫ _) hw

end SPshFrame

end AtlasOfSpheres
