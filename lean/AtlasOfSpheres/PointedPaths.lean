import AtlasOfSpheres.PointedCircle
import AtlasOfSpheres.KanFibration
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Closed
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.Fibration
import TauCeti.AlgebraicTopology.SimplicialSet.Pointed.PullbackHom
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Cylinder
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence

/-!
# The path fibration of a pointed Kan complex, and `π_{n+1}(Map_*(S¹, K)) ⟶ π_{n+2}(K)`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a pointed Kan complex `K`, in TauCeti's pointed mapping simplicial sets:

* `PtSSet.interval`, `PtSSet.boundaryInterval`, `PtSSet.circle = Δ[1]/∂Δ[1]` with the quotient map
  `PtSSet.circleQuotient` are in `PointedCircle.lean`.
* The path fibration `Map_*(Δ[1], K) ⟶ Map_*(∂Δ[1], K)` (`PtSSet.pathMap`, a Kan fibration by
  TauCeti's `fibration_pre`). Its total space lifts against the monomorphisms
  (`PtSSet.rlp_paths`: the vertex `1` of `Δ[1]` is anodyne), so it has trivial homotopy groups, and
  the connecting map of TauCeti's long exact sequence is an isomorphism
  `π_{n+2}(Map_*(∂Δ[1], K)) ≃ π_{n+1}(Ω K)` (`PtSSet.δIso`), where `Ω K` is the fibre over the base
  point (`PtSSet.loopFiber`).
* `PtSSet.evZero : Map_*(∂Δ[1], K) ⟶ K`, the evaluation at the vertex `0`, with the section
  `PtSSet.toEnds` (`z ↦ (0 ↦ z, 1 ↦ *)`); the two are inverse isomorphisms
  (`PtSSet.toEnds_evZero`, `PtSSet.evZero_toEnds`).
* `PtSSet.loopPi K q hq n : π_{n+1}(Map_*(C, K)) →* π_{n+2}(K)` for a based map `q : Δ[1] ⟶ C`
  that is zero on `∂Δ[1]`: restriction along `q` to the fibre, the inverse of the connecting
  isomorphism, and the evaluation at the vertex `0`. Natural in `K` (`PtSSet.loopPi_natural`).
  For `C` the circle and `q` the quotient map the restriction along `q` is an isomorphism onto
  the fibre (the circle is a pushout), so the map is bijective: `PointedLoops.lean`.

Only positive degrees: in degree `0` the connecting map is a map of pointed sets.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial TauCeti HomotopicalAlgebra
open SSet.KanComplex SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

/-- The inclusion of either vertex of the interval is anodyne. -/
lemma KanAux.anodyneExtensions_δ (j : Fin 2) :
    SSet.anodyneExtensions (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
  have hiso : IsIso (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) Δ[1]) :=
    ⟨CartesianMonoidalCategory.lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _),
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp), by simp⟩
  have key : ∀ i : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1], SSet.anodyneExtensions i →
      i ≫ CartesianMonoidalCategory.snd _ _ = SSet.stdSimplex.δ j →
      SSet.anodyneExtensions (SSet.stdSimplex.δ j : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    fun i hi h ↦ h ▸ MorphismProperty.comp_mem _ _ _ hi (.of_isIso _)
  fin_cases j
  · exact key _ (SSet.anodyneExtensions_ι₁ _) (by
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl)
  · exact key _ (SSet.anodyneExtensions_ι₀ _) (by
      apply SSet.yonedaEquiv.injective; ext i; fin_cases i; rfl)

namespace PtSSet

/-! ### The boundary of the interval as a `0`-sphere -/

/-- The boundary of the interval is a `0`-sphere: the vertex `0` goes to the vertex of the unit
`S⁰` that is not the base point. -/
def boundaryIntervalToUnit : boundaryInterval.{u} ⟶ 𝟙_ PointedSSet.{u} :=
  Under.homMk (SSet.boundary.descOne (PointedSSet.tensorUnitSimplex _)
    ((𝟙_ PointedSSet.{u}).point _))
    ((SSet.boundary.ι_descOne _ _ 0).trans (PointedSSet.hom_eq_const _).symm)

/-! ### Zero maps -/

/-- The smash product of a zero map with a map is zero. -/
lemma zero_tensorHom {X X' Y Y' : PointedSSet.{u}} (a : Y ⟶ Y') :
    (0 : X ⟶ X') ⊗ₘ a = 0 := by
  refine PointedSSet.tensor_ext fun n x y ↦ ?_
  rw [PointedSSet.tensorHom_app_smashMk, zero_app_apply, zero_app_apply, PointedSSet.smashMk_point_left]

/-- The adjoint of a zero map is zero. -/
lemma curry_zero (A Y K : PointedSSet.{u}) : MonoidalClosed.curry (0 : A ⊗ Y ⟶ K) = 0 := by
  have := MonoidalClosed.curry_natural_left (0 : Y ⟶ Y) (0 : A ⊗ Y ⟶ K)
  rwa [comp_zero, zero_comp] at this

/-- Restriction along a zero map is zero. -/
lemma pre_zero_app (A X K : PointedSSet.{u}) :
    (MonoidalClosed.pre (0 : A ⟶ X)).app K = 0 := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, ← tensorHom_id, zero_tensorHom, zero_comp,
    ← MonoidalClosed.curry_eq_iff, curry_zero]

variable (K : PointedSSet.{u})

/-- The based paths `Map_*(Δ[1], K)`. -/
abbrev paths : PointedSSet.{u} := (PointedSSet.ihom interval).obj K

/-- `Map_*(∂Δ[1], K)`. -/
abbrev ends : PointedSSet.{u} := (PointedSSet.ihom boundaryInterval).obj K

/-- The path fibration `Map_*(Δ[1], K) ⟶ Map_*(∂Δ[1], K)`. -/
abbrev pathMap : paths K ⟶ ends K := (MonoidalClosed.pre boundaryIntervalι).app K

variable [SSet.KanComplex K.right]

/-- The based paths lift against the monomorphisms: a contractible Kan complex. -/
lemma rlp_paths :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SSet.stdSimplex.isTerminalObj₀.from (paths K).right) :=
  MorphismProperty.of_isPullback (PointedSSet.basedMaps_isPullback interval K)
    (SSet.rlp_monomorphisms_pre_app (KanAux.anodyneExtensions_δ 0) K.right)

instance : SSet.KanComplex (paths K).right := PointedSSet.kanComplex_ihom _ K

instance : SSet.KanComplex (ends K).right := PointedSSet.kanComplex_ihom _ K

instance : Fibration (pathMap K).right := PointedSSet.fibration_pre _ K

instance (n : ℕ) (x : (paths K).right _⦋0⦌) : Subsingleton (π (n + 1) (paths K).right x) :=
  KanAux.subsingleton_π_succ_of_rlp SSet.stdSimplex.isTerminalObj₀ _ (rlp_paths K) n x

/-- The loops of `K`, as the fibre of the path fibration over the base point. -/
abbrev loopFiber : SSet.{u} := (SSet.fiber (pathMap K).right ((ends K).point (op ⦋0⦌)) : SSet.{u})

omit [SSet.KanComplex K.right] in
lemma pathMap_app_point :
    (pathMap K).right.app _ ((paths K).point (op ⦋0⦌)) = (ends K).point (op ⦋0⦌) :=
  PointedSSet.app_point _ _

/-- The base point of the loops: the constant path. -/
abbrev loopFiberPoint : (loopFiber K) _⦋0⦌ := SSet.fiber.basePoint _ (pathMap_app_point K)

/-- The connecting isomorphism `π_{n+2}(Map_*(∂Δ[1], K)) ≃ π_{n+1}(Ω K)` of the path fibration. -/
def δIso (n : ℕ) :
    π (n + 2) (ends K).right ((ends K).point (op ⦋0⦌)) ≃*
      π (n + 1) (loopFiber K) (loopFiberPoint K) :=
  KanAux.δEquiv (pathMap K).right (pathMap_app_point K) n

/-! ### Evaluation at the vertex `0` -/

/-- A constant map is its vertex on vertices. -/
lemma const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (a : X _⦋0⦌) :
    (SSet.const y : X ⟶ Y).app (op ⦋0⦌) a = y :=
  (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ ↦ Y.map g.op y)
    (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans
    (ConcreteCategory.congr_hom (Y.map_id _) y)

/-- The vertex `0` of `∂Δ[1]`, the one that is not the base point. -/
def boundaryVertexZero : (boundaryInterval.{u}).right _⦋0⦌ :=
  (SSet.boundary.ι (n := 0) 1).app _ (SSet.stdSimplex.obj₀Equiv.symm 0)

/-- The `0`-sphere, as the boundary of the interval. -/
def unitToBoundaryInterval : 𝟙_ PointedSSet.{u} ⟶ boundaryInterval :=
  ofVertex boundaryVertexZero

lemma unitToBoundaryInterval_comp :
    unitToBoundaryInterval.{u} ≫ boundaryIntervalToUnit = 𝟙 _ := by
  refine (ofVertex_comp _ _).trans (unit_hom_ext ((ofVertex_app_zero _).trans ?_))
  have := congrArg (fun g ↦ g.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0))
    (SSet.boundary.ι_descOne (PointedSSet.tensorUnitSimplex.{u} (op ⦋0⦌))
      ((𝟙_ PointedSSet.{u}).point _) 1)
  exact this.trans (const_app_zero _ _)

/-- A map from the point is the constant map at its vertex. -/
lemma eq_const_of_stdSimplex_zero {X : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ X) :
    f = SSet.const (f.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
  have h : SSet.yonedaEquiv f = f.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) :=
    congrArg (f.app _) (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  rw [← h, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

/-- The boundary of the interval is the `0`-sphere, the other composite. -/
lemma boundaryIntervalToUnit_comp :
    boundaryIntervalToUnit.{u} ≫ unitToBoundaryInterval = 𝟙 _ := by
  ext : 1
  apply SSet.boundary.hom_ext
  intro i
  fin_cases i
  · exact (Under.w (boundaryIntervalToUnit.{u} ≫ unitToBoundaryInterval)).trans
      (Category.comp_id _).symm
  · change SSet.boundary.ι 1 ≫ SSet.boundary.descOne _ _ ≫ (ofVertex boundaryVertexZero).right =
      SSet.boundary.ι 1 ≫ 𝟙 _
    rw [SSet.boundary.ι_descOne_assoc, Category.comp_id]
    change SSet.const _ ≫ _ = _
    rw [SSet.const_comp, ofVertex_app_zero]
    exact (eq_const_of_stdSimplex_zero _).symm

/-- Evaluation of a based map from `∂Δ[1]` at the vertex `0`. -/
def evZero : PointedSSet.ihom boundaryInterval.{u} ⟶ 𝟭 PointedSSet.{u} :=
  MonoidalClosed.pre unitToBoundaryInterval ≫ MonoidalClosed.unitNatIso.inv

/-- `z ↦ (0 ↦ z, 1 ↦ *)`, the inverse of the evaluation at the vertex `0` on one side. -/
def toEnds : 𝟭 PointedSSet.{u} ⟶ PointedSSet.ihom boundaryInterval.{u} :=
  MonoidalClosed.unitNatIso.hom ≫ MonoidalClosed.pre boundaryIntervalToUnit

lemma toEnds_evZero : toEnds.{u} ≫ evZero = 𝟙 _ := by
  change (MonoidalClosed.unitNatIso.hom ≫ MonoidalClosed.pre _) ≫
    (MonoidalClosed.pre _ ≫ MonoidalClosed.unitNatIso.inv) = 𝟙 _
  rw [Category.assoc, ← Category.assoc (MonoidalClosed.pre _), ← MonoidalClosed.pre_map,
    unitToBoundaryInterval_comp, MonoidalClosed.pre_id, Category.id_comp, Iso.hom_inv_id]

/-- The evaluation at the vertex `0` is an isomorphism, the other composite. -/
lemma evZero_toEnds : evZero.{u} ≫ toEnds = 𝟙 _ := by
  change (MonoidalClosed.pre _ ≫ MonoidalClosed.unitNatIso.inv) ≫
    (MonoidalClosed.unitNatIso.hom ≫ MonoidalClosed.pre _) = 𝟙 _
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalClosed.pre_map,
    boundaryIntervalToUnit_comp, MonoidalClosed.pre_id]

/-- Evaluation at the vertex `0`, for one pointed simplicial set. -/
def evZeroAt : ends K ⟶ K := evZero.app K

/-! ### Loops and the fibre of the path fibration -/

section Loops

variable {C : PointedSSet.{u}} (q : interval ⟶ C)
  (hq : boundaryIntervalι ≫ q = 0)

omit [SSet.KanComplex K.right] in
include hq in
lemma pre_comp_pathMap :
    (MonoidalClosed.pre q).app K ≫ (MonoidalClosed.pre boundaryIntervalι).app K = 0 :=
  (congrArg (fun t ↦ t.app K) (MonoidalClosed.pre_map boundaryIntervalι q)).symm.trans
    ((congrArg (fun m ↦ (MonoidalClosed.pre m).app K) hq).trans (pre_zero_app _ _ K))

/-- The based maps from `C` as loops, for a based map `q : Δ[1] ⟶ C` that is zero on `∂Δ[1]`:
restriction along `q`. -/
def loopToFiber : ((PointedSSet.ihom C).obj K).right ⟶ loopFiber K :=
  SSet.fiber.lift ((MonoidalClosed.pre q).app K).right _ _
    ((congrArg (fun m ↦ m.right) (pre_comp_pathMap K q hq)).trans (zero_right _ _))

omit [SSet.KanComplex K.right] in
lemma loopToFiber_app_point :
    (loopToFiber K q hq).app _ (((PointedSSet.ihom C).obj K).point (op ⦋0⦌)) = loopFiberPoint K :=
  Subtype.ext (PointedSSet.app_point ((MonoidalClosed.pre q).app K) _)

/-- The map `π_{n+1}(Map_*(C, K)) ⟶ π_{n+2}(K)` for a based map `q : Δ[1] ⟶ C` that is zero on
`∂Δ[1]`: restriction along `q` to the fibre of the path fibration, the inverse of the connecting
isomorphism, and the evaluation at the vertex `0`. For the circle `C = Δ[1]/∂Δ[1]` the first map
is an isomorphism and the composite bijective (`PtSSet.loopPi_circle_bijective`,
`PointedLoops.lean`). -/
def loopPi (n : ℕ) :
    π (n + 1) ((PointedSSet.ihom C).obj K).right (((PointedSSet.ihom C).obj K).point (op ⦋0⦌)) →*
      π (n + 2) K.right (K.point (op ⦋0⦌)) :=
  (π.mapHom (evZeroAt K).right (PointedSSet.app_point (evZeroAt K) _)).comp
    ((δIso K n).symm.toMonoidHom.comp
      (π.mapHom (loopToFiber K q hq) (loopToFiber_app_point K q hq)))

end Loops

/-! ### Naturality -/

section Natural

variable {K} {K' : PointedSSet.{u}} [SSet.KanComplex K'.right] (f : K ⟶ K')

omit [SSet.KanComplex K.right] [SSet.KanComplex K'.right] in
lemma pathMap_natural :
    ((PointedSSet.ihom interval).map f).right ≫ (pathMap K').right =
      (pathMap K).right ≫ ((PointedSSet.ihom boundaryInterval).map f).right :=
  congrArg (fun m ↦ m.right) ((MonoidalClosed.pre boundaryIntervalι).naturality f)

/-- The map between the fibres of the path fibrations that a based map induces. -/
def loopFiberMap : loopFiber K ⟶ loopFiber K' :=
  KanAux.fiberMap _ _ (pathMap_natural f) ((ends K).point (op ⦋0⦌))
    (PointedSSet.app_point ((PointedSSet.ihom boundaryInterval).map f) _)

omit [SSet.KanComplex K.right] [SSet.KanComplex K'.right] in
lemma loopFiberMap_app_point : (loopFiberMap f).app _ (loopFiberPoint K) = loopFiberPoint K' :=
  KanAux.fiberMap_app_basePoint _ _ _ _ _
    (PointedSSet.app_point ((PointedSSet.ihom interval).map f) _) _

/-- The inverse of the connecting isomorphism is natural. -/
lemma δIso_symm_natural (n : ℕ) (y : π (n + 1) (loopFiber K) (loopFiberPoint K)) :
    (δIso K' n).symm (π.map (loopFiberMap f) (loopFiberMap_app_point f) y) =
      π.map ((PointedSSet.ihom boundaryInterval).map f).right
        (PointedSSet.app_point ((PointedSSet.ihom boundaryInterval).map f) _)
        ((δIso K n).symm y) := by
  apply (δIso K' n).injective
  rw [MulEquiv.apply_symm_apply]
  obtain ⟨x, rfl⟩ := (δIso K n).surjective y
  rw [MulEquiv.symm_apply_apply]
  exact KanAux.δ_natural _ _ (pathMap_natural f) (pathMap_app_point K) (pathMap_app_point K')
    (PointedSSet.app_point ((PointedSSet.ihom interval).map f) _) _ (n + 1) x

variable {C : PointedSSet.{u}} (q : interval ⟶ C)
  (hq : boundaryIntervalι ≫ q = 0)

omit [SSet.KanComplex K.right] [SSet.KanComplex K'.right] in
lemma loopToFiber_natural :
    loopToFiber K q hq ≫ loopFiberMap f =
      ((PointedSSet.ihom C).map f).right ≫ loopToFiber K' q hq := by
  rw [← cancel_mono (SSet.fiber _ _).ι]
  exact (congrArg (fun m ↦ m.right) ((MonoidalClosed.pre q).naturality f)).symm

/-- The map `π_{n+1}(Map_*(C, K)) ⟶ π_{n+2}(K)` is natural in `K`. -/
theorem loopPi_natural (n : ℕ)
    (a : π (n + 1) ((PointedSSet.ihom C).obj K).right
      (((PointedSSet.ihom C).obj K).point (op ⦋0⦌))) :
    loopPi K' q hq n (π.map ((PointedSSet.ihom C).map f).right
        (PointedSSet.app_point ((PointedSSet.ihom C).map f) _) a) =
      π.map f.right (PointedSSet.app_point f _) (loopPi K q hq n a) := by
  change π.map (evZeroAt K').right _ ((δIso K' n).symm (π.map (loopToFiber K' q hq) _ _)) =
    π.map f.right _ (π.map (evZeroAt K).right _ ((δIso K n).symm (π.map (loopToFiber K q hq) _ a)))
  rw [KanAux.π_map_map_eq _ (loopToFiber K' q hq) (loopToFiber K q hq) (loopFiberMap f)
      (loopToFiber_natural f q hq).symm _ _ (loopToFiber_app_point K q hq)
      (loopFiberMap_app_point f) a,
    δIso_symm_natural]
  exact KanAux.π_map_map_eq _ _ _ _ (congrArg (fun m ↦ m.right) (evZero.naturality f)) _ _ _ _ _

end Natural


end PtSSet
end AtlasOfSpheres
