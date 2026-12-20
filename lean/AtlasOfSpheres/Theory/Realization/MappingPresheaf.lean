import AtlasOfSpheres.Theory.Motivic.MotivicFibrantCriterion
import AtlasOfSpheres.Theory.Equivariant.EquivariantMapping
import TauCeti.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The mapping presheaf of a realization functor is motivically fibrant

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A `Realization S H` is a functor `T` from the smooth `S`-schemes of finite type to locally compact
spaces with a family `H` of natural self-maps (the action of a group, such as complex conjugation),
with `T(∅) = ∅`, `T(𝔸¹_U) ≃ T(U)` and `T(𝔾ₘ × U) ≅ T(𝔾ₘ) × T(U)`, for which the double mapping
cylinder of a distinguished square is equivariantly homotopy equivalent to `T(X)`.

For a space `K` with self-maps indexed by `H`, `Realization.mapPresheaf` is the simplicial presheaf
`U ↦ Sing Map_H(G × T(U), K)`, `G` a locally compact `H`-space. It is motivically fibrant, that
is, it has the right lifting property against `motivicJ S`. So a map `X ⟶ Sing Map_H(T(-), K)`
extends over the motivic fibrant replacement of `X`; this is what the realization maps are built
from. The proof checks the fibrancy criterion of `MotivicFibrantCriterion.lean`: the values are
Kan complexes (singular complexes), the value at `∅` is a point, `𝔸¹`-invariance comes from
`T(𝔸¹_U) ≃ T(U)`, descent for a distinguished square from the double mapping cylinder
(`Realization.squareDescent`), and the `𝔾ₘ`-generators by induction, since `Y ↦ Y(𝔾ₘ × -)` turns
the mapping presheaf for `G` into the one for `G × T(𝔾ₘ)` (`Realization.gmShiftIso`).

## Main definitions

* `Realization S H`: the data of a realization functor.
* `Realization.mapPresheaf`: the mapping presheaf `U ↦ Sing Map_H(G × T(U), K)`.
* `Realization.squareDescent`: its descent data for a distinguished square.

## Main results

* `Realization.isMotivicFibrant_mapPresheaf`: the mapping presheaf is motivically fibrant.
* `Realization.exists_squareDescent_lift`, `Realization.squareDescent_hom_ext`: the universal
  property of the homotopy pullback on a distinguished square.

## Generality

Any base scheme `S`, any index type `H` of self-maps (not necessarily a group action), `G` locally
compact and `K` any space; the realizations over `ℂ` and over `ℝ` (with complex conjugation) are
the instances used in the atlas.

## References

None read for this file: the strategy (fibrancy of mapping presheaves via a descent criterion) is
ours, after the fibrancy criterion of `MotivicFibrantCriterion.lean`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite unitInterval Simplicial MonoidalCategory
  MonoidalClosed


noncomputable section

namespace AtlasOfSpheres

/-- A commutative square of spaces gives one of singular simplicial sets. -/
theorem toSSet_comp_congr {X Y Y' Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ Y'}
    {g' : Y' ⟶ Z} (h : f ≫ g = f' ≫ g') :
    TopCat.toSSet.map f ≫ TopCat.toSSet.map g = TopCat.toSSet.map f' ≫ TopCat.toSSet.map g' := by
  rw [← Functor.map_comp, h, Functor.map_comp]

/-- An equivariant homotopy equivalence: `φ : B ⟶ A` with an inverse up to homotopy. -/
structure IsEqHomotopyEquiv {H : Type*} {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (α : H → C(A, A)) (β : H → C(B, B)) (φ : C(B, A)) : Prop where
  comm (h : H) (b : B) : φ (β h b) = α h (φ b)
  exists_inverse : ∃ (ψ : C(A, B)) (Φ : C(I × B, B)) (Ψ : C(I × A, A)),
    (∀ h a, ψ (α h a) = β h (ψ a)) ∧
    (∀ t h b, Φ (t, β h b) = β h (Φ (t, b))) ∧ (∀ b, Φ (0, b) = ψ (φ b)) ∧ (∀ b, Φ (1, b) = b) ∧
    (∀ t h a, Ψ (t, α h a) = α h (Ψ (t, a))) ∧ (∀ a, Ψ (0, a) = φ (ψ a)) ∧ ∀ a, Ψ (1, a) = a

/-- A product with a space is compatible with equivariant homotopy equivalences, so it induces a
weak homotopy equivalence of mapping spaces. -/
theorem IsEqHomotopyEquiv.isWeakHomotopyEquivalence {H : Type*} {A B G K : Type u}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace K]
    {α : H → C(A, A)} {β : H → C(B, B)} {φ : C(B, A)} (hφ : IsEqHomotopyEquiv α β φ)
    (γ : H → C(G, G)) (κ : H → C(K, K))
    (h' : ∀ h b, idProd G φ (prodAct γ β h b) = prodAct γ α h (idProd G φ b)) :
    SSet.IsWeakHomotopyEquivalence (TopCat.toSSet.map (TopCat.ofHom
      (EqMaps.precomp (idProd G φ) h' :
        C(EqMaps (prodAct γ α) κ, EqMaps (prodAct γ β) κ)))) := by
  obtain ⟨ψ, Φ, Ψ, hψ, hΦ, hΦ₀, hΦ₁, hΨ, hΨ₀, hΨ₁⟩ := hφ.exists_inverse
  exact EqMaps.isWeakHomotopyEquivalence_precomp _ _ (idProd G ψ)
    (fun h x ↦ Prod.ext rfl (hψ h x.2))
    ⟨fun q ↦ (q.2.1, Φ (q.1, q.2.2)), by fun_prop⟩ (fun t h x ↦ Prod.ext rfl (hΦ t h x.2))
    (fun x ↦ Prod.ext rfl (hΦ₀ x.2)) (fun x ↦ Prod.ext rfl (hΦ₁ x.2))
    ⟨fun q ↦ (q.2.1, Ψ (q.1, q.2.2)), by fun_prop⟩ (fun t h x ↦ Prod.ext rfl (hΨ t h x.2))
    (fun x ↦ Prod.ext rfl (hΨ₀ x.2)) (fun x ↦ Prod.ext rfl (hΨ₁ x.2))

/-- A functor from the motivic site to spaces with self-maps indexed by `H`, with the properties
that make its mapping presheaves motivically fibrant. -/
structure Realization (S : Scheme.{u}) (H : Type*) where
  /-- The functor. -/
  T : SmFtSite S ⥤ TopCat.{u}
  /-- The action. -/
  act : H → (T ⟶ T)
  locallyCompactSpace (U : SmFtSite S) : LocallyCompactSpace (T.obj U)
  isEmpty : IsEmpty (T.obj (SmFtSite.empty S))
  affineLine (U : SmFtSite S) : IsEqHomotopyEquiv (fun h ↦ ((act h).app U).hom)
    (fun h ↦ ((act h).app U.affineLine).hom) (T.map U.affineLineπ).hom
  /-- The double mapping cylinder of a square. -/
  Q : SmFtSite.DistSquare S → TopCat.{u}
  /-- The action on the double mapping cylinder. -/
  actQ (D : SmFtSite.DistSquare S) : H → C(Q D, Q D)
  /-- The structure of the double mapping cylinder. -/
  model (D : SmFtSite.DistSquare S) : EqCylinderModel (fun h ↦ ((act h).app D.U).hom)
    (fun h ↦ ((act h).app D.V).hom) (fun h ↦ ((act h).app D.W).hom) (actQ D)
    (T.map D.wu).hom (T.map D.wv).hom
  /-- The projection of the double mapping cylinder. -/
  proj (D : SmFtSite.DistSquare S) : C(Q D, T.obj D.X)
  proj_left (D : SmFtSite.DistSquare S) (u : T.obj D.U) : proj D ((model D).left u) = T.map D.j u
  proj_cyl (D : SmFtSite.DistSquare S) (w : T.obj D.W) (t : I) :
    proj D ((model D).cyl (w, t)) = T.map (D.wv ≫ D.p) w
  proj_right (D : SmFtSite.DistSquare S) (v : T.obj D.V) : proj D ((model D).right v) = T.map D.p v
  square (D : SmFtSite.DistSquare S) :
    IsEqHomotopyEquiv (fun h ↦ ((act h).app D.X).hom) (actQ D) (proj D)
  /-- The points of `𝔾ₘ`. -/
  Gm : TopCat.{u}
  [locallyCompactSpace_Gm : LocallyCompactSpace Gm]
  /-- The action on the points of `𝔾ₘ`. -/
  actGm : H → C(Gm, Gm)
  /-- The points of `𝔾ₘ × U`. -/
  gmEquiv (U : SmFtSite S) : T.obj ((SmFtSite.gmProd S).obj U) ≃ₜ Gm × T.obj U
  gmEquiv_natural {U V : SmFtSite S} (f : U ⟶ V) (x : T.obj ((SmFtSite.gmProd S).obj U)) :
    gmEquiv V (T.map ((SmFtSite.gmProd S).map f) x) = ((gmEquiv U x).1, T.map f (gmEquiv U x).2)
  gmEquiv_proj (U : SmFtSite S) (x : T.obj ((SmFtSite.gmProd S).obj U)) :
    T.map ((SmFtSite.gmProj S).app U) x = (gmEquiv U x).2
  gmEquiv_act (U : SmFtSite S) (h : H) (x : T.obj ((SmFtSite.gmProd S).obj U)) :
    gmEquiv U ((act h).app _ x) = (actGm h (gmEquiv U x).1, (act h).app U (gmEquiv U x).2)

namespace Realization

variable {S : Scheme.{u}} {H : Type*} (R : Realization S H)

attribute [instance] locallyCompactSpace isEmpty locallyCompactSpace_Gm

variable {G K : Type u} [TopologicalSpace G] [TopologicalSpace K] (γ : H → C(G, G))
  (κ : H → C(K, K))

/-- The action on the values. -/
abbrev actOn (U : SmFtSite S) (h : H) : C(R.T.obj U, R.T.obj U) := ((R.act h).app U).hom

/-- The restriction maps of the realization commute with the action. -/
lemma map_act {U V : SmFtSite S} (f : U ⟶ V) (h : H) (x : R.T.obj U) :
    R.T.map f (R.actOn U h x) = R.actOn V h (R.T.map f x) :=
  (ConcreteCategory.congr_hom ((R.act h).naturality f) x).symm

/-- The restriction of equivariant maps along `G × T(U) ⟶ G × T(V)`. -/
def res {U V : SmFtSite S} (f : U ⟶ V) :
    C(EqMaps (prodAct γ (R.actOn V)) κ, EqMaps (prodAct γ (R.actOn U)) κ) :=
  EqMaps.precomp (idProd G (R.T.map f).hom) fun h x ↦ Prod.ext rfl (R.map_act f h x.2)

/-- The restriction evaluates as precomposition with `id × T(f)`. -/
@[simp] lemma res_apply {U V : SmFtSite S} (f : U ⟶ V) (F : EqMaps (prodAct γ (R.actOn V)) κ)
    (x : G × R.T.obj U) : R.res γ κ f F x = F (x.1, R.T.map f x.2) := rfl

/-- **The mapping presheaf** `U ↦ Sing Map_H(G × T(U), K)`. -/
def mapPresheaf : SPsh S where
  obj U := TopCat.toSSet.obj (TopCat.of (EqMaps (prodAct γ (R.actOn U.unop)) κ))
  map f := TopCat.toSSet.map (TopCat.ofHom (R.res γ κ f.unop))
  map_id U := by
    refine Eq.trans (congrArg TopCat.toSSet.map ?_) (TopCat.toSSet.map_id _)
    ext F x
    exact congrArg (fun y ↦ F (x.1, y)) (ConcreteCategory.congr_hom (R.T.map_id U.unop) x.2)
  map_comp f g := by
    refine Eq.trans (congrArg TopCat.toSSet.map ?_) (TopCat.toSSet.map_comp _ _)
    ext F x
    exact congrArg (fun y ↦ F (x.1, y))
      (ConcreteCategory.congr_hom (R.T.map_comp g.unop f.unop) x.2)

open SSet.KanComplex SSet

/-- There is one equivariant map from the empty space. -/
lemma isWeaklyContractible_empty :
    IsWeaklyContractible ((R.mapPresheaf γ κ).obj (op (SmFtSite.empty S))) := by
  have := R.isEmpty
  let E := EqMaps (prodAct γ (R.actOn (SmFtSite.empty S))) κ
  have : Unique E :=
    { default := ⟨⟨fun x ↦ isEmptyElim x.2, continuous_of_const fun x ↦ isEmptyElim x.2⟩,
        fun _ x ↦ isEmptyElim x.2⟩
      uniq := fun _ ↦ EqMaps.ext fun x ↦ isEmptyElim x.2 }
  have hE : IsTerminal (TopCat.of E) := TopCat.isTerminalPUnit.ofIso
    (TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique E PUnit)).symm
  have hT : IsTerminal (TopCat.toSSet.obj (TopCat.of E)) :=
    have := sSetTopAdj.rightAdjoint_preservesLimits
    hE.isTerminalObj TopCat.toSSet _
  let e := hT.uniqueUpToIso stdSimplex.isTerminalObj₀
  exact (isWeaklyContractible_iff_isWeakHomotopyEquivalence e.hom).2 inferInstance

variable [LocallyCompactSpace G]

/-- The value of the mapping presheaf at the overlap `W` of a distinguished square `D`, as a
space. -/
abbrev overlapSpace (D : SmFtSite.DistSquare S) : TopCat :=
  TopCat.of (EqMaps (prodAct γ (R.actOn D.W)) κ)

/-- The homotopy pullback of a distinguished square `D`: the equivariant maps out of
`G × Q`, where `Q` is the double mapping cylinder of the model of `D`, as a space. -/
abbrev descentSpace (D : SmFtSite.DistSquare S) : TopCat :=
  TopCat.of (EqMaps (prodAct γ (R.actQ D)) κ)

/-- The restriction to the cylinder `T(W) × I` of the double mapping cylinder, as a map into the
path space of the value at `W`. -/
abbrev descentPath (D : SmFtSite.DistSquare S) :
    R.descentSpace γ κ D ⟶ pathSpace (R.overlapSpace γ κ D) :=
  TopCat.ofHom ((R.model D).resPath γ κ)

/-- **The homotopy pullback of the mapping presheaf on a distinguished square has the universal
property of a homotopy pullback**: a map into `W(U)`, a map into `W(V)` and a path between their
restrictions to the overlap lift to the singular complex of the double-cylinder space. This is the
lifting property of the topological model (`DistSquareModel.exists_lift`), carried to singular
complexes by `exists_toSSet_lift`, with the path object `(Sing Y)^{Δ[1]} ≅ Sing(Y^I)`. -/
theorem exists_squareDescent_lift (D : SmFtSite.DistSquare S) {T : SSet.{u}}
    (a : T ⟶ (R.mapPresheaf γ κ).obj (op D.U)) (b : T ⟶ (R.mapPresheaf γ κ).obj (op D.V))
    (h : T ⟶ (ihom Δ[1]).obj ((R.mapPresheaf γ κ).obj (op D.W)))
    (h₁ : h ≫ (pre (stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
      (a ≫ (R.mapPresheaf γ κ).map D.wu.op) ≫ toPoints _)
    (h₀ : h ≫ (pre (stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1])).app _ =
      (b ≫ (R.mapPresheaf γ κ).map D.wv.op) ≫ toPoints _) :
    ∃ l : T ⟶ TopCat.toSSet.obj (R.descentSpace γ κ D),
      l ≫ TopCat.toSSet.map (TopCat.ofHom ((R.model D).resLeft γ κ)) = a ∧
      l ≫ TopCat.toSSet.map (TopCat.ofHom ((R.model D).resRight γ κ)) = b ∧
      l ≫ TopCat.toSSet.map (R.descentPath γ κ D) ≫ singPath _ = h := by
  let Y := R.overlapSpace γ κ D
  have : IsIso (singPath Y) := isIso_singPath Y
  let h' : T ⟶ (ihom (stdSimplex.obj ⦋1⦌)).obj (TopCat.toSSet.obj Y) := h
  let path : T ⟶ TopCat.toSSet.obj (pathSpace Y) := h' ≫ inv (singPath Y)
  have path_singPath : path ≫ singPath Y = h' := by simp [path]
  have path_zero : path ≫ TopCat.toSSet.map (pathEval Y 0) =
      a ≫ (R.mapPresheaf γ κ).map D.wu.op := by
    refine (cancel_mono (toPoints _)).1 ?_
    rw [Category.assoc, ← singPath_pre_δ_one, ← Category.assoc, path_singPath]
    exact h₁
  have path_one : path ≫ TopCat.toSSet.map (pathEval Y 1) =
      b ≫ (R.mapPresheaf γ κ).map D.wv.op := by
    refine (cancel_mono (toPoints _)).1 ?_
    rw [Category.assoc, ← singPath_pre_δ_zero, ← Category.assoc, path_singPath]
    exact h₀
  obtain ⟨l, hl_left, hl_right, hl_path⟩ := exists_toSSet_lift
    (TopCat.ofHom ((R.model D).resLeft γ κ)) (TopCat.ofHom ((R.model D).resRight γ κ))
    (E₃ := pathSpace Y) (R.descentPath γ κ D)
    (TopCat.ofHom (R.res γ κ D.wu)) (pathEval Y 0) (TopCat.ofHom (R.res γ κ D.wv)) (pathEval Y 1)
    (fun _ _ h₁ h₂ h₃ ↦ (R.model D).hom_ext h₁ h₂ h₃)
    (fun n a b c h₀ h₁ ↦ (R.model D).exists_lift a b c
      (fun p x w ↦ DFunLike.congr_fun (h₀ p) (x, w))
      fun p x w ↦ DFunLike.congr_fun (h₁ p) (x, w)) a b path path_zero path_one
  exact ⟨l, hl_left, hl_right,
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ singPath Y) hl_path).trans path_singPath)⟩

omit [LocallyCompactSpace G] in
/-- Maps into the singular complex of the double-cylinder space are determined by their
restrictions to `U`, to `V` and to the cylinder on `W`. -/
theorem squareDescent_hom_ext (D : SmFtSite.DistSquare S) {T : SSet.{u}}
    {l l' : T ⟶ TopCat.toSSet.obj (R.descentSpace γ κ D)}
    (hU : l ≫ TopCat.toSSet.map (TopCat.ofHom ((R.model D).resLeft γ κ)) =
      l' ≫ TopCat.toSSet.map (TopCat.ofHom ((R.model D).resLeft γ κ)))
    (hV : l ≫ TopCat.toSSet.map (TopCat.ofHom ((R.model D).resRight γ κ)) =
      l' ≫ TopCat.toSSet.map (TopCat.ofHom ((R.model D).resRight γ κ)))
    (hP : l ≫ TopCat.toSSet.map (R.descentPath γ κ D) ≫ singPath _ =
      l' ≫ TopCat.toSSet.map (R.descentPath γ κ D) ≫ singPath _) : l = l' := by
  have hP' : l ≫ TopCat.toSSet.map (R.descentPath γ κ D) =
      l' ≫ TopCat.toSSet.map (R.descentPath γ κ D) := by
    rw [← cancel_mono (singPath (R.overlapSpace γ κ D)), Category.assoc, Category.assoc]
    exact hP
  exact toSSet_hom_ext _ _ _ (fun _ _ h₁ h₂ h₃ ↦ (R.model D).hom_ext h₁ h₂ h₃) hU hV hP'

/-- **Descent of the mapping presheaf for a distinguished square** `D`: the homotopy pullback is
the singular complex of the space of equivariant maps out of `G × Q`, where `Q` is the double
mapping cylinder of the topological model of `D`, and the comparison map from the value at `X` is
the restriction along `Q ⟶ T(X)`, a weak homotopy equivalence since `Q ⟶ T(X)` is an equivariant
homotopy equivalence. -/
def squareDescent (D : SmFtSite.DistSquare S) : SPsh.SquareDescent (R.mapPresheaf γ κ) D where
  M := TopCat.toSSet.obj (R.descentSpace γ κ D)
  toU := TopCat.toSSet.map (TopCat.ofHom ((R.model D).resLeft γ κ))
  toV := TopCat.toSSet.map (TopCat.ofHom ((R.model D).resRight γ κ))
  path := TopCat.toSSet.map (R.descentPath γ κ D) ≫ singPath _
  path_one := by
    have h := congrArg (TopCat.toSSet.map (R.descentPath γ κ D) ≫ ·)
      (singPath_pre_δ_one (R.overlapSpace γ κ D))
    refine (Category.assoc _ _ _).trans (h.trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toPoints _) ?_)
    refine toSSet_comp_congr ?_
    ext F x
    exact congrArg (fun y ↦ F (x.1, y)) ((R.model D).cyl_zero x.2)
  path_zero := by
    have h := congrArg (TopCat.toSSet.map (R.descentPath γ κ D) ≫ ·)
      (singPath_pre_δ_zero (R.overlapSpace γ κ D))
    refine (Category.assoc _ _ _).trans (h.trans ?_)
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ toPoints _) ?_)
    refine toSSet_comp_congr ?_
    ext F x
    exact congrArg (fun y ↦ F (x.1, y)) ((R.model D).cyl_one x.2)
  lift a b h h₁ h₀ := R.exists_squareDescent_lift γ κ D a b h h₁ h₀
  hom_ext hU hV hP := R.squareDescent_hom_ext γ κ D hU hV hP
  φ := TopCat.toSSet.map (TopCat.ofHom (EqMaps.precomp (idProd G (R.proj D))
    fun h x ↦ Prod.ext rfl ((R.square D).comm h x.2)))
  φ_toU := by
    refine (TopCat.toSSet.map_comp _ _).symm.trans (congrArg TopCat.toSSet.map ?_)
    ext F x
    exact congrArg (fun y ↦ F (x.1, y)) (R.proj_left D x.2)
  φ_toV := by
    refine (TopCat.toSSet.map_comp _ _).symm.trans (congrArg TopCat.toSSet.map ?_)
    ext F x
    exact congrArg (fun y ↦ F (x.1, y)) (R.proj_right D x.2)
  φ_path := by
    refine Eq.trans ?_ (congrArg ((R.mapPresheaf γ κ).map (D.wv ≫ D.p).op ≫ ·)
      (pathConst_singPath (R.overlapSpace γ κ D)))
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine congrArg (· ≫ singPath (R.overlapSpace γ κ D)) ?_
    refine toSSet_comp_congr ?_
    ext F t x
    exact congrArg (fun y ↦ F (x.1, y)) (R.proj_cyl D x.2 t)
  isWeakHomotopyEquivalence_φ := (R.square D).isWeakHomotopyEquivalence γ κ _

/-- The mapping presheaf lifts against the generating maps. -/
theorem rlp_motivicJBase_mapPresheaf :
    (motivicJBase S).rlp (terminal.from (R.mapPresheaf γ κ)) :=
  SPsh.rlp_motivicJBase_of_descent _ (fun _ ↦ TopCat.kanComplex_toSSet_obj _)
    (R.isWeaklyContractible_empty γ κ)
    (fun U ↦ (R.affineLine U).isWeakHomotopyEquivalence γ κ _)
    fun D ↦ ⟨R.squareDescent γ κ D⟩

/-! ### The powers of `𝔾ₘ` -/

omit [LocallyCompactSpace G] in
/-- `G × T(𝔾ₘ × U) ≅ (G × T(𝔾ₘ)) × T(U)`. -/
def gmHomeo (U : SmFtSite S) :
    G × R.T.obj ((SmFtSite.gmProd S).obj U) ≃ₜ (G × R.Gm) × R.T.obj U :=
  ((Homeomorph.refl G).prodCongr (R.gmEquiv U)).trans (Homeomorph.prodAssoc _ _ _).symm

omit [LocallyCompactSpace G] in
/-- `gmHomeo` is equivariant. -/
lemma gmHomeo_act (U : SmFtSite S) (h : H) (x : G × R.T.obj ((SmFtSite.gmProd S).obj U)) :
    R.gmHomeo U (prodAct γ (R.actOn _) h x) =
      prodAct (prodAct γ R.actGm) (R.actOn U) h (R.gmHomeo U x) := by
  have := R.gmEquiv_act U h x.2
  have h₁ := congrArg Prod.fst this
  have h₂ := congrArg Prod.snd this
  exact Prod.ext (Prod.ext rfl h₁) h₂

omit [LocallyCompactSpace G] in
/-- The inverse of `gmHomeo` is equivariant. -/
lemma gmHomeo_symm_act (U : SmFtSite S) (h : H) (x : (G × R.Gm) × R.T.obj U) :
    (R.gmHomeo U).symm (prodAct (prodAct γ R.actGm) (R.actOn U) h x) =
      prodAct γ (R.actOn _) h ((R.gmHomeo U).symm x) := by
  rw [Homeomorph.symm_apply_eq, gmHomeo_act, Homeomorph.apply_symm_apply]

omit [LocallyCompactSpace G] in
/-- Restriction along `gmHomeo`. -/
def gmRes (U : SmFtSite S) : C(EqMaps (prodAct (prodAct γ R.actGm) (R.actOn U)) κ,
    EqMaps (prodAct γ (R.actOn ((SmFtSite.gmProd S).obj U))) κ) :=
  EqMaps.precomp ⟨R.gmHomeo (G := G) U, (R.gmHomeo U).continuous⟩ (R.gmHomeo_act γ U)

omit [LocallyCompactSpace G] in
/-- Restriction along the inverse of `gmHomeo`. -/
def gmResInv (U : SmFtSite S) : C(EqMaps (prodAct γ (R.actOn ((SmFtSite.gmProd S).obj U))) κ,
    EqMaps (prodAct (prodAct γ R.actGm) (R.actOn U)) κ) :=
  EqMaps.precomp ⟨(R.gmHomeo (G := G) U).symm, (R.gmHomeo U).symm.continuous⟩
    (R.gmHomeo_symm_act γ U)

omit [LocallyCompactSpace G] in
/-- The value at `𝔾ₘ × U` is the value at `U` of the presheaf for `G × T(𝔾ₘ)`. -/
def gmShiftObjIso (U : SmFtSite S) :
    TopCat.of (EqMaps (prodAct γ (R.actOn ((SmFtSite.gmProd S).obj U))) κ) ≅
      TopCat.of (EqMaps (prodAct (prodAct γ R.actGm) (R.actOn U)) κ) where
  hom := TopCat.ofHom (R.gmResInv γ κ U)
  inv := TopCat.ofHom (R.gmRes γ κ U)
  hom_inv_id := by
    ext F x
    have h := (R.gmHomeo (G := G) U).symm_apply_apply x
    let F' : EqMaps (prodAct γ (R.actOn ((SmFtSite.gmProd S).obj U))) κ := F
    have h₂ := congrArg (fun y ↦ F' y) h
    exact h₂
  inv_hom_id := by
    ext F x
    have h := (R.gmHomeo (G := G) U).apply_symm_apply x
    let F' : EqMaps (prodAct (prodAct γ R.actGm) (R.actOn U)) κ := F
    have h₂ := congrArg (fun y ↦ F' y) h
    exact h₂

omit [LocallyCompactSpace G] in
/-- **`Y ↦ Y(𝔾ₘ × -)` of a mapping presheaf is a mapping presheaf.** -/
def gmShiftIso : (SPsh.gmShift S).obj (R.mapPresheaf γ κ) ≅
    R.mapPresheaf (prodAct γ R.actGm) κ :=
  NatIso.ofComponents (fun U ↦ TopCat.toSSet.mapIso (R.gmShiftObjIso γ κ U.unop)) (by
    intro U V f
    refine toSSet_comp_congr ?_
    ext F x
    have h := R.gmEquiv_natural f.unop ((R.gmHomeo (G := G) V.unop).symm x).2
    have h' := (R.gmHomeo (G := G) V.unop).apply_symm_apply x
    have key : idProd G (R.T.map ((SmFtSite.gmProd S).map f.unop)).hom
        ((R.gmHomeo (G := G) V.unop).symm x) =
        (R.gmHomeo (G := G) U.unop).symm (x.1, R.T.map f.unop x.2) := by
      rw [Homeomorph.eq_symm_apply]
      have h₁ := (congrArg Prod.fst h).trans (congrArg (fun y ↦ y.1.2) h')
      have h₂ := (congrArg Prod.snd h).trans (congrArg (fun y ↦ R.T.map f.unop y.2) h')
      exact Prod.ext (Prod.ext (congrArg (fun y ↦ y.1.1) h') h₁) h₂
    let F' : EqMaps (prodAct γ (R.actOn ((SmFtSite.gmProd S).obj U.unop))) κ := F
    have h₂ := congrArg (fun y ↦ F' y) key
    have e₁ : (TopCat.ofHom (R.res γ κ ((SmFtSite.gmProd S).map f.unop)) ≫
        (R.gmShiftObjIso γ κ V.unop).hom) F x = F' (idProd G
          (R.T.map ((SmFtSite.gmProd S).map f.unop)).hom
            ((R.gmHomeo (G := G) V.unop).symm x)) := rfl
    have e₂ : ((R.gmShiftObjIso γ κ U.unop).hom ≫
        TopCat.ofHom (R.res (prodAct γ R.actGm) κ f.unop)) F x =
        F' ((R.gmHomeo (G := G) U.unop).symm (x.1, R.T.map f.unop x.2)) := rfl
    exact e₁.trans (h₂.trans e₂.symm))

/-- The lifting property against a map to the terminal object is invariant under isomorphism of
its source. -/
lemma hasLiftingProperty_of_iso {C : Type*} [Category* C] {A B X X' Y Y' : C} (i : A ⟶ B)
    (e : X ≅ X') {p : X ⟶ Y} {p' : X' ⟶ Y'} (hY : IsTerminal Y) (hY' : IsTerminal Y')
    (h : HasLiftingProperty i p') : HasLiftingProperty i p :=
  (HasLiftingProperty.iff_of_arrow_iso_right i
    (Arrow.isoMk e (hY.uniqueUpToIso hY') (hY'.hom_ext _ _) : Arrow.mk p ≅ Arrow.mk p')).2 h

/-- **The mapping presheaf lifts against the generators `𝔾ₘ^{∧k} ∧ i`**, for every space `G` at
once: by induction on `k`, since `Y ↦ Y(𝔾ₘ × -)` is right adjoint to `𝔾ₘ × -` and turns the
mapping presheaf for `G` into the one for `G × T(𝔾ₘ)` (`gmShiftIso`). -/
theorem hasLiftingProperty_genGm (i : SPsh.SmallGenIndex S) (k : ℕ) :
    ∀ {G : Type u} [TopologicalSpace G] [LocallyCompactSpace G] (γ : H → C(G, G)),
      HasLiftingProperty (SPsh.genGm i k).hom (terminal.from (R.mapPresheaf γ κ)) := by
  induction k with
  | zero => exact fun γ ↦ R.rlp_motivicJBase_mapPresheaf γ κ _ (MorphismProperty.ofHoms.mk i)
  | succ k hk =>
    intro G _ _ γ
    refine ((SPsh.gmAdjunction S).hasLiftingProperty_iff (SPsh.genGm i k).hom _).2 ?_
    exact hasLiftingProperty_of_iso _ (R.gmShiftIso γ κ)
      (terminalIsTerminal.isTerminalObj (SPsh.gmShift S) _) terminalIsTerminal
      (hk (prodAct γ R.actGm))

/-- **The mapping presheaf is motivically fibrant.** -/
theorem isMotivicFibrant_mapPresheaf : SPsh.IsMotivicFibrant (R.mapPresheaf γ κ) := by
  rintro _ _ _ ⟨i, k⟩
  exact R.hasLiftingProperty_genGm κ i k γ

end Realization

end AtlasOfSpheres
