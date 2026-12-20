import AtlasOfSpheres.Theory.Motivic.MotivicLiftUnique

/-!
# The homotopy sheaves are functorial, and the suspension map is natural

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `MotSpaceFtOn.fibrantReplacementMap f : R X ⟶ R Y` for a map `f : X ⟶ Y` of pointed spaces
  (the fibrant replacement of the underlying presheaves is a functor), and
  `MotSpaceFtOn.motivicPiPresheafMap f n w`: the presheaf behind `π_{n+1+w, w}` on maps, with
  `motivicPiPresheafMap_id` and `motivicPiPresheafMap_comp`.
* `MotSpaceFtOn.gmHomotopyFiberMap`, `MotSpaceFtOn.loopsP1Map`: the homotopy fibre of
  `Z(𝔾ₘ × -) ⟶ Z` and `Ω^{2,1}` on maps; the adjoint `E ⟶ Ω^{2,1} Z` of
  `σ : (S¹ ∧ E) ∧ 𝔾ₘ ⟶ Z` is natural in `E` and in `Z` (`comp_loopsP1Adjoint`,
  `loopsP1Adjoint_comp`), and so is `π_{n+1}(Ω^{2,1} Z) ≅ ker (π_{n+2} Z(𝔾ₘ × -) ⟶ π_{n+2} Z)`
  (`loopsP1PiMap_natural`).
* `MotSpaceFtOn.motivicSuspension_natural`: for maps `f : E ⟶ F`, `f' : E' ⟶ F'` that commute
  with `σ : (S¹ ∧ E) ∧ 𝔾ₘ ⟶ E'` and `τ : (S¹ ∧ F) ∧ 𝔾ₘ ⟶ F'`, the suspension maps commute with
  the maps of the presheaves. The square of extensions `R E ⟶ Ω^{2,1} R F'` commutes only after
  `E ⟶ R E`; on homotopy groups that is enough (`MotivicLiftUnique.lean`).

`CatAux` holds the category theory in a general category, where `simp` and `rw` work; on the
presheaves over `SmFtSite S` the proofs are terms.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite Simplicial TauCeti
open SSet.KanComplex


noncomputable section

namespace AtlasOfSpheres

/-! ### Category theory used below, in a general category (where `simp` works) -/

namespace CatAux

variable {C : Type*} [Category C]

/-- Pasting two commutative squares side by side gives a commutative rectangle. -/
lemma paste_squares {X Y Z X' Y' Z' : C} {a : X ⟶ Y} {b : Y ⟶ Z} {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'}
    {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'} (h₁ : f ≫ a' = a ≫ g) (h₂ : g ≫ b' = b ≫ h) :
    (a ≫ b) ≫ h = f ≫ a' ≫ b' := by
  rw [Category.assoc, ← h₂, reassoc_of% h₁]

section Zero
variable [HasZeroMorphisms C]

/-- If `g ≫ r = 0` then `(f ≫ g) ≫ r = 0`. -/
lemma comp_comp_eq_zero {A' A B Y : C} (f : A' ⟶ A) {g : A ⟶ B} {r : B ⟶ Y} (hg : g ≫ r = 0) :
    (f ≫ g) ≫ r = 0 := by rw [Category.assoc, hg, comp_zero]

/-- If `g ≫ r = 0` and `s ≫ r' = r ≫ φ`, then `(g ≫ s) ≫ r' = 0`. -/
lemma comp_map_comp_eq_zero {A B B' Y Y' : C} {g : A ⟶ B} {s : B ⟶ B'} {r' : B' ⟶ Y'} {r : B ⟶ Y}
    {φ : Y ⟶ Y'} (hn : s ≫ r' = r ≫ φ) (hg : g ≫ r = 0) : (g ≫ s) ≫ r' = 0 := by
  rw [Category.assoc, hn, reassoc_of% hg, zero_comp]

end Zero

section Pullback
variable {X Y Z X' Y' Z' X'' Y'' Z'' T T' : C} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
  {g' : Y' ⟶ Z'} {f'' : X'' ⟶ Z''} {g'' : Y'' ⟶ Z''} [HasPullback f g] [HasPullback f' g']
  [HasPullback f'' g'']

/-- The map of pullbacks induced by identities is the identity. -/
lemma pullback_map_eq_id {i₁ : X ⟶ X} {i₂ : Y ⟶ Y} {i₃ : Z ⟶ Z} (e₁ : f ≫ i₃ = i₁ ≫ f)
    (e₂ : g ≫ i₃ = i₂ ≫ g) (h₁ : i₁ = 𝟙 _) (h₂ : i₂ = 𝟙 _) :
    pullback.map f g f g i₁ i₂ i₃ e₁ e₂ = 𝟙 _ := by
  subst h₁ h₂
  apply pullback.hom_ext <;> simp

/-- Maps of pullbacks compose: the map induced by composites is the composite of the maps. -/
lemma pullback_map_eq_comp {i₁ : X ⟶ X'} {i₂ : Y ⟶ Y'} {i₃ : Z ⟶ Z'} (e₁ : f ≫ i₃ = i₁ ≫ f')
    (e₂ : g ≫ i₃ = i₂ ≫ g') {j₁ : X' ⟶ X''} {j₂ : Y' ⟶ Y''} {j₃ : Z' ⟶ Z''}
    (e₁' : f' ≫ j₃ = j₁ ≫ f'') (e₂' : g' ≫ j₃ = j₂ ≫ g'') {k₁ : X ⟶ X''} {k₂ : Y ⟶ Y''}
    {k₃ : Z ⟶ Z''} (e₁'' : f ≫ k₃ = k₁ ≫ f'') (e₂'' : g ≫ k₃ = k₂ ≫ g'') (h₁ : k₁ = i₁ ≫ j₁)
    (h₂ : k₂ = i₂ ≫ j₂) :
    pullback.map f g f'' g'' k₁ k₂ k₃ e₁'' e₂'' =
      pullback.map f g f' g' i₁ i₂ i₃ e₁ e₂ ≫ pullback.map f' g' f'' g'' j₁ j₂ j₃ e₁' e₂' := by
  subst h₁ h₂
  apply pullback.hom_ext <;> simp

/-- A lift into a pullback followed by a map of pullbacks is the lift of the composites. -/
lemma pullback_lift_comp_map {i₁ : X ⟶ X'} {i₂ : Y ⟶ Y'} {i₃ : Z ⟶ Z'} (e₁ : f ≫ i₃ = i₁ ≫ f')
    (e₂ : g ≫ i₃ = i₂ ≫ g') {a : T ⟶ X} {b : T ⟶ Y} (w : a ≫ f = b ≫ g) {a' : T ⟶ X'}
    {b' : T ⟶ Y'} (w' : a' ≫ f' = b' ≫ g') (ha : a ≫ i₁ = a') (hb : b ≫ i₂ = b') :
    pullback.lift a b w ≫ pullback.map f g f' g' i₁ i₂ i₃ e₁ e₂ = pullback.lift a' b' w' := by
  subst ha hb
  apply pullback.hom_ext <;> simp

/-- Precomposing a lift into a pullback is the lift of the precomposites. -/
lemma comp_pullback_lift (h : T' ⟶ T) {a : T ⟶ X} {b : T ⟶ Y} (w : a ≫ f = b ≫ g) {a' : T' ⟶ X}
    {b' : T' ⟶ Y} (w' : a' ≫ f = b' ≫ g) (ha : h ≫ a = a') (hb : h ≫ b = b') :
    h ≫ pullback.lift a b w = pullback.lift a' b' w' := by
  subst ha hb
  apply pullback.hom_ext <;> simp

end Pullback

/-- Reassociating `a ≫ b ≫ c ≫ F.map (σ ≫ φ)` as `(a ≫ b ≫ c ≫ F.map σ) ≫ F.map φ`. -/
lemma comp₃_map_comp {D : Type*} [Category D] (F : C ⥤ D) {A B E : D} {X Y Z : C} (a : A ⟶ B)
    (b : B ⟶ E) (c : E ⟶ F.obj X) (σ : X ⟶ Y) (φ : Y ⟶ Z) :
    a ≫ b ≫ c ≫ F.map (σ ≫ φ) = (a ≫ b ≫ c ≫ F.map σ) ≫ F.map φ := by simp

/-- Whiskering commutes with inserting a unit: the identity behind the naturality of the adjoint
in the source. -/
lemma adjoint_whisker [MonoidalCategory C] {A₀' A₁' A₀ A₁ G Z : C} {p : A₀' ⟶ A₁'}
    {p' : A₀ ⟶ A₁} {f₀ : A₀' ⟶ A₀} {f₁ : A₁' ⟶ A₁} (hn : p ≫ f₁ = f₀ ≫ p') (t : 𝟙_ C ⟶ G)
    (s : A₁ ⊗ G ⟶ Z) :
    p ≫ (ρ_ _).inv ≫ (A₁' ◁ t) ≫ f₁ ▷ G ≫ s = f₀ ≫ p' ≫ (ρ_ _).inv ≫ (A₁ ◁ t) ≫ s := by
  rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, reassoc_of% hn]

/-- A square of lifts through a replacement commutes if the replacements and the adjoints do. -/
lemma lift_square {E RE F RF ΩE ΩF : C} {iE : E ⟶ RE} {Rf : RE ⟶ RF} {iF : F ⟶ RF} {f : E ⟶ F}
    {lσ : RE ⟶ ΩE} {lτ : RF ⟶ ΩF} {Ωf : ΩE ⟶ ΩF} {aσ : E ⟶ ΩE} {aτ : F ⟶ ΩF}
    (h₁ : iE ≫ lσ = aσ) (h₂ : iF ≫ lτ = aτ) (h₃ : iE ≫ Rf = f ≫ iF) (h₄ : aσ ≫ Ωf = f ≫ aτ) :
    iE ≫ lσ ≫ Ωf = iE ≫ Rf ≫ lτ := by
  rw [reassoc_of% h₁, h₄, reassoc_of% h₃, h₂]

/-- Pasting a commutative square with a naturality square, reassociated. -/
lemma square_assoc {A B B' D D' W : C} {σ : A ⟶ B} {f' : B ⟶ D} {w : A ⟶ W} {τ : W ⟶ D}
    {i : B ⟶ B'} {Rf : B' ⟶ D'} {j : D ⟶ D'} (h : σ ≫ f' = w ≫ τ) (hn : i ≫ Rf = f' ≫ j) :
    (σ ≫ i) ≫ Rf = w ≫ τ ≫ j := by
  rw [Category.assoc, hn, reassoc_of% h]

/-- Pasting three commutative squares. -/
lemma paste_three {A A' B B' D D' : C} {pσ : A ⟶ B} {P : B ⟶ D} {g : D ⟶ D'} {pΩ : B ⟶ B'}
    {P' : B' ⟶ D'} {pR : A ⟶ A'} {pτ : A' ⟶ B'} (hF : pΩ ≫ P' = P ≫ g)
    (hU : pσ ≫ pΩ = pR ≫ pτ) : (pσ ≫ P) ≫ g = pR ≫ pτ ≫ P' := by
  rw [Category.assoc, ← hF, reassoc_of% hU]

/-- Pasting two commutative squares vertically. -/
lemma paste_two {A B D A' B' D' : C} {a : A ⟶ B} {b : B ⟶ D} {a' : A' ⟶ B'} {b' : B' ⟶ D'}
    {f : A ⟶ A'} {g : B ⟶ B'} {h : D ⟶ D'} (h₁ : f ≫ a' = a ≫ g) (h₂ : g ≫ b' = b ≫ h) :
    f ≫ a' ≫ b' = (a ≫ b) ≫ h := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

end CatAux

variable {S : Scheme.{u}}
namespace MotSpaceFtOn
open SPsh PtSSet CatAux

/-! ### Functoriality of the homotopy fibre and of `Ω^{2,1}` -/

/-- The restriction along the unit of `𝔾ₘ` is natural. -/
lemma gmRestrict_naturality {Z W : MotSpaceFtOn S} (φ : Z ⟶ W) :
    (gmShift S).map φ ≫ gmRestrict W = gmRestrict Z ≫ φ :=
  NatTrans.ext (funext fun _ ↦ (φ.naturality _).symm)

/-- The map to the based maps from the boundary of the interval is natural. -/
lemma toMapsFromBoundary_naturality {Z W : MotSpaceFtOn S} (φ : Z ⟶ W) :
    φ ≫ toMapsFromBoundary W = toMapsFromBoundary Z ≫ (mapsFrom boundaryInterval).map φ :=
  NatTrans.ext (funext fun V ↦ toEnds.naturality (φ.app V))

/-- The map of the homotopy fibres of `Z(𝔾ₘ × -) ⟶ Z` that a map of pointed spaces induces. -/
def gmHomotopyFiberMap {Z W : MotSpaceFtOn S} (φ : Z ⟶ W) :
    gmHomotopyFiber Z ⟶ gmHomotopyFiber W :=
  pullback.map _ _ _ _ ((mapsFrom interval).map φ) ((gmShift S).map φ)
    ((mapsFrom boundaryInterval).map φ) ((mapsFromPre boundaryIntervalι).naturality φ).symm
    (paste_squares (gmRestrict_naturality φ) (toMapsFromBoundary_naturality φ))

/-- The map of `𝔾ₘ`-homotopy fibres commutes with the projections. -/
@[reassoc]
lemma gmHomotopyFiberMap_π {Z W : MotSpaceFtOn S} (φ : Z ⟶ W) :
    gmHomotopyFiberMap φ ≫ gmHomotopyFiberπ W = gmHomotopyFiberπ Z ≫ (gmShift S).map φ :=
  pullback.lift_snd _ _ _

/-- The map of `𝔾ₘ`-homotopy fibres of the identity is the identity. -/
lemma gmHomotopyFiberMap_id (Z : MotSpaceFtOn S) : gmHomotopyFiberMap (𝟙 Z) = 𝟙 _ :=
  pullback_map_eq_id ((mapsFromPre boundaryIntervalι).naturality (𝟙 Z)).symm
    (paste_squares (gmRestrict_naturality (𝟙 Z)) (toMapsFromBoundary_naturality (𝟙 Z)))
    ((mapsFrom interval).map_id Z) ((gmShift S).map_id Z)

/-- The maps of `𝔾ₘ`-homotopy fibres compose. -/
lemma gmHomotopyFiberMap_comp {Z W U : MotSpaceFtOn S} (φ : Z ⟶ W) (ψ : W ⟶ U) :
    gmHomotopyFiberMap (φ ≫ ψ) = gmHomotopyFiberMap φ ≫ gmHomotopyFiberMap ψ :=
  pullback_map_eq_comp ((mapsFromPre boundaryIntervalι).naturality φ).symm
    (paste_squares (gmRestrict_naturality φ) (toMapsFromBoundary_naturality φ))
    ((mapsFromPre boundaryIntervalι).naturality ψ).symm
    (paste_squares (gmRestrict_naturality ψ) (toMapsFromBoundary_naturality ψ))
    ((mapsFromPre boundaryIntervalι).naturality (φ ≫ ψ)).symm
    (paste_squares (gmRestrict_naturality (φ ≫ ψ)) (toMapsFromBoundary_naturality (φ ≫ ψ)))
    ((mapsFrom interval).map_comp φ ψ) ((gmShift S).map_comp φ ψ)

/-- The lift into the `𝔾ₘ`-homotopy fibre depends only on the map lifted. -/
lemma gmHomotopyFiberLift_congr {A Z : MotSpaceFtOn S} {g g' : A ⟶ (gmShift S).obj Z} (h : g = g')
    (hg : g ≫ gmRestrict Z = 0) :
    gmHomotopyFiberLift g hg = gmHomotopyFiberLift g' (h ▸ hg) := by
  subst h
  rfl

/-- A lift into the `𝔾ₘ`-homotopy fibre followed by the map of fibres is the lift of the
composite. -/
lemma gmHomotopyFiberLift_map {A Z W : MotSpaceFtOn S} (g : A ⟶ (gmShift S).obj Z)
    (hg : g ≫ gmRestrict Z = 0) (φ : Z ⟶ W) :
    gmHomotopyFiberLift g hg ≫ gmHomotopyFiberMap φ =
      gmHomotopyFiberLift (g ≫ (gmShift S).map φ)
        (comp_map_comp_eq_zero (gmRestrict_naturality φ) hg) :=
  pullback_lift_comp_map ((mapsFromPre boundaryIntervalι).naturality φ).symm
    (paste_squares (gmRestrict_naturality φ) (toMapsFromBoundary_naturality φ)) _ _ zero_comp rfl

/-- Precomposing a lift into the `𝔾ₘ`-homotopy fibre is the lift of the precomposite. -/
lemma comp_gmHomotopyFiberLift {A' A Z : MotSpaceFtOn S} (f : A' ⟶ A) (g : A ⟶ (gmShift S).obj Z)
    (hg : g ≫ gmRestrict Z = 0) :
    f ≫ gmHomotopyFiberLift g hg = gmHomotopyFiberLift (f ≫ g) (comp_comp_eq_zero f hg) :=
  comp_pullback_lift f _ _ comp_zero rfl

/-- `Ω^{2,1}` on maps. -/
def loopsP1Map {Z W : MotSpaceFtOn S} (φ : Z ⟶ W) : loopsP1 Z ⟶ loopsP1 W :=
  (loops S).map (gmHomotopyFiberMap φ)

/-- `Ω^{2,1}` sends the identity to the identity. -/
lemma loopsP1Map_id (Z : MotSpaceFtOn S) : loopsP1Map (𝟙 Z) = 𝟙 _ :=
  (congrArg (loops S).map (gmHomotopyFiberMap_id Z)).trans ((loops S).map_id _)

/-- `Ω^{2,1}` preserves composition. -/
lemma loopsP1Map_comp {Z W U : MotSpaceFtOn S} (φ : Z ⟶ W) (ψ : W ⟶ U) :
    loopsP1Map (φ ≫ ψ) = loopsP1Map φ ≫ loopsP1Map ψ :=
  (congrArg (loops S).map (gmHomotopyFiberMap_comp φ ψ)).trans ((loops S).map_comp _ _)

/-! ### Naturality of the adjoint -/

/-- The adjoint `A ⟶ Z(𝔾ₘ × -)` of `σ : A ∧ 𝔾ₘ ⟶ Z` is natural in `Z`. -/
lemma gmAdjoint_comp {A Z W : MotSpaceFtOn S} (σ : A ⊗ gm S ⟶ Z) (φ : Z ⟶ W) :
    gmAdjoint (σ ≫ φ) = gmAdjoint σ ≫ (gmShift S).map φ :=
  comp₃_map_comp (gmShift S) _ _ _ σ φ

/-- The adjoint `A ⟶ Z(𝔾ₘ × -)` of `σ : A ∧ 𝔾ₘ ⟶ Z` is natural in `A`. -/
lemma whiskerRight_comp_gmAdjoint {A' A Z : MotSpaceFtOn S} (f : A' ⟶ A) (σ : A ⊗ gm S ⟶ Z) :
    gmAdjoint (f ▷ gm S ≫ σ) = f ≫ gmAdjoint σ :=
  NatTrans.ext (funext fun V ↦
    adjoint_whisker (f.naturality ((SmFtSite.gmProj S).app V.unop).op)
      (ofVertex (gmTautVertex V.unop)) (σ.app (op V.unop.gmProdObj)))

/-- The adjoint `E ⟶ Map_*(K, F)` of `K ∧ E ⟶ F` is natural in `F`. -/
lemma curryConst_comp (K : PointedSSet.{u}) {E F G : MotSpaceFtOn S}
    (φ : (Functor.const _).obj K ⊗ E ⟶ F) (ψ : F ⟶ G) :
    curryConst K (φ ≫ ψ) = curryConst K φ ≫ (mapsFrom K).map ψ :=
  NatTrans.ext (funext fun _ ↦ MonoidalClosed.curry_natural_right _ _)

/-- The adjoint `E ⟶ Map_*(K, F)` of `K ∧ E ⟶ F` is natural in `E`. -/
lemma whiskerLeft_comp_curryConst (K : PointedSSet.{u}) {E' E F : MotSpaceFtOn S} (f : E' ⟶ E)
    (φ : (Functor.const _).obj K ⊗ E ⟶ F) :
    curryConst K ((Functor.const _).obj K ◁ f ≫ φ) = f ≫ curryConst K φ :=
  NatTrans.ext (funext fun _ ↦ MonoidalClosed.curry_natural_left _ _)

/-- The adjoint `E ⟶ Ω^{2,1} Z` is natural in `Z`. -/
theorem loopsP1Adjoint_comp {E Z W : MotSpaceFtOn S} (σ : (circle S ⊗ E) ⊗ gm S ⟶ Z)
    (φ : Z ⟶ W) : loopsP1Adjoint (σ ≫ φ) = loopsP1Adjoint σ ≫ loopsP1Map φ :=
  (congrArg (curryConst _) ((gmHomotopyFiberLift_congr (gmAdjoint_comp σ φ) _).trans
    (gmHomotopyFiberLift_map _ (gmAdjoint_gmRestrict σ) φ).symm)).trans (curryConst_comp _ _ _)

/-- The adjoint `E ⟶ Ω^{2,1} Z` is natural in `E`. -/
theorem comp_loopsP1Adjoint {E' E Z : MotSpaceFtOn S} (f : E' ⟶ E)
    (σ : (circle S ⊗ E) ⊗ gm S ⟶ Z) :
    loopsP1Adjoint ((circle S ◁ f) ▷ gm S ≫ σ) = f ≫ loopsP1Adjoint σ :=
  (congrArg (curryConst _) ((gmHomotopyFiberLift_congr (whiskerRight_comp_gmAdjoint _ σ) _).trans
    (comp_gmHomotopyFiberLift _ _ (gmAdjoint_gmRestrict σ)).symm)).trans
    (whiskerLeft_comp_curryConst _ f _)

/-! ### The fibrant replacement on maps -/

/-- The fibrant replacement of pointed spaces on maps. -/
def fibrantReplacementMap {X Y : MotSpaceFtOn S} (f : X ⟶ Y) :
    X.fibrantReplacement ⟶ Y.fibrantReplacement :=
  (motivicFrame S).pointedFibrantReplacementMap f

/-- The map into the fibrant replacement is natural. -/
lemma toFibrantReplacement_naturality {X Y : MotSpaceFtOn S} (f : X ⟶ Y) :
    X.toFibrantReplacement ≫ fibrantReplacementMap f = f ≫ Y.toFibrantReplacement :=
  (motivicFrame S).toPointedFibrantReplacement_naturality f

/-- The fibrant replacement sends the identity to the identity. -/
lemma fibrantReplacementMap_id (X : MotSpaceFtOn S) : fibrantReplacementMap (𝟙 X) = 𝟙 _ :=
  (motivicFrame S).pointedFibrantReplacementMap_id X

/-- The fibrant replacement preserves composition. -/
lemma fibrantReplacementMap_comp {X Y Z : MotSpaceFtOn S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    fibrantReplacementMap (f ≫ g) = fibrantReplacementMap f ≫ fibrantReplacementMap g :=
  (motivicFrame S).pointedFibrantReplacementMap_comp f g

/-! ### Functoriality of the presheaves of homotopy groups -/

/-- The map of homotopy groups of the identity is the identity. -/
lemma piGrpMap_id (Z : MotSpaceFtOn S) [Z.IsFibrant] (n : ℕ) : piGrpMap (𝟙 Z) n = 𝟙 _ := by
  ext V a
  exact π.map_id a

/-- The maps of homotopy groups compose. -/
lemma piGrpMap_comp {Z W U : MotSpaceFtOn S} [Z.IsFibrant] [W.IsFibrant] [U.IsFibrant]
    (φ : Z ⟶ W) (ψ : W ⟶ U) (n : ℕ) : piGrpMap (φ ≫ ψ) n = piGrpMap φ n ≫ piGrpMap ψ n := by
  ext V a
  exact (π.map_map (φ.app V).right (PointedSSet.app_point (φ.app V) _) (ψ.app V).right
    (PointedSSet.app_point (ψ.app V) _) a).symm

/-- The presheaf behind `π_{n+1+w, w}` on maps of pointed spaces. -/
def motivicPiPresheafMap {X Y : MotSpaceFtOn S} (f : X ⟶ Y) (n w : ℕ) :
    motivicPiPresheaf X n w ⟶ motivicPiPresheaf Y n w :=
  gmLoopsIterMap w (piGrpMap (fibrantReplacementMap f) n)

/-- The map of the presheaves behind `π_{n+1+w,w}` of the identity is the identity. -/
lemma motivicPiPresheafMap_id (X : MotSpaceFtOn S) (n w : ℕ) :
    motivicPiPresheafMap (𝟙 X) n w = 𝟙 _ :=
  (congrArg (fun l ↦ gmLoopsIterMap w (piGrpMap l n)) (fibrantReplacementMap_id X)).trans
    ((congrArg (gmLoopsIterMap w) (piGrpMap_id _ n)).trans (gmLoopsIterMap_id w _))

/-- The maps of the presheaves behind `π_{n+1+w,w}` compose. -/
lemma motivicPiPresheafMap_comp {X Y Z : MotSpaceFtOn S} (f : X ⟶ Y) (g : Y ⟶ Z) (n w : ℕ) :
    motivicPiPresheafMap (f ≫ g) n w = motivicPiPresheafMap f n w ≫ motivicPiPresheafMap g n w :=
  (congrArg (gmLoopsIterMap w) ((congrArg (fun l ↦ piGrpMap l n)
    (fibrantReplacementMap_comp f g)).trans (piGrpMap_comp _ _ n))).trans
      (gmLoopsIterMap_comp w _ _)

/-! ### Naturality of `π_{n+1}(Ω^{2,1} Z) ≅ ker (π_{n+2} Z(𝔾ₘ × -) ⟶ π_{n+2} Z)` -/

/-- The map `π_{n+1}(Map_*(S¹, W)) ⟶ π_{n+2}(W)` is natural in `W`. -/
lemma loopsPiMap_natural {W W' : MotSpaceFtOn S} [W.IsFibrant] [W'.IsFibrant] (ψ : W ⟶ W')
    (n : ℕ) :
    piGrpMap ((loops S).map ψ) n ≫ loopsPiMap W' n = loopsPiMap W n ≫ piGrpMap ψ (n + 1) := by
  ext V a
  exact loopPi_natural (ψ.app V) circleQuotient boundaryIntervalι_circleQuotient n a

/-- The map from `π_{m+1}` of the `𝔾ₘ`-homotopy fibre to the `𝔾ₘ`-loops of `π_{m+1}` is natural.
-/
lemma gmFiberPiMap_natural {Z W : MotSpaceFtOn S} [Z.IsFibrant] [W.IsFibrant] (φ : Z ⟶ W)
    (m : ℕ) :
    piGrpMap (gmHomotopyFiberMap φ) m ≫ gmFiberPiMap W m =
      gmFiberPiMap Z m ≫ gmLoopsMap (piGrpMap φ m) := by
  ext V a
  exact Subtype.ext (SSet.KanComplex.π_map_map_eq _ _ _ _
    (congrArg (fun t ↦ (t.app V).right) (gmHomotopyFiberMap_π φ)) _ _ _ _ a)

/-- The isomorphism `π_{n+1}(Ω^{2,1} Z) ≅ ker (π_{n+2} Z(𝔾ₘ × -) ⟶ π_{n+2} Z)` is natural in `Z`. -/
theorem loopsP1PiMap_natural {Z W : MotSpaceFtOn S} [Z.IsFibrant] [W.IsFibrant] (φ : Z ⟶ W)
    (n : ℕ) :
    piGrpMap (loopsP1Map φ) n ≫ loopsP1PiMap W n =
      loopsP1PiMap Z n ≫ gmLoopsMap (piGrpMap φ (n + 1)) :=
  paste_two (loopsPiMap_natural (gmHomotopyFiberMap φ) n) (gmFiberPiMap_natural φ (n + 1))

/-! ### Naturality of the suspension map -/

variable {E E' F F' : MotSpaceFtOn S} {σ : (circle S ⊗ E) ⊗ gm S ⟶ E'}
  {τ : (circle S ⊗ F) ⊗ gm S ⟶ F'} {f : E ⟶ F} {f' : E' ⟶ F'}

/-- The extension of the suspension map to the fibrant replacement is natural, after precomposing
with the map into the replacement. -/
lemma suspensionLift_natural (h : σ ≫ f' = (circle S ◁ f) ▷ gm S ≫ τ) :
    E.toFibrantReplacement ≫ suspensionLift σ ≫ loopsP1Map (fibrantReplacementMap f') =
      E.toFibrantReplacement ≫ fibrantReplacementMap f ≫ suspensionLift τ :=
  lift_square (toFibrantReplacement_suspensionLift σ) (toFibrantReplacement_suspensionLift τ)
    (toFibrantReplacement_naturality f)
    ((loopsP1Adjoint_comp _ _).symm.trans ((congrArg loopsP1Adjoint
      (square_assoc h (toFibrantReplacement_naturality f'))).trans (comp_loopsP1Adjoint f _)))

/-- The suspension map on homotopy groups is natural. -/
lemma suspensionPiMap_natural (h : σ ≫ f' = (circle S ◁ f) ▷ gm S ≫ τ) (n : ℕ) :
    suspensionPiMap σ n ≫ gmLoopsMap (piGrpMap (fibrantReplacementMap f') (n + 1)) =
      piGrpMap (fibrantReplacementMap f) n ≫ suspensionPiMap τ n :=
  paste_three (loopsP1PiMap_natural (fibrantReplacementMap f') n)
    ((piGrpMap_comp _ _ n).symm.trans
      ((piGrpMap_eq_of_toFibrantReplacement_comp_eq _ _ (suspensionLift_natural h) n).trans
        (piGrpMap_comp _ _ n)))

/-- **The suspension map is natural**: for maps `f : E ⟶ F`, `f' : E' ⟶ F'` that commute with
`σ : (S¹ ∧ E) ∧ 𝔾ₘ ⟶ E'` and `τ : (S¹ ∧ F) ∧ 𝔾ₘ ⟶ F'`. The two extensions to the fibrant
replacement that the square compares agree on homotopy groups (`MotivicLiftUnique.lean`). -/
theorem motivicSuspension_natural (h : σ ≫ f' = (circle S ◁ f) ▷ gm S ≫ τ) (n w : ℕ) :
    motivicSuspension σ n w ≫ motivicPiPresheafMap f' (n + 1) (w + 1) =
      motivicPiPresheafMap f n w ≫ motivicSuspension τ n w :=
  (gmLoopsIterMap_comp w _ _).symm.trans
    ((congrArg (gmLoopsIterMap w) (suspensionPiMap_natural h n)).trans (gmLoopsIterMap_comp w _ _))

end MotSpaceFtOn

end AtlasOfSpheres
