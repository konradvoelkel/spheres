import AtlasOfSpheres.Theory.Motivic.MotivicLeftProper
import AtlasOfSpheres.Theory.Motivic.MotivicSteinberg

/-!
# Homotopies along the affine line, on presheaves of points

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For presheaves of sets `F`, `G` on the smooth schemes of finite type, a map `H : F × 𝔸¹ ⟶ G` is a
homotopy between `H(-, 0)` and `H(-, 1)`. One of these is an A¹-equivalence if and only if the other
is (`isA1Equiv_homotopy_iff`). In particular a section that is a deformation retract is an
A¹-equivalence (`isA1Equiv_of_lineRetract`).

The proof: for a motivically fibrant `R`, the presheaf `V ↦ R(V × 𝔸¹)` receives an objectwise
equivalence from `R`, and both evaluations are retractions of it.

## Generality

Every base scheme `S`, and presheaves that need not be representable.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet
open AtlasOfSpheres.SPsh AtlasOfSpheres.Steinberg

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}} {R : SPsh S}

/-! ## Fibrant presheaves and the affine line -/

/-- *The values of a motivically fibrant presheaf are invariant under the affine line.* -/
theorem SPsh.IsMotivicFibrant.isWeakHomotopyEquivalence_map_affineLineπ (hR : IsMotivicFibrant R)
    (U : SmFtSite S) : IsWeakHomotopyEquivalence (R.map U.affineLineπ.op) := by
  let U₀ : SmFtSite.Sk S := (equivSmallModel.{u} (SmFtSite S)).functor.obj U
  let e : U ≅ (SmFtSite.sk S).obj U₀ := (equivSmallModel.{u} (SmFtSite S)).unitIso.app U
  have h₀ := hR.isWeakHomotopyEquivalence_affineLineπ_sk U₀
  have h₁ : IsWeakHomotopyEquivalence (R.map ((SmFtSite.sk S).obj U₀).affineLineπ.op) := by
    have : IsWeakHomotopyEquivalence ((repIso R _).hom ≫
        R.map ((SmFtSite.sk S).obj U₀).affineLineπ.op) := by
      rw [← map_repIso_hom]
      infer_instance
    exact .of_precomp (repIso R _).hom _
  have i₁ : IsIso (lineMap e.hom) := ⟨lineMap e.inv, lineMap_comp_inv e, lineMap_comp_inv e.symm⟩
  have h₂ : IsWeakHomotopyEquivalence (R.map e.hom.op ≫ R.map U.affineLineπ.op) := by
    rw [← Functor.map_comp, ← op_comp, ← lineMap_π, op_comp, Functor.map_comp]
    infer_instance
  exact .of_precomp (R.map e.hom.op) _

/-! ## The presheaf of values on `V × 𝔸¹` -/

variable (S) in
/-- `V ↦ V × 𝔸¹`, as a functor. -/
def lineFunctor : SmFtSite S ⥤ SmFtSite S where
  obj V := V.affineLine
  map f := lineMap f
  map_id V := line_ext (by rw [lineMap_π, Category.id_comp, Category.comp_id])
    (by rw [pull_lineMap, pull_id])
  map_comp f g := line_ext (by rw [lineMap_π, Category.assoc, lineMap_π, lineMap_π_assoc])
    (by rw [pull_lineMap, pull_comp, pull_lineMap, pull_lineMap])

/-- The presheaf `V ↦ R(V × 𝔸¹)`. -/
def linePaths (R : SPsh S) : SPsh S := (lineFunctor S).op ⋙ R

/-- The constant paths. -/
def toLinePaths (R : SPsh S) : R ⟶ linePaths R where
  app V := R.map V.unop.affineLineπ.op
  naturality V W g := by
    change R.map g ≫ R.map W.unop.affineLineπ.op =
      R.map V.unop.affineLineπ.op ≫ R.map (lineMap g.unop).op
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, lineMap_π]
    rfl

lemma lineSec_intCast_comp {V W : SmFtSite S} (g : W ⟶ V) (a : ℤ) :
    lineSec (a : Fun W) ≫ lineMap g = g ≫ lineSec (a : Fun V) :=
  line_ext (by rw [Category.assoc, Category.assoc, lineMap_π, lineSec_π, Category.comp_id,
      lineSec_π_assoc])
    (by rw [pull_comp, pull_comp, pull_lineMap, pull_lineSec, pull_lineSec, map_intCast])

/-- Evaluation at an integer. -/
def evLinePaths (R : SPsh S) (a : ℤ) : linePaths R ⟶ R where
  app V := R.map (lineSec (a : Fun V.unop)).op
  naturality V W g := by
    change R.map (lineMap g.unop).op ≫ R.map (lineSec (a : Fun W.unop)).op =
      R.map (lineSec (a : Fun V.unop)).op ≫ R.map g
    rw [← Functor.map_comp, ← op_comp, lineSec_intCast_comp, op_comp, Functor.map_comp]
    rfl

lemma toLinePaths_ev (R : SPsh S) (a : ℤ) : toLinePaths R ≫ evLinePaths R a = 𝟙 R := by
  ext V : 2
  change R.map V.unop.affineLineπ.op ≫ R.map (lineSec (a : Fun V.unop)).op = 𝟙 _
  rw [← Functor.map_comp, ← op_comp, lineSec_π]
  exact R.map_id V

/-- Evaluation is an A¹-equivalence when `R` is fibrant. -/
lemma isA1Equiv_evLinePaths (hR : IsMotivicFibrant R) (a : ℤ) : IsA1Equiv (evLinePaths R a) :=
  .of_precomp (isA1Equiv_of_objectwise (toLinePaths R) fun V ↦
    hR.isWeakHomotopyEquivalence_map_affineLineπ V.unop)
    (by rw [toLinePaths_ev]; exact isA1Equiv_of_isIso _)

/-! ## Presheaves of points -/

variable (S) in
/-- Presheaves of sets on the smooth schemes of finite type. -/
abbrev Pts : Type (u + 1) := (SmFtSite S)ᵒᵖ ⥤ Type u

/-- A presheaf of sets, as a discrete simplicial presheaf. -/
abbrev dis : Pts S ⥤ SPsh S := (Functor.whiskeringRight _ _ _).obj (Functor.const SimplexCategoryᵒᵖ)

/-- Two maps of sets agree if they agree on elements. -/
lemma typ_ext {A B : Type u} {f g : A ⟶ B} (h : ∀ x : A, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- The presheaf `F × 𝔸¹`. -/
def timesLine (F : Pts S) : Pts S where
  obj V := F.obj V × Fun V.unop
  map g := TypeCat.ofHom fun x ↦ (F.map g x.1, pull g.unop x.2)
  map_id V := typ_ext fun x : F.obj V × Fun V.unop ↦
    Prod.ext (Functor.map_id_apply F V x.1) (pull_id (U := V.unop) x.2)
  map_comp {U _ _} g h := typ_ext fun x : F.obj U × Fun U.unop ↦
    Prod.ext (Functor.map_comp_apply F g h x.1) (pull_comp h.unop g.unop x.2)

/-- The point `(x, t)` of `F × 𝔸¹`. -/
def tl {F : Pts S} {V : (SmFtSite S)ᵒᵖ} (x : F.obj V) (t : Fun V.unop) : (timesLine F).obj V :=
  (x, t)

/-- The section of `F × 𝔸¹` at an integer. -/
def atInt (F : Pts S) (a : ℤ) : F ⟶ timesLine F where
  app V := TypeCat.ofHom fun x ↦ tl x (a : Fun V.unop)
  naturality _ _ g := typ_ext fun _ ↦ Prod.ext rfl (map_intCast (pull g.unop) a).symm

/-- The point `(x, t)` over `V × 𝔸¹`, for a point `x` over `V` and the coordinate `t`. -/
def linePt {F : Pts S} (V : SmFtSite S) (x : F.obj (op V)) :
    (timesLine F).obj (op V.affineLine) := tl (F.map V.affineLineπ.op x) (lineCrd V)

/-- A map out of `F × 𝔸¹`, as a map to paths. -/
def toPaths {F : Pts S} (h : dis.obj (timesLine F) ⟶ R) : dis.obj F ⟶ linePaths R where
  app V :=
    { app := fun n ↦ TypeCat.ofHom fun x ↦
        (h.app (op V.unop.affineLine)).app n (linePt V.unop x)
      naturality := fun n m θ ↦ typ_ext fun x ↦
        ConcreteCategory.congr_hom ((h.app (op V.unop.affineLine)).naturality θ)
          (linePt V.unop x) }
  naturality V W g := NatTrans.ext (funext fun n ↦ typ_ext fun x ↦ by
    have k := ConcreteCategory.congr_hom (NatTrans.congr_app (h.naturality (lineMap g.unop).op) n)
      (linePt V.unop x)
    refine Eq.trans (congrArg ((h.app (op W.unop.affineLine)).app n) (Prod.ext ?_ ?_)) k
    · change F.map W.unop.affineLineπ.op (F.map g x) =
        F.map (lineMap g.unop).op (F.map V.unop.affineLineπ.op x)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, lineMap_π]
      rfl
    · exact (pull_lineMap g.unop).symm)

lemma toPaths_ev {F : Pts S} (h : dis.obj (timesLine F) ⟶ R) (a : ℤ) :
    toPaths h ≫ evLinePaths R a = dis.map (atInt F a) ≫ h := by
  refine NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun n ↦
    typ_ext fun x ↦ ?_))
  have k := ConcreteCategory.congr_hom
    (NatTrans.congr_app (h.naturality (lineSec (a : Fun V.unop)).op) n)
    (linePt V.unop x)
  refine Eq.trans k.symm (congrArg ((h.app V).app n) (Prod.ext ?_ ?_))
  · change F.map (lineSec (a : Fun V.unop)).op (F.map V.unop.affineLineπ.op x) = x
    rw [← Functor.map_comp_apply, ← op_comp, lineSec_π]
    exact Functor.map_id_apply F V x
  · exact pull_lineSec _

/-- *A¹-homotopic maps are A¹-equivalences together.* -/
theorem isA1Equiv_homotopy_iff {F G : Pts S} (H : timesLine F ⟶ G) (a b : ℤ) :
    IsA1Equiv (dis.map (atInt F a ≫ H)) ↔ IsA1Equiv (dis.map (atInt F b ≫ H)) := by
  suffices h : ∀ a b : ℤ, IsA1Equiv (dis.map (atInt F a ≫ H)) →
      IsA1Equiv (dis.map (atInt F b ≫ H)) from ⟨h a b, h b a⟩
  intro a b h
  let η := (toFibrantReplacement S).app (dis.obj G)
  have hη : IsA1Equiv η := isA1Equiv_toFibrantReplacement _
  have hR := isMotivicFibrant_fibrantReplacement (dis.obj G)
  have key (c : ℤ) : toPaths (dis.map H ≫ η) ≫ evLinePaths _ c = dis.map (atInt F c ≫ H) ≫ η := by
    rw [toPaths_ev, Functor.map_comp, Category.assoc]
  have h₁ : IsA1Equiv (toPaths (dis.map H ≫ η)) :=
    .of_postcomp (isA1Equiv_evLinePaths hR a) (by rw [key]; exact h.comp hη)
  exact .of_postcomp hη (by rw [← key]; exact h₁.comp (isA1Equiv_evLinePaths hR b))

/-- *A deformation retract along the affine line is an A¹-equivalence*: `r` is a retraction of `i`,
and `H` is a homotopy from `r ≫ i` to the identity. -/
theorem isA1Equiv_of_lineRetract {F G : Pts S} (i : F ⟶ G) (r : G ⟶ F) (hr : i ≫ r = 𝟙 F)
    (H : timesLine G ⟶ G) (h₀ : atInt G 0 ≫ H = r ≫ i) (h₁ : atInt G 1 ≫ H = 𝟙 G) :
    IsA1Equiv (dis.map i) ∧ IsA1Equiv (dis.map r) := by
  have h : IsA1Equiv (dis.map r ≫ dis.map i) := by
    rw [← Functor.map_comp, ← h₀, isA1Equiv_homotopy_iff H 0 1, h₁]
    exact isA1Equiv_of_isIso _
  have hr' : dis.map i ≫ dis.map r = 𝟙 _ := by rw [← Functor.map_comp, hr,
    CategoryTheory.Functor.map_id]
  have k : IsA1Equiv (dis.map r) := fun V ↦ by
    have a := h V
    have b := isA1Equiv_of_isIso (𝟙 (dis.obj F)) V
    rw [← hr'] at b
    rw [Functor.map_comp, NatTrans.comp_app] at a b
    exact isWeakHomotopyEquivalence_of_two_out_of_six (((SPsh.fibrantReplacement S).map
      (dis.map i)).app V) _ (((SPsh.fibrantReplacement S).map (dis.map i)).app V)
  exact ⟨.of_postcomp k (by rw [hr']; exact isA1Equiv_of_isIso _), k⟩

end AtlasOfSpheres

end
