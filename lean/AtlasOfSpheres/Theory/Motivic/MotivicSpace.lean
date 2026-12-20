import AtlasOfSpheres.Theory.Motivic.SmFtSite
import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import AtlasOfSpheres.Theory.Simplicial.PointedCircle
import TauCeti.AlgebraicGeometry.GroupScheme.MultiplicativeGroup
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.Smooth

/-!
# Motivic spaces and motivic spheres

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

A (pointed) space over a scheme `S` is a pointed simplicial presheaf on `Sm/S` (`MotSpaceOn S`,
functors `(Sm/S)ᵒᵖ ⥤ PointedSSet` into TauCeti's pointed simplicial sets): the objects on which
the unstable motivic homotopy theory of Morel–Voevodsky lives (they use simplicial sheaves, which
give the same homotopy theory; simplicial presheaves are the usual choice since Jardine and
Dugger–Hollander–Isaksen). The homotopy theory itself (Nisnevich-local and `𝔸¹`-weak
equivalences, the homotopy category) is not in this file: the homotopy sheaves are defined with a
fibrant replacement in `MotivicHomotopy.lean`.

The motivic sphere `S^{p,q} = S^{p-q}_s ∧ 𝔾_m^{∧q}` (`motSphereOn`) is defined for every base the
same way: the constant presheaf on the simplicial sphere `S^{p-q} = (S¹)^{∧(p-q)}`, the smash
powers of the circle `Δ[1]/∂Δ[1]` in the universe of `S` (`PtSSet.sphere`, `PointedCircle.lean`;
until 2026-12-10 the universe lift of TauCeti's spheres in the universe `0`, the same objects),
smashed objectwise with `q` copies of `𝔾_m`, the presheaf represented by
TauCeti's multiplicative group scheme `𝔾_{m,S}` and pointed at its unit section. `𝔾_{m,S}` is the
base change of `𝔾_m = Spec ℤ[t, t⁻¹]` along `S ⟶ Spec ℤ`, so `S^{p,q}` over `S` is the pullback of
`S^{p,q}` over `Spec ℤ`; it is smooth over `S` by TauCeti's smoothness of diagonalizable group
schemes with torsion-free character group (`smooth_Gm`). The smash product is the objectwise one,
the monoidal structure of the functor category on TauCeti's smash product of pointed simplicial
sets.

Morel–Voevodsky's spaces are presheaves on `Sm/S` of finite type, an essentially small category
(`SmFtSite S`, `SmFtSite.lean`), which the small object argument needs. `MotSpaceFtOn S` are the
pointed simplicial presheaves there, and `MotSpaceOn.restrictFt` restricts a space on all of `Sm/S`
to it; the sphere restricts objectwise, so it is still `S^{p-q}_s ∧ 𝔾_m^{∧q}` there.

`MotSpace k` and `MotSphere k p q` are the cases `S = Spec k` for a commutative ring `k`, on the
site of finite type; they replace the placeholders of the same names in `Core.lean` (2026-12-10).
-/

universe u

open CategoryTheory MonoidalCategory MorphismProperty AlgebraicGeometry
open scoped MonObj


noncomputable section

namespace AtlasOfSpheres

/-! ### Discrete pointed simplicial sets -/

/-- A pointed type as a discrete (constant) pointed simplicial set. -/
def discretePointedSSet : Pointed.{u} ⥤ TauCeti.PointedSSet.{u} :=
  Functor.const SimplexCategoryᵒᵖ ⋙ TauCeti.PointedSSet.fromSimplicialPointed

/-! ### Spaces -/

/-- Pointed spaces over `S`: pointed simplicial presheaves on `Sm/S`. -/
abbrev MotSpaceOn (S : Scheme.{u}) : Type (u + 1) :=
  (SmSite S)ᵒᵖ ⥤ TauCeti.PointedSSet.{u}

variable {S : Scheme.{u}}

/-- The unique morphism of a smooth `S`-scheme to `S`. -/
def toSmBase (U : SmSite S) : U ⟶ smBase S :=
  MorphismProperty.Over.homMk U.hom (Category.comp_id _)

/-- The map to the base is unique: `S` is terminal in `Sm/S`. -/
theorem toSmBase_uniq {U : SmSite S} (f : U ⟶ smBase S) : f = toSmBase U := by
  ext
  exact (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)

/-- A smooth `S`-scheme `G` pointed by a section `e : S ⟶ G` gives a pointed presheaf of sets
`U ↦ Hom(U, G)`, pointed by `U ⟶ S ⟶ G`. -/
def pointedYoneda (G : SmSite S) (e : smBase S ⟶ G) : (SmSite S)ᵒᵖ ⥤ Pointed.{u} where
  obj U := ⟨U.unop ⟶ G, toSmBase U.unop ≫ e⟩
  map f := ⟨fun g ↦ f.unop ≫ g, by
    simp only
    rw [← Category.assoc, toSmBase_uniq (f.unop ≫ toSmBase _)]⟩

/-- The constant presheaf of a pointed simplicial set. -/
def MotSpaceOn.const (S : Scheme.{u}) (K : TauCeti.PointedSSet.{u}) : MotSpaceOn S :=
  (Functor.const _).obj K

/-! ### The multiplicative group -/

/-- `ULift ℤ` has no additive torsion, as `ℤ`. -/
instance : IsAddTorsionFree (ULift.{u} ℤ) :=
  (AddEquiv.ulift (α := ℤ)).injective.isAddTorsionFree (AddEquiv.ulift (α := ℤ)).toAddMonoidHom

/-- TauCeti's multiplicative group scheme `𝔾_{m,S}`, the base change of `𝔾_m` over `Spec ℤ`, is
smooth over `S`. -/
instance smooth_Gm (S : Scheme.{u}) : Smooth (TauCeti.GroupScheme.Gm S).X.hom :=
  TauCeti.GroupScheme.smooth_diagonalizable (S := S) (M := ULift.{u} ℤ)

/-- `𝔾_{m,S}` as a smooth `S`-scheme. -/
def gmSm (S : Scheme.{u}) : SmSite S :=
  MorphismProperty.Over.mk ⊤ (TauCeti.GroupScheme.Gm S).X.hom (smooth_Gm S)

/-- The unit section `1 : S ⟶ 𝔾_{m,S}`. -/
def gmOne (S : Scheme.{u}) : smBase S ⟶ gmSm S :=
  MorphismProperty.Over.homMk (η[(TauCeti.GroupScheme.Gm S).X]).left
    (CategoryTheory.Over.w η[(TauCeti.GroupScheme.Gm S).X])

/-- `𝔾_m`, pointed at `1`, as a pointed motivic space over `S`. -/
def gmSpace (S : Scheme.{u}) : MotSpaceOn S :=
  pointedYoneda (gmSm S) (gmOne S) ⋙ discretePointedSSet

/-- The smash powers `𝔾_m^{∧q}`, computed objectwise. -/
def gmSmashPow (S : Scheme.{u}) : ℕ → MotSpaceOn S
  | 0 => 𝟙_ (MotSpaceOn S)
  | q + 1 => gmSmashPow S q ⊗ gmSpace S

/-- The motivic sphere `S^{p,q} = S^{p-q}_s ∧ 𝔾_m^{∧q}` over `S`: the constant simplicial sphere
`S^{p-q} = (S¹)^{∧(p-q)}` smashed with `q` copies of `𝔾_m`. For `q > p` this is `S^{q,q}`. -/
def motSphereOn (S : Scheme.{u}) (p q : ℕ) : MotSpaceOn S :=
  MotSpaceOn.const S (PtSSet.sphere (p - q)) ⊗ gmSmashPow S q

/-! ### Spaces on smooth schemes of finite type -/

/-- Pointed spaces on the essentially small site `SmFtSite S` of smooth `S`-schemes with
quasi-compact and separated total space (for `S = Spec k`: smooth, separated and of finite type,
Morel–Voevodsky's site). -/
abbrev MotSpaceFtOn (S : Scheme.{u}) : Type (u + 1) :=
  (SmFtSite S)ᵒᵖ ⥤ TauCeti.PointedSSet.{u}

/-- Restriction of a space on all smooth `S`-schemes to those of finite type. -/
def MotSpaceOn.restrictFt (S : Scheme.{u}) : MotSpaceOn S ⥤ MotSpaceFtOn S :=
  (Functor.whiskeringLeft _ _ _).obj (SmFtSite.toSm S).op

/-- Pointed motivic spaces over `Spec k`, for a commutative ring `k`: pointed simplicial presheaves
on smooth `k`-schemes of finite type. -/
abbrev MotSpace (k : Type u) [CommRing k] : Type (u + 1) :=
  MotSpaceFtOn (Spec (CommRingCat.of k))

/-- The sphere `S^{d+q,q} = S^d_s ∧ 𝔾ₘ^{∧q}` on the smooth `S`-schemes of finite type, indexed by
its simplicial dimension `d` and its weight `q` (no subtraction: the structure maps of the sphere
spectrum raise both by one, `MotivicStable.lean`). -/
def motSphereFt (S : Scheme.{u}) (d q : ℕ) : MotSpaceFtOn S :=
  (MotSpaceOn.restrictFt S).obj (MotSpaceOn.const S (PtSSet.sphere d) ⊗ gmSmashPow S q)

/-- The motivic sphere `S^{p,q} = S^{p-q}_s ∧ 𝔾ₘ^{∧q}` over `Spec k`, restricted to smooth
`k`-schemes of finite type. -/
def MotSphere (k : Type u) [CommRing k] (p q : ℕ) : MotSpace k :=
  (MotSpaceOn.restrictFt _).obj (motSphereOn (Spec (CommRingCat.of k)) p q)

lemma motSphere_eq (k : Type u) [CommRing k] (p q : ℕ) :
    MotSphere k p q = motSphereFt (Spec (CommRingCat.of k)) (p - q) q := rfl

end AtlasOfSpheres

end
