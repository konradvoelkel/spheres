import AtlasOfSpheres.ForMathlib.CategoryTheory.Sites.OverForget
import AtlasOfSpheres.Theory.Motivic.SmoothNisnevich
import Mathlib.AlgebraicGeometry.Sites.Proetale

/-!
# The sheaf `𝔾ₘ` on smooth schemes

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* **The forgetful functor `Sm/S ⥤ Sch/S` is continuous** for the Nisnevich topologies (an instance):
  a Nisnevich sheaf on all `S`-schemes restricts to a Nisnevich sheaf on the smooth ones. `Sm/S`
  does not have all pullbacks, but those along the members of a covering are enough
  (`MorphismProperty.isContinuous_comap_forget_of_le`).
* `GmOn S`: the sheaf of units `𝔾ₘ` on `Sm/S`, for every scheme `S`: TauCeti's fpqc sheaf
  `Scheme.Gm S`, restricted. Its sections over `U` are `Γ(U, 𝒪_U)ˣ` by definition (`GmOn_obj`).
* `GmSheaf k`: the case `S = Spec k`, the atlas's `𝔾ₘ`; `GmSheaf.sectionsEquiv`: its sections over
  `Spec k` are `kˣ`.
* `GmSheafified k`: the definition of `GmSheaf k` until 2026-12-16, the sheafification of the same
  presheaf. `gmSheafIsoSheafified`: **the two are isomorphic**, by the sheafification map
  (`toSheafify_gmSheafIsoSheafified`). So the atlas statements about `𝔾ₘ` mean the same as before
  (`gmSheafifiedSectionsEquiv`, `setSheafIso_gmSheaf_iff`).
-/

universe u

open CategoryTheory Limits Precoverage GrothendieckTopology Opposite MorphismProperty
open AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme TauCeti

noncomputable section

namespace AtlasOfSpheres

variable {S : Scheme.{u}}

/-- **The inclusion `Sm/S ⥤ Sch/S` is continuous**: a Nisnevich sheaf on all `S`-schemes restricts
to one on the smooth `S`-schemes. -/
instance : (MorphismProperty.Over.forget smoothMorphisms ⊤ S).IsContinuous (smNisnevichTopology S)
    (nisnevichTopology.over S) := by
  have h := isContinuous_comap_forget_of_le (S := S) nisnevichPrecoverage.{u}
    nisnevichPrecoverage_le_smooth
  rwa [toGrothendieck_comap_forget_eq_restrictedTopology _ nisnevichPrecoverage_le_smooth] at h

/-- The sheaf of units `𝔾ₘ : U ↦ Γ(U, 𝒪_U)ˣ` on the smooth `S`-schemes: TauCeti's fpqc sheaf `𝔾ₘ` on
all `S`-schemes, restricted. -/
def GmOn (S : Scheme.{u}) : AbSheafOn S :=
  ((MorphismProperty.Over.forget smoothMorphisms ⊤ S).sheafPushforwardContinuous AddCommGrpCat.{u}
    (smNisnevichTopology S) (nisnevichTopology.over S)).obj
    ⟨(Scheme.Gm S).obj, (Scheme.Gm S).property.of_le fun _ _ h ↦ by
      rw [GrothendieckTopology.mem_over_iff] at h ⊢
      exact proetaleTopology_le_fpqcTopology _ (etaleTopology_le_proetaleTopology _
        (nisnevichTopology_le_etaleTopology _ h))⟩

/-- The sections of `𝔾ₘ` over `U` are the units of the global functions. -/
theorem GmOn_obj (S : Scheme.{u}) (U : SmSite S) :
    (GmOn S).obj.obj (op U) = AddCommGrpCat.of (Additive Γ(U.left, ⊤)ˣ) := rfl

variable (k : Type u) [CommRing k]

/-- The sheaf of units `𝔾ₘ : U ↦ Γ(U, 𝒪_U)ˣ` on the smooth `k`-schemes. -/
def GmSheaf : AbSheaf k := GmOn (Spec (CommRingCat.of k))

/-- The sections of `𝔾ₘ` over `Spec k` are the units of `k`. -/
def GmSheaf.sectionsEquiv : (GmSheaf k).sections ≃+ Additive kˣ :=
  (Units.mapEquiv
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toMulEquiv).toAdditive

/-! ### The sheafified presheaf -/

/-- The presheaf of units on `Sm/k`, sheafified: the definition of `GmSheaf k` until 2026-12-16. -/
def GmSheafified : AbSheaf k :=
  (presheafToSheaf _ _).obj
    ((MorphismProperty.Over.forget smoothMorphisms ⊤ _).op ⋙
      (Scheme.Gm (Spec (CommRingCat.of k))).obj)

/-- **`𝔾ₘ` is its sheafification**: the presheaf of units is a sheaf already. -/
def gmSheafIsoSheafified : GmSheaf k ≅ GmSheafified k :=
  sheafificationIso (GmSheaf k)

/-- The isomorphism with the former definition is the sheafification map. -/
theorem toSheafify_gmSheafIsoSheafified :
    (gmSheafIsoSheafified k).hom.hom = toSheafify _ (GmSheaf k).obj := rfl

/-- The sections over `Spec k` of the two definitions agree. -/
def gmSheafifiedSectionsEquiv : (GmSheaf k).sections ≃+ (GmSheafified k).sections :=
  (((sheafToPresheaf _ _).mapIso (gmSheafIsoSheafified k)).app _).addCommGroupIsoToAddEquiv

variable {k} in
/-- A sheaf of sets is isomorphic to one exactly if it is isomorphic to the other: the atlas
statement on `π_{0,0}` of `𝔾ₘ` does not depend on the definition. -/
theorem setSheafIso_gmSheaf_iff (F : SetSheaf k) :
    SetSheaf.Iso F (GmSheaf k).toSet ↔ SetSheaf.Iso F (GmSheafified k).toSet := by
  have i : (GmSheaf k).toSet ≅ (GmSheafified k).toSet :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (Functor.isoWhiskerRight ((sheafToPresheaf _ _).mapIso (gmSheafIsoSheafified k))
        (forget AddCommGrpCat))
  exact ⟨fun ⟨e⟩ ↦ ⟨e ≪≫ i⟩, fun ⟨e⟩ ↦ ⟨e ≪≫ i.symm⟩⟩

end AtlasOfSpheres

end
