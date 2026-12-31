import AtlasOfSpheres.Theory.Motivic.AlbertTransitive
import AtlasOfSpheres.Theory.Motivic.OctonionicPlaneSpheres

/-!
# The split octonionic plane as a quotient of the automorphisms of the Albert algebra

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.
## Main definitions and results

* `stabE R`: the stabilizer in `F4 R` of the base point `pointE R = diag (0, 1, 0)` of the plane.
* `orbit`: the orbit map from the cosets `F4 R ⧸ stabE R` to the points of the plane over `R`; it is
  injective over every ring and bijective over every local ring (`orbit_bijective`).
* `orbitMap S`: the same on the smooth `S`-schemes, from the presheaf of cosets `f4Quot S`. It is
  injective on all points and Zariski-locally surjective (`exists_orbit_eq`).
* `isA1Equiv_orbitMap`, `ptA1Iso_f4Quot`: *it is an A¹-equivalence of pointed motivic spaces* from
  the cosets to `op2Space S`.

`OctonionicPlaneSheaf.lean` has the statement on sheaves.

The stabilizer is not identified with any other group here, and no classifying space is formed. For
what is not proved about the group see `SplitAlbertAutomorphisms.lean`.

## Generality

Every scheme `S`; the site is `SmFtSite S`, the smooth `S`-schemes that are quasi-compact and
separated.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh
open AtlasOfSpheres.OP2.Symplectic (mem_basicOpen_iff_valAt)

noncomputable section

namespace AtlasOfSpheres.OP2

/-! ## The stabilizer -/

section Ring

variable {R T : Type u} [CommRing R] [CommRing T]

variable (R) in
/-- The stabilizer of the base point `pointE R` of the plane, the diagonal matrix `(0, 1, 0)`. -/
def stabE : Subgroup (F4 R) := MulAction.stabilizer (F4 R) (pointE R)

lemma mem_stabE {g : F4 R} : g ∈ stabE R ↔ g.1 (pointE R) = pointE R := Iff.rfl

lemma stabE_le_comap (f : R →+* T) : stabE R ≤ (stabE T).comap (F4.map f) := fun g hg ↦ by
  rw [Subgroup.mem_comap, mem_stabE, ← map_pointE f, F4.map_apply, mem_stabE.1 hg]

/-- Base change of the cosets of the stabilizer. -/
def cosetMap (f : R →+* T) : F4 R ⧸ stabE R → F4 T ⧸ stabE T :=
  Quotient.map' (F4.map f) fun a b h ↦ by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    have := stabE_le_comap f h
    rwa [Subgroup.mem_comap, map_mul, map_inv] at this

lemma cosetMap_mk (f : R →+* T) (g : F4 R) :
    cosetMap f (QuotientGroup.mk g) = QuotientGroup.mk (F4.map f g) := rfl

lemma cosetMap_id (x : F4 R ⧸ stabE R) : cosetMap (RingHom.id R) x = x := by
  induction x using QuotientGroup.induction_on with | H g => rw [cosetMap_mk, F4.map_id]

lemma cosetMap_comp {U : Type u} [CommRing U] (f : R →+* T) (k : T →+* U) (x : F4 R ⧸ stabE R) :
    cosetMap (k.comp f) x = cosetMap k (cosetMap f x) := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [cosetMap_mk, cosetMap_mk, cosetMap_mk, F4.map_map]

/-- The orbit map `g ↦ g E`. -/
def orbit : F4 R ⧸ stabE R → {A : AlbertAlgebra R // IsRankOne A} :=
  Quotient.lift (fun g ↦ ⟨g.1 (pointE R), F4.isRankOne g.2 inZ_pointE.rankOne⟩) fun a b h ↦ by
    have h' : (a⁻¹ * b).1 (pointE R) = pointE R := QuotientGroup.leftRel_apply.1 h
    refine Subtype.ext ?_
    change a.1 (pointE R) = b.1 (pointE R)
    have k := congrArg a.1 h'
    rw [← F4.mul_apply, mul_inv_cancel_left] at k
    exact k.symm

lemma orbit_mk (g : F4 R) : (orbit (QuotientGroup.mk g)).1 = g.1 (pointE R) := rfl

lemma orbit_injective : Function.Injective (orbit (R := R)) := by
  intro x y h
  induction x using QuotientGroup.induction_on with | H a => ?_
  induction y using QuotientGroup.induction_on with | H b => ?_
  have h' : a.1 (pointE R) = b.1 (pointE R) := congrArg Subtype.val h
  refine QuotientGroup.eq.2 (mem_stabE.2 ?_)
  rw [F4.mul_apply, ← h', ← F4.mul_apply, inv_mul_cancel, F4.one_apply]

/-- The image of the orbit map: the points conjugate to the base point. -/
lemma mem_range_orbit {A : {A : AlbertAlgebra R // IsRankOne A}} :
    A ∈ Set.range (orbit (R := R)) ↔ ∃ g : F4 R, g.1 (pointE R) = A.1 :=
  ⟨fun ⟨x, h⟩ ↦ by
    induction x using QuotientGroup.induction_on with | H g => exact ⟨g, congrArg Subtype.val h⟩,
    fun ⟨g, h⟩ ↦ ⟨QuotientGroup.mk g, Subtype.ext h⟩⟩

lemma orbit_cosetMap (f : R →+* T) (x : F4 R ⧸ stabE R) :
    (orbit (cosetMap f x)).1 = OP2.map f (orbit x).1 := by
  induction x using QuotientGroup.induction_on with | H g => ?_
  rw [cosetMap_mk, orbit_mk, orbit_mk, ← map_pointE f, F4.map_apply]

/-- A point that is conjugate to `diag (1, 0, 0)` is in the image of the orbit map. -/
lemma mem_range_orbit_of_baseE {A : {A : AlbertAlgebra R // IsRankOne A}} {g : F4 R}
    (h : g.1 A.1 = baseE R) : A ∈ Set.range (orbit (R := R)) := by
  refine mem_range_orbit.2 ⟨(gRot * g)⁻¹, ?_⟩
  have e : (gRot * g).1 A.1 = pointE R := by
    rw [F4.mul_apply, h, gRot_apply]
    refine AlbertAlgebra.ext (funext fun i ↦ ?_) rfl
    fin_cases i <;> rfl
  rw [← e, ← F4.mul_apply, inv_mul_cancel, F4.one_apply]

/-- *Over a local ring the plane is the set of cosets of the stabilizer.* -/
theorem orbit_bijective [IsLocalRing R] : Function.Bijective (orbit (R := R)) :=
  ⟨orbit_injective, fun A ↦
    let ⟨_, h⟩ := exists_apply_eq_baseE A.2
    mem_range_orbit_of_baseE h⟩

end Ring

/-! ## On the smooth schemes over `S` -/

variable (S : Scheme.{u})

/-- The presheaf of groups of the automorphisms of the split Albert algebra. -/
def f4Pre : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u} where
  obj V := GrpCat.of (F4 (Fun V.unop))
  map g := GrpCat.ofHom (F4.map (pull g.unop))
  map_id V := GrpCat.hom_ext (MonoidHom.ext fun x ↦ by
    change F4.map (pull (𝟙 V.unop)) x = x
    rw [show pull (𝟙 V.unop) = RingHom.id _ from RingHom.ext pull_id, F4.map_id])
  map_comp g h := GrpCat.hom_ext (MonoidHom.ext fun x ↦ by
    change F4.map (pull (h.unop ≫ g.unop)) x = F4.map (pull h.unop) (F4.map (pull g.unop) x)
    rw [F4.map_map, show pull (h.unop ≫ g.unop) = (pull h.unop).comp (pull g.unop) from
      RingHom.ext (pull_comp _ _)])

/-- The presheaf of the cosets of the stabilizer, pointed at the coset of the unit. -/
def f4Quot : (SmFtSite S)ᵒᵖ ⥤ Pointed.{u} where
  obj V := Pointed.of (QuotientGroup.mk 1 : F4 (Fun V.unop) ⧸ stabE (Fun V.unop))
  map g := ⟨cosetMap (pull g.unop), congrArg QuotientGroup.mk (map_one (F4.map (pull g.unop)))⟩
  map_id V := Pointed.Hom.ext (funext fun x ↦ by
    change cosetMap (pull (𝟙 V.unop)) x = x
    rw [show pull (𝟙 V.unop) = RingHom.id _ from RingHom.ext pull_id, cosetMap_id])
  map_comp g h := Pointed.Hom.ext (funext fun x ↦ by
    change cosetMap (pull (h.unop ≫ g.unop)) x = cosetMap (pull h.unop) (cosetMap (pull g.unop) x)
    rw [← cosetMap_comp, show pull (h.unop ≫ g.unop) = (pull h.unop).comp (pull g.unop) from
      RingHom.ext (pull_comp _ _)])

/-- The projection from the group to the cosets. -/
def f4ToQuot : f4Pre S ⋙ CategoryTheory.forget GrpCat.{u} ⟶
    f4Quot S ⋙ CategoryTheory.forget Pointed.{u} where
  app V := TypeCat.ofHom fun g ↦ (QuotientGroup.mk g : F4 (Fun V.unop) ⧸ stabE (Fun V.unop))
  naturality _ _ _ := rfl

/-- The orbit map from the cosets to the plane. -/
def orbitMap : f4Quot S ⟶ pointsPre (op2Condition S) where
  app V := ⟨orbit (R := Fun V.unop), rfl⟩
  naturality _ _ g := Pointed.Hom.ext (funext fun x ↦ Subtype.ext (orbit_cosetMap (pull g.unop) x))

/-- The orbit map is injective on all points. -/
theorem orbitMap_injective (V : (SmFtSite S)ᵒᵖ) :
    Function.Injective ((orbitMap S).app V).toFun := orbit_injective

variable {S} in
/-- *The orbit map is surjective Zariski-locally*: every `x` in `V` has an open neighbourhood,
where a function `f` is invertible, on which a given point of the plane is in the image. -/
theorem exists_orbit_eq (V : SmFtSite S) (A : {A : AlbertAlgebra (Fun V) // IsRankOne A})
    (x : V.scheme) : ∃ f : Fun V, x ∈ V.scheme.basicOpen f ∧
      ∀ ⦃W : SmFtSite S⦄ (g : W ⟶ V), IsUnit (pull g f) →
        ∃ q : F4 (Fun W) ⧸ stabE (Fun W), (orbit q).1 = OP2.map (pull g) A.1 := by
  obtain ⟨f, hf, k⟩ := near (φ := valAt x) A.2
  refine ⟨f, (mem_basicOpen_iff_valAt f x).2 hf, fun W g hg ↦ ?_⟩
  obtain ⟨h, hh⟩ := k (Fun W) (pull g) hg
  obtain ⟨q, hq⟩ := mem_range_orbit_of_baseE (A := ⟨_, A.2.map (pull g)⟩) hh
  exact ⟨q, congrArg Subtype.val hq⟩

/-- The orbit map is bijective up to Nisnevich covers; Zariski covers suffice. -/
theorem isLocBij_orbitMap :
    IsLocBij (Functor.whiskerRight (orbitMap S) (CategoryTheory.forget Pointed.{u})) where
  inj V _ _ h := ⟨⊤, nisCover_top V, fun _ _ _ ↦ congrArg _ (orbit_injective h)⟩
  surj V A := by
    choose f hf k using exists_orbit_eq V A
    let T : Sieve V :=
      { arrows := fun W g ↦ ∃ x, IsUnit (pull g (f x))
        downward_closed := fun {W W'} g ⟨x, hx⟩ h ↦ ⟨x, by
          rw [pull_comp]
          exact hx.map _⟩ }
    refine ⟨T, nisCover_of_isUnit f (fun x ↦ ⟨x, hf x⟩) T fun W g i h ↦ ⟨i, h⟩, ?_⟩
    rintro W g ⟨x, hx⟩
    obtain ⟨q, hq⟩ := k x g hx
    exact ⟨q, Subtype.ext hq⟩

/-- *The split octonionic plane is the quotient of `F₄` by the stabilizer of a point*, over every
scheme `S`: the orbit map is an A¹-equivalence of pointed motivic spaces. -/
theorem isA1Equiv_orbitMap : IsA1Equiv ((MotSpaceFtOn.forget S).map
    (Functor.whiskerRight (orbitMap S) discretePointedSSet :
      f4Quot S ⋙ discretePointedSSet ⟶ op2Space S)) :=
  nisnevichLocal S _ (isLocBij_orbitMap S)

/-- The quotient and the plane are A¹-equivalent as pointed motivic spaces. -/
theorem ptA1Iso_f4Quot : PtA1Iso (f4Quot S ⋙ discretePointedSSet) (op2Space S) :=
  .of_equiv _ (isA1Equiv_orbitMap S)

end AtlasOfSpheres.OP2

end
