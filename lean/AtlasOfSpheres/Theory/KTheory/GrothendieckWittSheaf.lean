import AtlasOfSpheres.Theory.KTheory.GrothendieckWittPresheaf
import AtlasOfSpheres.Theory.KTheory.VectorBundleSheaf
import Mathlib.Algebra.Homology.GrothendieckAbelian
import AtlasOfSpheres.Theory.MilnorWitt.SmKTheory

/-!
# Smallness of the Grothendieck–Witt groups, and their Nisnevich sheaves

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

* `essentiallySmall_homologicalComplex`: complexes over an essentially small category, indexed by
  a small type, form an essentially small category (every complex is isomorphic to one whose
  components are the chosen representatives of their isomorphism classes).
* `FormCategory.small_GW0`, `small_W0`: over an essentially small category the groups `GW₀` and
  `W₀` are small, since every symmetric space is isometric (relation (2) along an isomorphism) to
  one on a chosen representative.
* Hence `gw0ShiftedPresheafSmall j`, `wShiftedPresheafSmall j` in `AddCommGrpCat.{u}`, their
  Nisnevich sheaves on the smooth `S`-schemes, and `gwSheafNonpos S j n` for `n ≤ 0`, defined as the
  sheaf of `GW^{[j]}_0` for `n = 0` and of `W^{[j - n]}` for `n < 0` (the decision of 2026-12-14;
  that this agrees with Schlichting's `GW^{[j]}_n` for `n < 0` on regular schemes with `2`
  invertible is his Proposition 6.3, not formalized).
* `GW00EqGWSm`: that `𝐆𝐖^0_0` is `GWSm k` over a perfect field of characteristic not `2`, a
  `Prop`, neither proved nor assumed.
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe w v u

/-! ## Complexes over an essentially small category -/

section Complexes

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} {c : ComplexShape ι}

/-- The complex with the components replaced along isomorphisms. -/
@[simps]
def complexTransport (E : HomologicalComplex C c) (Y : ι → C) (e : ∀ i, E.X i ≅ Y i) :
    HomologicalComplex C c where
  X := Y
  d i j := (e i).inv ≫ E.d i j ≫ (e j).hom
  shape i j h := by simp [E.shape i j h]
  d_comp_d' i j k _ _ := by simp

/-- A complex is isomorphic to its transport. -/
def complexTransportIso (E : HomologicalComplex C c) (Y : ι → C) (e : ∀ i, E.X i ≅ Y i) :
    E ≅ complexTransport E Y e :=
  HomologicalComplex.Hom.isoOfComponents e (fun i _ _ ↦ (e i).hom_inv_id_assoc _)

/-- The data of a complex on chosen representatives. -/
def RepComplexData (C : Type u) [Category.{v} C] [HasZeroMorphisms C] (c : ComplexShape ι) :=
  {k : Σ f : ι → Skeleton C, ∀ i j, (fromSkeleton C).obj (f i) ⟶ (fromSkeleton C).obj (f j) //
    (∀ i j, ¬ c.Rel i j → k.2 i j = 0) ∧ ∀ i j l, c.Rel i j → c.Rel j l → k.2 i j ≫ k.2 j l = 0}

/-- The complex of such data. -/
noncomputable def RepComplexData.complex (k : RepComplexData C c) : HomologicalComplex C c where
  X i := (fromSkeleton C).obj (k.1.1 i)
  d := k.1.2
  shape := k.2.1
  d_comp_d' := k.2.2

/-- **Complexes over an essentially small category form an essentially small category.** -/
theorem essentiallySmall_homologicalComplex [Small.{w} ι] [EssentiallySmall.{w} C] :
    EssentiallySmall.{w} (HomologicalComplex C c) := by
  refine (essentiallySmall_iff _).2 ⟨?_, inferInstance⟩
  have : Small.{w} (RepComplexData C c) := by
    unfold RepComplexData
    infer_instance
  refine small_of_surjective (f := fun k : RepComplexData C c ↦ toSkeleton k.complex) ?_
  intro E
  obtain ⟨E, rfl⟩ : ∃ E', toSkeleton E' = E := ⟨_, toSkeleton_fromSkeleton_obj E⟩
  let e : ∀ i, E.X i ≅ (fromSkeleton C).obj (toSkeleton (E.X i)) :=
    fun i ↦ (fromSkeletonToSkeletonIso (E.X i)).symm
  let T := complexTransport E _ e
  refine ⟨⟨⟨fun i ↦ toSkeleton (E.X i), T.d⟩, T.shape, fun i j l _ _ ↦ T.d_comp_d i j l⟩, ?_⟩
  exact toSkeleton_eq_toSkeleton_iff.2 ⟨(complexTransportIso E _ e).symm⟩

end Complexes

/-! ## Smallness of `GW₀` and `W₀` -/

/-- A quotient of a free abelian group is `w`-small if a `w`-small family hits the class of every
generator. -/
theorem small_quotient_freeAddCommGroup {S : Type*} (N : AddSubgroup (FreeAddCommGroup S))
    {T : Type*} [Small.{w} T] (g : T → FreeAddCommGroup S ⧸ N)
    (h : ∀ s, ∃ t, g t = QuotientAddGroup.mk (FreeAddCommGroup.of s)) :
    Small.{w} (FreeAddCommGroup S ⧸ N) := by
  let φ : FreeAddCommGroup (Shrink.{w} T) →+ FreeAddCommGroup S ⧸ N :=
    FreeAddCommGroup.lift (g ∘ (equivShrink T).symm)
  refine small_of_surjective (f := φ) fun x ↦ ?_
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change QuotientAddGroup.mk y ∈ φ.range
  induction y using FreeAddCommGroup.induction_on with
  | zero => exact zero_mem _
  | of s =>
    obtain ⟨t, ht⟩ := h s
    exact ⟨FreeAddCommGroup.of (equivShrink T t), by simp [φ, ht]⟩
  | neg s hs => simpa using neg_mem hs
  | add a b ha hb => simpa using add_mem ha hb

namespace FormCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  (𝓔 : FormCategory C) [𝓔.w.RespectsIso] [𝓔.w.ContainsIdentities]
  [𝓔.obj.IsClosedUnderIsomorphisms] [EssentiallySmall.{w} C]

/-- The forms on the chosen representatives of the isomorphism classes. -/
abbrev RepForm : Type _ :=
  Σ z : Skeleton C, (fromSkeleton C).obj z ⟶ 𝓔.duality.D.obj (op ((fromSkeleton C).obj z))

/-- The class of a form on a representative, or `0` if it is not a symmetric space. -/
noncomputable def repClass (N : AddSubgroup (FreeAddCommGroup 𝓔.SymmetricSpace)) (t : 𝓔.RepForm) :
    FreeAddCommGroup 𝓔.SymmetricSpace ⧸ N := by
  classical
  exact if h : 𝓔.IsSymmetricSpace ⟨_, t.2⟩ then
    QuotientAddGroup.mk (FreeAddCommGroup.of ⟨⟨_, t.2⟩, h⟩) else 0

omit [EssentiallySmall.{w} C] in
/-- Every symmetric space has the class of one on a representative, as soon as the relations (2)
along isomorphisms are among the relations. -/
theorem exists_repClass (N : AddSubgroup (FreeAddCommGroup 𝓔.SymmetricSpace))
    (hN : 𝓔.relations₁₂ ⊆ N) (p : 𝓔.SymmetricSpace) :
    ∃ t, 𝓔.repClass N t = QuotientAddGroup.mk (FreeAddCommGroup.of p) := by
  classical
  let q := 𝓔.restrictIso p (fromSkeletonToSkeletonIso p.1.1)
  refine ⟨⟨toSkeleton p.1.1, q.1.2⟩, ?_⟩
  have hq : 𝓔.IsSymmetricSpace ⟨(fromSkeleton C).obj (toSkeleton p.1.1), q.1.2⟩ := q.2
  rw [repClass, dite_eq_left hq]
  exact ((QuotientAddGroup.eq_iff_sub_mem).2 (hN (𝓔.restrictIso_mem p _))).symm

/-- **`GW₀` of an essentially small category is small.** -/
theorem small_GW0 : Small.{w} 𝓔.GW0 :=
  small_quotient_freeAddCommGroup _ (𝓔.repClass _) (𝓔.exists_repClass _
    (fun _ h ↦ AddSubgroup.subset_closure (Or.inl h)))

/-- **`W₀` of an essentially small category is small.** -/
theorem small_W0 : Small.{w} 𝓔.W0 :=
  small_quotient_freeAddCommGroup _ (𝓔.repClass _) (𝓔.exists_repClass _
    (fun _ h ↦ AddSubgroup.subset_closure (Or.inl h)))

end FormCategory

/-! ## The presheaves in `AddCommGrpCat.{u}` and the Nisnevich sheaves -/

section Sheaves

open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

-- As in `SmoothNisnevich.lean`: needed for the category instance of `SmSite S`.

instance essentiallySmall_complexes (X : Scheme.{u}) :
    EssentiallySmall.{u} (CochainComplex (FiniteLocallyFreeSheaf X) ℤ) :=
  essentiallySmall_homologicalComplex

instance small_GW0Shifted (X : Scheme.{u}) (j : ℤ) : Small.{u} (GW0Shifted X j) :=
  (sPerf X j).small_GW0

instance small_WShifted (X : Scheme.{u}) (j : ℤ) : Small.{u} (WShifted X j) :=
  (sPerf X j).small_W0

/-- A presheaf of abelian groups one universe up whose groups are small, in the universe `u`. -/
noncomputable def shrinkPresheaf {D : Type*} [Category D] (P : D ⥤ AddCommGrpCat.{u + 1})
    [∀ X, Small.{u} (P.obj X)] : D ⥤ AddCommGrpCat.{u} where
  obj X := AddCommGrpCat.of (Shrink.{u} (P.obj X))
  map f := AddCommGrpCat.ofHom
    ((Shrink.addEquiv.symm.toAddMonoidHom.comp (P.map f).hom).comp Shrink.addEquiv.toAddMonoidHom)
  map_id X := by
    ext x
    simp
  map_comp f g := by
    ext x
    simp

/-- The sections of `shrinkPresheaf P` are those of `P`. -/
noncomputable def shrinkPresheafObjEquiv {D : Type*} [Category D] (P : D ⥤ AddCommGrpCat.{u + 1})
    [∀ X, Small.{u} (P.obj X)] (X : D) : (shrinkPresheaf P).obj X ≃+ P.obj X :=
  Shrink.addEquiv

instance (j : ℤ) (X : Scheme.{u}ᵒᵖ) : Small.{u} ((gw0ShiftedPresheaf j).obj X) :=
  small_GW0Shifted X.unop j

instance (j : ℤ) (X : Scheme.{u}ᵒᵖ) : Small.{u} ((wShiftedPresheaf j).obj X) :=
  small_WShifted X.unop j

/-- **`X ↦ GW^{[j]}_0(X)`** as a presheaf in `AddCommGrpCat.{u}`. -/
noncomputable def gw0ShiftedPresheafSmall (j : ℤ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  shrinkPresheaf (gw0ShiftedPresheaf j)

/-- **`X ↦ W^{[j]}(X)`** as a presheaf in `AddCommGrpCat.{u}`. -/
noncomputable def wShiftedPresheafSmall (j : ℤ) : Scheme.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  shrinkPresheaf (wShiftedPresheaf j)

/-- **The sheaf `𝐆𝐖^{[j]}_0`**: the Nisnevich sheaf on the smooth `S`-schemes associated to
`X ↦ GW^{[j]}_0(X)`. -/
noncomputable def gw0ShiftedSheaf (S : Scheme.{u}) (j : ℤ) : AbSheafOn S :=
  (presheafToSheaf (smNisnevichTopology S) AddCommGrpCat.{u}).obj
    ((SmSite.toScheme S).op ⋙ gw0ShiftedPresheafSmall j)

/-- **The sheaf `𝐖^{[j]}`**: the Nisnevich sheaf on the smooth `S`-schemes associated to
`X ↦ W^{[j]}(X)`. -/
noncomputable def wShiftedSheaf (S : Scheme.{u}) (j : ℤ) : AbSheafOn S :=
  (presheafToSheaf (smNisnevichTopology S) AddCommGrpCat.{u}).obj
    ((SmSite.toScheme S).op ⋙ wShiftedPresheafSmall j)

/-- **`𝐆𝐖^j_n` for `n ≤ 0`**: the sheaf of `GW^{[j]}_0` for `n = 0`, of `W^{[j - n]}` for
`n < 0`. For `n < 0` this is a definition, not Schlichting's negative hermitian K-theory; the two
agree on regular schemes with `2` invertible by his Proposition 6.3 (arXiv:1209.0848v3), which is
not formalized here. For `n > 0` the value is not meaningful (it is the sheaf for `n = 0`); the
higher groups are not defined yet. -/
noncomputable def gwSheafNonpos (S : Scheme.{u}) (j n : ℤ) : AbSheafOn S :=
  if n < 0 then wShiftedSheaf S (j - n) else gw0ShiftedSheaf S j

theorem gwSheafNonpos_zero (S : Scheme.{u}) (j : ℤ) :
    gwSheafNonpos S j 0 = gw0ShiftedSheaf S j := by
  simp [gwSheafNonpos]

theorem gwSheafNonpos_of_neg (S : Scheme.{u}) (j : ℤ) {n : ℤ} (hn : n < 0) :
    gwSheafNonpos S j n = wShiftedSheaf S (j - n) := by
  simp [gwSheafNonpos, hn]

/-- **The test of the definition, as a statement** (neither proved nor assumed): over a perfect
field `k` of characteristic not `2`, the sheaf `𝐆𝐖^0_0` of the Grothendieck–Witt groups of symmetric
bounded complexes of vector bundles is the sheaf `GWSm k` (`K^{MW}_0`, Morel). -/
def GW00EqGWSm : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k], ringChar k ≠ 2 →
    Nonempty (gw0ShiftedSheaf (Spec (CommRingCat.of k)) 0 ≅ GWSm k)

end Sheaves

end AtlasOfSpheres
