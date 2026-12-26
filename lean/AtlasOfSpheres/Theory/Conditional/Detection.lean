import AtlasOfSpheres.Theory.Conditional.PageOrders
import TauCeti.Algebra.Homology.SpectralSequence.Convergence.Hom

/-!
# Detection, and maps of converging spectral sequences

"The class $`a` detects the element $`y`" for a converging spectral sequence of abelian groups in
TauCeti's sense (`TauCeti.WeaklyConvergingSpectralSequence`), and how a map acts on it.

* `Detects`: $`a \in E_2` is a permanent cycle, $`y` lies in $`F^s`, and the class of $`a` in
  $`E_\infty` is the class of $`y` in $`F^s/F^{s+1}`.
* `Detects.map`: *naturality*. If $`a` detects $`y`, then $`f_*(a)` detects $`f(y)`.
* `Detects.mem_next_iff`: if $`a` detects $`y`, then $`y` lies in $`F^{s+1}` if and only if $`a` is
  hit, that is, lies in $`B_\infty`.
* `mem_boundaries_iff`: a class lies in $`B_\infty` if and only if it lies in $`B_r` for some
  $`r`.
* `Detects.map_ne_zero`: if $`a` detects $`y` and $`f_*(a)` is not hit, then $`f(y) \neq 0`.

The class $`0` detects exactly the elements of $`F^{s+1}`; with this convention naturality needs no
condition, and all conditions are in "not hit".

## Generality

Any shape of pages, any first page, any set of degrees; the values are abelian groups, because the
statements are about elements. That the Adams spectral sequence of a map of spectra is such a map is
not proved here; it is a hypothesis wherever it is used.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory Limits Opposite TauCeti

/-- The inclusion of one subobject in another, on elements. -/
lemma ofLE_arrow_apply {G : AddCommGrpCat.{0}} {S T : Subobject G} (h : S ≤ T)
    (x : (S : AddCommGrpCat.{0})) : T.arrow (Subobject.ofLE S T h x) = S.arrow x := by
  rw [← ConcreteCategory.comp_apply, Subobject.ofLE_arrow]

variable {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ} {A : BidegreeAssignment c r₀} {I : Set ℤ}

/-- The subgroup of a subobject of an abelian group. -/
def carrier {G : AddCommGrpCat.{0}} (S : Subobject G) : AddSubgroup G := S.arrow.hom.range

lemma mem_carrier {G : AddCommGrpCat.{0}} {S : Subobject G} {a : G} :
    a ∈ carrier S ↔ ∃ x, S.arrow x = a := Iff.rfl

lemma carrier_mono {G : AddCommGrpCat.{0}} {S T : Subobject G} (h : S ≤ T) :
    carrier S ≤ carrier T := by
  rintro _ ⟨x, rfl⟩
  exact ⟨Subobject.ofLE S T h x, ofLE_arrow_apply h x⟩

/-- In a subquotient $`Z/B`, an element of $`Z` has class $`0` if and only if it lies in $`B`. -/
lemma π_eq_zero_iff {G Q : AddCommGrpCat.{0}} (P : SubquotientPresentation G Q)
    (z : (P.Z : AddCommGrpCat.{0})) : P.π z = 0 ↔ P.Z.arrow z ∈ carrier P.B := by
  constructor
  · intro h
    let S : ShortComplex AddCommGrpCat.{0} := ShortComplex.mk _ _
      (cokernel.condition (Subobject.ofLE P.B P.Z P.le))
    have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _)
    have h0 : S.g z = 0 := by
      refine (AddCommGrpCat.mono_iff_injective P.iso.hom).1 inferInstance ?_
      rw [map_zero]
      exact (ConcreteCategory.congr_hom P.cokernel_π_iso_hom z).trans h
    obtain ⟨b, hb⟩ := (ShortComplex.ab_exact_iff S).1 hS z h0
    exact ⟨b, (ofLE_arrow_apply P.le b).symm.trans (congrArg _ hb)⟩
  · rintro ⟨b, hb⟩
    have hz : Subobject.ofLE P.B P.Z P.le b = z :=
      (AddCommGrpCat.mono_iff_injective P.Z.arrow).1 inferInstance
        ((ofLE_arrow_apply P.le b).trans hb)
    rw [← hz]
    exact ConcreteCategory.congr_hom P.ofLE_π b

/-- The permanent cycles $`Z_\infty`, as a subgroup of the first page. -/
def permanentCycles (E : SpectralSequence AddCommGrpCat.{0} c r₀) (x : κ) :
    AddSubgroup ((E.page r₀).X x) := carrier (E.infiniteCycles x)

/-- The classes that are hit, $`B_\infty`, as a subgroup of the first page. -/
def boundaries (E : SpectralSequence AddCommGrpCat.{0} c r₀) (x : κ) :
    AddSubgroup ((E.page r₀).X x) := carrier (E.infiniteBoundaries x)

/-- The classes that are zero on the page $`r`: hit by a differential $`d_t` with $`t < r`. -/
def boundariesAt (E : SpectralSequence AddCommGrpCat.{0} c r₀) (x : κ) (r : ℤ) (hr : r₀ ≤ r) :
    AddSubgroup ((E.page r₀).X x) := carrier (E.boundariesSubobject x r hr)

/-- *A class is hit if and only if it is hit by some page.* -/
theorem mem_boundaries_iff (E : SpectralSequence AddCommGrpCat.{0} c r₀) {x : κ}
    {a : (E.page r₀ le_rfl).X x} :
    a ∈ boundaries E x ↔ ∃ (r : ℤ) (hr : r₀ ≤ r), a ∈ boundariesAt E x r hr := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr, h⟩ ↦
    carrier_mono (SpectralSequence.boundariesSubobject_le_infiniteBoundaries E x r hr) h⟩
  -- the union of the `B_r` is a subgroup, and an upper bound
  have hle : ∀ (r t : ℤ) (hr : r₀ ≤ r) (ht : r ≤ t),
      boundariesAt E x r hr ≤ boundariesAt E x t (hr.trans ht) :=
    fun r t hr ht ↦ carrier_mono (SpectralSequence.boundariesSubobject_mono E x hr ht)
  have hd : Directed (· ≤ ·) fun r : {r : ℤ // r₀ ≤ r} ↦ boundariesAt E x r.1 r.2 :=
    fun r t ↦ ⟨⟨max r.1 t.1, r.2.trans (le_max_left _ _)⟩,
      hle _ _ r.2 (le_max_left _ _), hle _ _ t.2 (le_max_right _ _)⟩
  let U : AddSubgroup ((E.page r₀).X x) := ⨆ r : {r : ℤ // r₀ ≤ r}, boundariesAt E x r.1 r.2
  let u : AddCommGrpCat.of U ⟶ (E.page r₀).X x := AddCommGrpCat.ofHom U.subtype
  have : Mono u := (AddCommGrpCat.mono_iff_injective _).2 Subtype.val_injective
  have hU : E.infiniteBoundaries x ≤ Subobject.mk u :=
    (E.infiniteBoundaries_le_iff x).2 fun r hr ↦
      Subobject.le_mk_of_comm (AddCommGrpCat.ofHom
        ((E.boundariesSubobject x r hr).arrow.hom.codRestrict U fun y ↦
          le_iSup (fun r : {r : ℤ // r₀ ≤ r} ↦ boundariesAt E x r.1 r.2) ⟨r, hr⟩ ⟨y, rfl⟩))
        (by ext; rfl)
  obtain ⟨y, hy⟩ := carrier_mono hU h
  have hm : a ∈ U := by
    rw [← hy, ← Subobject.underlyingIso_hom_comp_eq_mk, ConcreteCategory.comp_apply]
    exact Subtype.prop _
  have : Nonempty {r : ℤ // r₀ ≤ r} := ⟨⟨r₀, le_rfl⟩⟩
  obtain ⟨r, hr⟩ := (AddSubgroup.mem_iSup_of_directed hd).1 hm
  exact ⟨r.1, r.2, hr⟩

namespace WeaklyConverging

variable (X Y : WeaklyConvergingSpectralSequence AddCommGrpCat.{0} A I)

/-- The abutment in the total degree of a position. -/
abbrev Abutment (x : κ) : Type := (X.H (A.deg x)).X

/-- The step $`F^s` of the abutment, as a subgroup. -/
def step (n s : ℤ) : AddSubgroup (X.H n).X := ((X.H n).stepι (op s)).hom.range

variable {X Y}

lemma step_antitone (n : ℤ) : Antitone (step X n) := by
  rintro s t h _ ⟨y, rfl⟩
  refine ⟨(X.H n).stepMap (homOfLE h).op y, ?_⟩
  exact ConcreteCategory.congr_hom ((X.H n).stepMap_stepι (homOfLE h).op) y

/-- The projection $`F^s \to F^s/F^{s+1}`. -/
def toGr (F : FilteredObject AddCommGrpCat.{0} ℤᵒᵖ) (s : ℤ) :
    F.filtration.obj (op s) ⟶ (FilteredObject.gr s).obj F :=
  ((FilteredObject.grShortComplex s).obj F).g

lemma toGr_surjective (F : FilteredObject AddCommGrpCat.{0} ℤᵒᵖ) (s : ℤ) :
    Function.Surjective (toGr F s) :=
  (AddCommGrpCat.epi_iff_surjective _).1 (F.shortExact_grShortComplex s).epi_g

lemma toGr_naturality {F F' : FilteredObject AddCommGrpCat.{0} ℤᵒᵖ} (h : F ⟶ F') (s : ℤ) :
    toGr F s ≫ (FilteredObject.gr s).map h = h.natTrans.app (op s) ≫ toGr F' s :=
  ((FilteredObject.grShortComplex s).map h).comm₂₃.symm

lemma stepι_injective (F : FilteredObject AddCommGrpCat.{0} ℤᵒᵖ) (s : ℤ) :
    Function.Injective (F.stepι (op s)) :=
  (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- An element of $`F^s` has class $`0` if and only if it lies in $`F^{s+1}`. -/
lemma toGr_eq_zero_iff (F : FilteredObject AddCommGrpCat.{0} ℤᵒᵖ) (s : ℤ)
    (w : F.filtration.obj (op s)) :
    toGr F s w = 0 ↔ F.stepι (op s) w ∈ (F.stepι (op (s + 1))).hom.range := by
  have he := (ShortComplex.ab_exact_iff _).1 (F.shortExact_grShortComplex s).exact
  have hc : ∀ v : F.filtration.obj (op (s + 1)),
      F.stepι (op s) (F.stepMap (homOfLE (Int.le_add_one le_rfl)).op v) = F.stepι _ v :=
    fun v ↦ ConcreteCategory.congr_hom (F.stepMap_stepι _) v
  constructor
  · intro h
    obtain ⟨v, hv⟩ := he w h
    exact ⟨v, (hc v).symm.trans (congrArg _ hv)⟩
  · rintro ⟨v, hv⟩
    obtain rfl := stepι_injective F s ((hc v).trans hv)
    exact ConcreteCategory.congr_hom ((FilteredObject.grShortComplex s).obj F).zero v

variable {x : κ}

/-- The class of a permanent cycle in the graded piece of the abutment. -/
def symbol (X : WeaklyConvergingSpectralSequence AddCommGrpCat.{0} A I) (x : κ)
    (hx : A.deg x ∈ I) :
    (((X.E.limitPagePresentation x).Z : AddCommGrpCat.{0})) ⟶
      (FilteredObject.gr (A.fil x)).obj (X.H (A.deg x)) :=
  (X.E.limitPagePresentation x).π ≫ (X.V.comparison x hx).hom

/-- *"The class $`a` detects the element $`y`"*: $`a` is a permanent cycle in the filtration $`s`,
$`y` lies in $`F^s`, and they have the same class in $`E_\infty = F^s/F^{s+1}`. -/
def Detects (hx : A.deg x ∈ I) (a : (X.E.page r₀).X x) (y : Abutment X x) : Prop :=
  ∃ (z : ((X.E.limitPagePresentation x).Z : AddCommGrpCat.{0}))
    (w : (X.H (A.deg x)).filtration.obj (op (A.fil x))),
    (X.E.limitPagePresentation x).Z.arrow z = a ∧ (X.H (A.deg x)).stepι _ w = y ∧
      symbol X x hx z = toGr _ _ w

namespace Detects

variable {hx : A.deg x ∈ I} {a b : (X.E.page r₀).X x} {y y' : Abutment X x}

/-- Sums detect sums. -/
lemma add (h : Detects hx a y) (h' : Detects hx b y') : Detects hx (a + b) (y + y') := by
  obtain ⟨z, w, rfl, rfl, h⟩ := h
  obtain ⟨z', w', rfl, rfl, h'⟩ := h'
  exact ⟨z + z', w + w', map_add _ _ _, map_add _ _ _, by rw [map_add, map_add, h, h']⟩

/-- Differences detect differences. -/
lemma sub (h : Detects hx a y) (h' : Detects hx b y') : Detects hx (a - b) (y - y') := by
  obtain ⟨z, w, rfl, rfl, h⟩ := h
  obtain ⟨z', w', rfl, rfl, h'⟩ := h'
  exact ⟨z - z', w - w', map_sub _ _ _, map_sub _ _ _, by rw [map_sub, map_sub, h, h']⟩

/-- A detected element lies in the step of the filtration. -/
lemma mem_step (h : Detects hx a y) : y ∈ step X (A.deg x) (A.fil x) := by
  obtain ⟨-, w, -, rfl, -⟩ := h
  exact ⟨w, rfl⟩

/-- *Every permanent cycle detects an element.* -/
lemma exists_of_mem (hx : A.deg x ∈ I) (ha : a ∈ permanentCycles X.E x) :
    ∃ y, Detects hx a y := by
  obtain ⟨z, rfl⟩ : ∃ z, (X.E.limitPagePresentation x).Z.arrow z = a := by
    rw [X.E.limitPagePresentation_Z x]; exact ha
  obtain ⟨w, hw⟩ := toGr_surjective _ _ (symbol X x hx z)
  exact ⟨_, z, w, rfl, rfl, hw.symm⟩

/-- Every element of the step is detected by some class. -/
lemma exists_of_mem_step (hx : A.deg x ∈ I) (hy : y ∈ step X (A.deg x) (A.fil x)) :
    ∃ a, Detects hx a y := by
  obtain ⟨w, rfl⟩ := hy
  have h : Epi (symbol X x hx) := epi_comp _ _
  obtain ⟨z, hz⟩ := (AddCommGrpCat.epi_iff_surjective _).1 h (toGr _ _ w)
  exact ⟨_, z, w, rfl, rfl, hz⟩

/-- The class $`0` detects the elements of the next step. -/
lemma zero_of_mem_next (hx : A.deg x ∈ I) (hy : y ∈ step X (A.deg x) (A.fil x + 1)) :
    Detects hx 0 y := by
  obtain ⟨w, rfl⟩ := step_antitone _ (Int.le_add_one le_rfl) hy
  exact ⟨0, w, map_zero _, rfl, (map_zero _).trans ((toGr_eq_zero_iff _ _ w).2 hy).symm⟩

/-- *Naturality*: if $`a` detects $`y`, then $`f_*(a)` detects $`f(y)`. -/
theorem map (h : Detects hx a y) (φ : X ⟶ Y) :
    Detects (X := Y) hx ((φ.f.hom r₀).f x a) ((φ.h (A.deg x)).hom y) := by
  obtain ⟨z, w, rfl, rfl, h⟩ := h
  refine ⟨(X.E.limitPagePresentation x).liftZ (Y.E.limitPagePresentation x) ((φ.f.hom r₀).f x)
    (by simpa only [SpectralSequence.limitPagePresentation_Z] using
      φ.f.exists_infiniteCycles_le x) z, (φ.h (A.deg x)).natTrans.app _ w, ?_, ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, SubquotientPresentation.liftZ_arrow,
      ConcreteCategory.comp_apply]
  · rw [← ConcreteCategory.comp_apply, FilteredObject.Hom.natTrans_app_stepι,
      ConcreteCategory.comp_apply]
  · have h1 := φ.comm x hx
    have h3 : (X.E.limitPagePresentation x).liftZ (Y.E.limitPagePresentation x)
        ((φ.f.hom r₀).f x) (by simpa only [SpectralSequence.limitPagePresentation_Z] using
          φ.f.exists_infiniteCycles_le x) ≫ symbol Y x hx =
        symbol X x hx ≫ (FilteredObject.gr (A.fil x)).map (φ.h (A.deg x)) := by
      rw [symbol, symbol, ← SpectralSequence.π_limitPageMap_assoc, Category.assoc]
      exact congrArg _ h1
    exact (ConcreteCategory.congr_hom h3 z).trans ((congrArg _ h).trans
      (ConcreteCategory.congr_hom (toGr_naturality (φ.h (A.deg x)) (A.fil x)) w))

/-- *Hit or not*: if $`a` detects $`y`, then $`y` lies in the next step of the filtration if and
only if $`a` is hit. -/
theorem mem_next_iff (h : Detects hx a y) :
    y ∈ step X (A.deg x) (A.fil x + 1) ↔ a ∈ boundaries X.E x := by
  obtain ⟨z, w, rfl, rfl, h⟩ := h
  change _ ∈ ((X.H (A.deg x)).stepι _).hom.range ↔ _
  have hi : Function.Injective (X.V.comparison x hx).hom :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  rw [← toGr_eq_zero_iff, ← h, symbol, ConcreteCategory.comp_apply, map_eq_zero_iff _ hi,
    boundaries, ← X.E.limitPagePresentation_B x]
  exact (π_eq_zero_iff _ z).trans Iff.rfl

/-- *A class that is not hit detects no element of higher filtration*, in particular not zero. -/
theorem ne_zero (h : Detects hx a y) (ha : a ∉ boundaries X.E x) : y ≠ 0 := fun h0 ↦
  ha (h.mem_next_iff.1 (h0 ▸ zero_mem _))

/-- *The rule for a row of jump 0.* If $`a` detects $`y` and $`f_*(a)` is not hit, then
$`f(y) \neq 0`. -/
theorem map_ne_zero (h : Detects hx a y) (φ : X ⟶ Y)
    (ha : (φ.f.hom r₀).f x a ∉ boundaries Y.E x) : (φ.h (A.deg x)).hom y ≠ 0 :=
  (h.map φ).ne_zero ha

end Detects

end WeaklyConverging

end AtlasOfSpheres.Conditional
