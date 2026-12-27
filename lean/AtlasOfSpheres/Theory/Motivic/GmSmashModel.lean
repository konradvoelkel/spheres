import AtlasOfSpheres.Theory.Motivic.OneLocus
import AtlasOfSpheres.Theory.Motivic.GmLaurent
import AtlasOfSpheres.Theory.Motivic.GmProduct

/-!
# The local model `Q_q` of `𝔾ₘ^{∧q}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

`𝔾ₘ^{∧q}` (`gmSmashPow`) is a presheaf, not a Nisnevich sheaf: over `U` its vertices are the
`q`-tuples of units of `U` none of which is `1` on all of `U`, and the base point
(`GmSmash.lean`); a tuple whose entries are `1` on different components of `U` is not the base
point, though its restrictions to the components are. The local model `Q_q` takes the tuples
component by component (V4, step 1; the route is in `research/lean-plan.md` §3.6):

over a smooth `k`-scheme `V` of finite type, a section is represented by a *clopen part `live` of
`V` and a `q`-tuple of units of `V` none of which is locally `1` on `live`* (`GmSmashRep`); two
represent the same section when their live parts agree and their entries agree near the live part
(`GmSmashRep.Rel`). On a smooth scheme the components are open, and "locally `1`" is the same as
"`1` on the component" (`OneLocus.lean`), so this is the product over the components of `V` of
`𝔾ₘ(C)^{∧q}`; the clopen part says on which components the section is not the base point, and no
gluing of units is needed. Pulling back along `f : W ⟶ V` pulls back the live part and the entries,
and removes from the live part the places where some entry has become locally `1`
(`GmSmashRep.pull`; the locus is clopen on `W` because `W` is smooth).

* `gmSmashModel k q`: the presheaf of sets on `SmFt/k`, with base point `gmSmashModel.point` (the
  empty live part), kept by every pull-back (`gmSmashModel.map_point`).
* `gmSmashModel.ofUnits t`: the section of a tuple of units, live where no entry is locally `1`. It
  is the base point when an entry is `1` (`ofUnits_eq_point_of_eq_one`), and it commutes with
  pulling back (`ofUnits_naturality`). This is the map from the vertices of `𝔾ₘ^{∧q}`.

## Not here

That `gmSmashModel` is a Nisnevich sheaf and that the map from `𝔾ₘ^{∧q}` is a local isomorphism
(step 1, second half); its `𝔸¹`-invariance (step 2); the comparison of homotopy sheaves (step 3).
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite

noncomputable section

namespace AtlasOfSpheres

/-! ### The locus of a unit -/

section Units

variable {X Y : Scheme.{u}}

/-- The locus where a unit is locally `1`. -/
abbrev unitLocus (a : Γ(X, ⊤)ˣ) : Set X := oneLocus (a : Γ(X, ⊤))

/-- Where `a * b⁻¹` is `1`, the germs of `a` and `b` agree. -/
lemma germ_unit_eq_of_mem_unitLocus {a b : Γ(X, ⊤)ˣ} {x : X} (h : x ∈ unitLocus (a * b⁻¹)) :
    X.presheaf.germ ⊤ x trivial (a : Γ(X, ⊤)) = X.presheaf.germ ⊤ x trivial (b : Γ(X, ⊤)) := by
  let φ := X.presheaf.germ ⊤ x trivial
  have h' : φ (a : Γ(X, ⊤)) * φ ((b⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) = 1 := by
    rw [← map_mul]
    exact h
  have hb : φ ((b⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) * φ (b : Γ(X, ⊤)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  calc φ (a : Γ(X, ⊤)) = φ a * (φ ((b⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) * φ b) := by rw [hb, mul_one]
    _ = φ b := by rw [← mul_assoc, h', one_mul]

/-- Near a point where `a * b⁻¹` is locally `1`, `a` is locally `1` exactly when `b` is. -/
lemma mem_unitLocus_iff_of_mem {a b : Γ(X, ⊤)ˣ} {x : X} (h : x ∈ unitLocus (a * b⁻¹)) :
    x ∈ unitLocus a ↔ x ∈ unitLocus b := by
  simp only [mem_oneLocus, germ_unit_eq_of_mem_unitLocus h]

/-- The unit `1` is `1` everywhere. -/
lemma unitLocus_one : unitLocus (1 : Γ(X, ⊤)ˣ) = Set.univ := oneLocus_one

/-- A unit and its inverse are `1` at the same points. -/
lemma unitLocus_inv (a : Γ(X, ⊤)ˣ) : unitLocus a⁻¹ = unitLocus a := by
  ext x
  have h : X.presheaf.germ ⊤ x trivial ((a⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) *
      X.presheaf.germ ⊤ x trivial (a : Γ(X, ⊤)) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  simp only [mem_oneLocus]
  constructor
  · intro h₁
    rwa [h₁, one_mul] at h
  · intro h₁
    rwa [h₁, mul_one] at h

/-- Where `a` and `b` are `1`, their product is `1`. -/
lemma unitLocus_mul_subset (a b : Γ(X, ⊤)ˣ) : unitLocus a ∩ unitLocus b ⊆ unitLocus (a * b) := by
  change oneLocus (a : Γ(X, ⊤)) ∩ oneLocus (b : Γ(X, ⊤)) ⊆ oneLocus ((a * b : Γ(X, ⊤)ˣ) : Γ(X, ⊤))
  rw [Units.val_mul]
  exact oneLocus_inter_subset_mul _ _

/-- Where `a` is `1`, its pullback is `1`. -/
lemma preimage_unitLocus_subset (f : Y ⟶ X) (a : Γ(X, ⊤)ˣ) :
    f ⁻¹' unitLocus a ⊆ unitLocus (unitsMap f a) :=
  preimage_oneLocus_subset f a

end Units

/-! ### Representatives -/

variable (k : Type u) [Field k]

/-- The base `Spec k`. -/
local notation "𝒮" => Spec (CommRingCat.of k)

/-- On a smooth scheme over a field, the points where a unit is `1` form an open and closed set. -/
lemma isClopen_unitLocus (V : SmFtSite 𝒮) (a : Γ(V.scheme, ⊤)ˣ) : IsClopen (unitLocus a) :=
  isClopen_oneLocus_of_smooth k V.str _

/-- *A representative of a section of `Q_q` over `V`*: a clopen part `live` of `V` and a `q`-tuple
of units of `V` none of which is locally `1` on `live`. -/
@[ext]
structure GmSmashRep (q : ℕ) (V : SmFtSite 𝒮) where
  /-- Where the section is not the base point: a union of components. -/
  live : Set V.scheme
  isClopen_live : IsClopen live
  /-- The entries. Only their germs on `live` matter. -/
  entry : Fin q → Γ(V.scheme, ⊤)ˣ
  disjoint : ∀ i, Disjoint live (unitLocus (entry i))

variable {k} {q : ℕ}

namespace GmSmashRep

/-- Two representatives give the same section: the same live part, and entries that agree near
it. -/
def Rel {V : SmFtSite 𝒮} (a b : GmSmashRep k q V) : Prop :=
  a.live = b.live ∧ ∀ i, a.live ⊆ unitLocus (a.entry i * (b.entry i)⁻¹)

/-- The relation between representatives is reflexive. -/
lemma rel_refl {V : SmFtSite 𝒮} (a : GmSmashRep k q V) : Rel a a :=
  ⟨rfl, fun i ↦ by rw [mul_inv_cancel, unitLocus_one]; exact Set.subset_univ _⟩

/-- Representatives up to agreement on the live part. -/
instance setoid (V : SmFtSite 𝒮) : Setoid (GmSmashRep k q V) where
  r := Rel
  iseqv :=
    { refl := rel_refl
      symm := fun {a b} ⟨h, h'⟩ ↦ ⟨h.symm, fun i ↦ by
        rw [← h, ← unitLocus_inv, mul_inv_rev, inv_inv]
        exact h' i⟩
      trans := fun {a b c} ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩ ↦ ⟨h₁.trans h₂, fun i x hx ↦ by
        have := unitLocus_mul_subset _ _ ⟨h₁' i hx, h₂' i (h₁ ▸ hx)⟩
        rwa [mul_assoc, inv_mul_cancel_left] at this⟩ }

/-- The base point: nothing is live. -/
def point (V : SmFtSite 𝒮) : GmSmashRep k q V where
  live := ∅
  isClopen_live := isClopen_empty
  entry _ := 1
  disjoint _ := Set.empty_disjoint _

/-- *Pulling back along `f : W ⟶ V`*: pull back the live part and the entries, and remove the
places where some entry has become locally `1`. -/
def pull {V W : SmFtSite 𝒮} (f : W ⟶ V) (a : GmSmashRep k q V) : GmSmashRep k q W where
  live := f.hom.left ⁻¹' a.live \ ⋃ i, unitLocus (unitsMap f.hom.left (a.entry i))
  isClopen_live := (a.isClopen_live.preimage f.hom.left.continuous).diff
    (isClopen_iUnion_of_finite fun _ ↦ isClopen_unitLocus k W _)
  entry i := unitsMap f.hom.left (a.entry i)
  disjoint i := Set.disjoint_left.2 fun _ hx h ↦ hx.2 (Set.mem_iUnion.2 ⟨i, h⟩)

/-- The pullback of representatives respects the relation. -/
lemma pull_rel {V W : SmFtSite 𝒮} (f : W ⟶ V) {a b : GmSmashRep k q V} (h : Rel a b) :
    Rel (pull f a) (pull f b) := by
  obtain ⟨h₁, h₂⟩ := h
  have key (i : Fin q) {x : W.scheme} (hx : f.hom.left x ∈ a.live) :
      x ∈ unitLocus (unitsMap f.hom.left (a.entry i) * (unitsMap f.hom.left (b.entry i))⁻¹) := by
    rw [← map_inv, ← map_mul]
    exact preimage_unitLocus_subset _ _ (h₂ i hx)
  refine ⟨?_, fun i x hx ↦ key i hx.1⟩
  ext x
  simp only [pull, Set.mem_sdiff, Set.mem_preimage, Set.mem_iUnion, not_exists, ← h₁]
  refine and_congr_right fun hx ↦ forall_congr' fun i ↦ not_congr ?_
  exact mem_unitLocus_iff_of_mem (key i hx)

/-- The pullback along the identity is the identity. -/
lemma pull_id {V : SmFtSite 𝒮} (a : GmSmashRep k q V) : pull (𝟙 V) a = a := by
  have he (i : Fin q) : unitsMap (𝟙 V.scheme) (a.entry i) = a.entry i := unitsMap_id _
  refine GmSmashRep.ext ?_ (funext he)
  ext x
  simp only [pull, Set.mem_sdiff, Set.mem_preimage, Set.mem_iUnion, not_exists]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun i hi ↦ ?_⟩⟩
  have hi : x ∈ unitLocus (unitsMap (𝟙 V.scheme) (a.entry i)) := hi
  rw [he] at hi
  exact Set.disjoint_left.1 (a.disjoint i) h hi

/-- The pullback along a composition is the composition of the pullbacks. -/
lemma pull_comp {U V W : SmFtSite 𝒮} (g : U ⟶ W) (f : W ⟶ V) (a : GmSmashRep k q V) :
    pull (g ≫ f) a = pull g (pull f a) := by
  have he (i : Fin q) : unitsMap (g ≫ f).hom.left (a.entry i) =
      unitsMap g.hom.left (unitsMap f.hom.left (a.entry i)) := unitsMap_comp _ _ _
  refine GmSmashRep.ext ?_ (funext he)
  ext x
  simp only [pull, Set.mem_sdiff, Set.mem_preimage, Set.mem_iUnion, not_exists, he]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁, fun i hi ↦ h₂ i (preimage_unitLocus_subset _ _ hi)⟩, h₂⟩,
    fun ⟨⟨h₁, _⟩, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

end GmSmashRep

variable (k q) in
/-- *The local model `Q_q` of `𝔾ₘ^{∧q}`*, a presheaf of sets on smooth `k`-schemes of finite
type: the representatives up to `GmSmashRep.Rel`. -/
def gmSmashModel : (SmFtSite 𝒮)ᵒᵖ ⥤ Type u where
  obj V := Quotient (GmSmashRep.setoid (k := k) (q := q) V.unop)
  map f := TypeCat.ofHom (Quotient.map (GmSmashRep.pull f.unop)
    fun _ _ ↦ GmSmashRep.pull_rel f.unop)
  map_id V := by
    ext x
    induction x using Quotient.inductionOn
    exact congrArg Quotient.mk'' (GmSmashRep.pull_id _)
  map_comp f g := by
    ext x
    induction x using Quotient.inductionOn
    exact congrArg Quotient.mk'' (GmSmashRep.pull_comp g.unop f.unop _)

namespace gmSmashModel

/-- The base point of `Q_q` over `V`. -/
def point (V : (SmFtSite 𝒮)ᵒᵖ) : (gmSmashModel k q).obj V := ⟦GmSmashRep.point V.unop⟧

/-- *Pulling back keeps the base point.* -/
lemma map_point {V W : (SmFtSite 𝒮)ᵒᵖ} (f : V ⟶ W) :
    (gmSmashModel k q).map f (point V) = point W := by
  change ⟦GmSmashRep.pull f.unop (GmSmashRep.point V.unop)⟧ = ⟦GmSmashRep.point W.unop⟧
  refine Quotient.sound ⟨?_, fun i x hx ↦ ?_⟩
  · ext x
    simp [GmSmashRep.pull, GmSmashRep.point]
  · simp [GmSmashRep.pull, GmSmashRep.point] at hx

/-- *The section of a tuple of units*: live where no entry is locally `1`. -/
def ofUnits {V : (SmFtSite 𝒮)ᵒᵖ} (t : Fin q → Γ(V.unop.scheme, ⊤)ˣ) : (gmSmashModel k q).obj V :=
  ⟦{ live := (⋃ i, unitLocus (t i))ᶜ
     isClopen_live := (isClopen_iUnion_of_finite fun _ ↦ isClopen_unitLocus k V.unop _).compl
     entry := t
     disjoint := fun i ↦ Set.disjoint_left.2 fun _ hx h ↦ hx (Set.mem_iUnion.2 ⟨i, h⟩) }⟧

/-- *A tuple with an entry `1` gives the base point.* -/
lemma ofUnits_eq_point_of_eq_one {V : (SmFtSite 𝒮)ᵒᵖ} (t : Fin q → Γ(V.unop.scheme, ⊤)ˣ)
    {i : Fin q} (hi : t i = 1) : ofUnits t = point (k := k) (q := q) V := by
  refine Quotient.sound ⟨?_, fun j x hx ↦ ?_⟩
  · refine Set.subset_empty_iff.1 fun x hx ↦ hx (Set.mem_iUnion.2 ⟨i, ?_⟩)
    rw [hi, unitLocus_one]
    trivial
  · exact absurd (Set.mem_iUnion.2 ⟨i, by rw [hi, unitLocus_one]; trivial⟩) hx

/-- *Pulling back commutes with taking the section of a tuple.* -/
lemma ofUnits_naturality {V W : (SmFtSite 𝒮)ᵒᵖ} (f : V ⟶ W) (t : Fin q → Γ(V.unop.scheme, ⊤)ˣ) :
    (gmSmashModel k q).map f (ofUnits t) = ofUnits (fun i ↦ unitsMap f.unop.hom.left (t i)) := by
  change ⟦GmSmashRep.pull f.unop _⟧ = ⟦_⟧
  congr 1
  refine GmSmashRep.ext ?_ rfl
  ext x
  simp only [GmSmashRep.pull, Set.mem_sdiff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion,
    not_exists]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i hi ↦ h i (preimage_unitLocus_subset _ _ hi), h⟩⟩

end gmSmashModel

end AtlasOfSpheres

end
