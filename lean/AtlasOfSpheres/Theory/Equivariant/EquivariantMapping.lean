module

public import AtlasOfSpheres.Theory.Simplicial.SingularPath

/-!
# Spaces of equivariant maps

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For spaces `A` and `K` with families of self-maps indexed by the same type `H` (the actions of a
group; the group law is not used), `EqMaps α κ` is the space of the continuous maps `A ⟶ K` that
commute with them, with the compact-open topology.

* `EqMaps.isWeakHomotopyEquivalence_precomp`: an equivariant homotopy equivalence `B ⟶ A` induces a
  weak homotopy equivalence on the singular simplicial sets of the mapping spaces.
* `CylinderModel`: a space `Q` glued from `U`, `W × I` and `V` along `W × {0} ⟶ U` and
  `W × {1} ⟶ V`. `CylinderModel.exists_lift`, `CylinderModel.hom_ext`: a family of equivariant maps
  `G × Q ⟶ K`, `G` locally compact, parametrized by a locally compact space, is a pair of families
  on `G × U` and `G × V` and a homotopy between their restrictions to `G × W`.
-/

@[expose] public section

universe u

open CategoryTheory unitInterval Topology

noncomputable section

namespace AtlasOfSpheres

variable {H : Type*} {A B C K G : Type u} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [TopologicalSpace K] [TopologicalSpace G]

/-- Restriction along a homotopy `Φ : I × B ⟶ A` is jointly continuous in the map and the time, for
the compact-open topologies on all spaces. -/
lemma continuous_comp_curry (Φ : C(I × B, A)) :
    Continuous fun q : C(A, K) × I ↦ (q.1.comp Φ).curry q.2 := by
  rw [ContinuousMap.continuous_compactOpen]
  intro L hL U hU
  rw [isOpen_iff_mem_nhds]
  rintro ⟨f, t⟩ h
  have hn : IsOpen ((f.comp Φ) ⁻¹' U) := hU.preimage (f.comp Φ).continuous
  obtain ⟨u, v, hu, hv, htu, hLv, huv⟩ := generalized_tube_lemma (isCompact_singleton (x := t))
    hL hn (by rintro ⟨_, b⟩ ⟨rfl, hb⟩; exact h hb)
  obtain ⟨N, hN, hNu, hNc⟩ := local_compact_nhds (hu.mem_nhds (htu rfl))
  have hc : IsCompact (Φ '' (N ×ˢ L)) := (hNc.prod hL).image Φ.continuous
  have hf : {g : C(A, K) | Set.MapsTo g (Φ '' (N ×ˢ L)) U} ∈ 𝓝 f := by
    refine (ContinuousMap.isOpen_setOfPred_mapsTo hc hU).mem_nhds ?_
    rintro _ ⟨⟨s, b⟩, ⟨hs, hb⟩, rfl⟩
    exact huv ⟨hNu hs, hLv hb⟩
  filter_upwards [prod_mem_nhds hf hN] with q hq b hb
  exact hq.1 ⟨(q.2, b), ⟨hq.2, hb⟩, rfl⟩

/-- The continuous maps that commute with the given self-maps. -/
def EqMaps (α : H → C(A, A)) (κ : H → C(K, K)) : Type u :=
  {f : C(A, K) // ∀ h a, f (α h a) = κ h (f a)}

namespace EqMaps

variable {α : H → C(A, A)} {β : H → C(B, B)} {γ : H → C(C, C)} {κ : H → C(K, K)}

/-- The space of equivariant maps carries the compact-open topology. -/
instance : TopologicalSpace (EqMaps α κ) := inferInstanceAs (TopologicalSpace (Subtype _))

/-- An equivariant map is a function `A → K`. -/
instance : FunLike (EqMaps α κ) A K where
  coe f := f.1
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- Equivariant maps with the same values are equal. -/
@[ext] lemma ext {f g : EqMaps α κ} (h : ∀ a, f a = g a) : f = g := DFunLike.ext _ _ h

/-- The inclusion of the equivariant maps into all continuous maps is continuous. -/
lemma continuous_val : Continuous (Subtype.val : EqMaps α κ → C(A, K)) := continuous_subtypeVal

/-- An equivariant map commutes with the self-maps. -/
lemma apply_act (f : EqMaps α κ) (h : H) (a : A) : f (α h a) = κ h (f a) := f.2 h a

/-- An equivariant map is continuous. -/
@[fun_prop]
protected lemma continuous (f : EqMaps α κ) : Continuous f := f.1.continuous

/-- Restriction along an equivariant map. -/
def precomp (φ : C(B, A)) (hφ : ∀ h b, φ (β h b) = α h (φ b)) : C(EqMaps α κ, EqMaps β κ) where
  toFun f := ⟨f.1.comp φ, fun h b ↦ (congrArg f (hφ h b)).trans (f.2 h _)⟩
  continuous_toFun := Continuous.subtype_mk
    ((ContinuousMap.continuous_precomp φ).comp continuous_subtypeVal) _

/-- The restriction of `f` along `φ` takes `b` to `f (φ b)`. -/
@[simp] lemma precomp_apply (φ : C(B, A)) (hφ : ∀ h b, φ (β h b) = α h (φ b)) (f : EqMaps α κ)
    (b : B) : precomp φ hφ f b = f (φ b) := rfl

/-- An equivariant homotopy of maps `B ⟶ A` is a family of restrictions. -/
def precompHomotopy (Φ : C(I × B, A)) (hΦ : ∀ t h b, Φ (t, β h b) = α h (Φ (t, b))) :
    C(EqMaps α κ, C(I, EqMaps β κ)) where
  toFun f :=
    { toFun := fun t ↦ ⟨(f.1.comp Φ).curry t, fun h b ↦ (congrArg f (hΦ t h b)).trans (f.2 h _)⟩
      continuous_toFun := (f.1.comp Φ).curry.continuous.subtype_mk _ }
  continuous_toFun := by
    have h₂ : Continuous fun q : EqMaps α κ × I ↦ (q.1.1.comp Φ).curry q.2 :=
      (continuous_comp_curry Φ).comp (continuous_subtypeVal.prodMap continuous_id)
    exact ContinuousMap.continuous_of_continuous_uncurry _ (h₂.subtype_mk _)

/-- Along an equivariant homotopy `Φ`, the restriction of `f` at time `t` takes `b` to
`f (Φ (t, b))`. -/
@[simp] lemma precompHomotopy_apply (Φ : C(I × B, A))
    (hΦ : ∀ t h b, Φ (t, β h b) = α h (Φ (t, b))) (f : EqMaps α κ) (t : I) (b : B) :
    precompHomotopy Φ hΦ f t b = f (Φ (t, b)) := rfl

/-- The singular simplicial set of the space of equivariant maps. -/
abbrev sing (α : H → C(A, A)) (κ : H → C(K, K)) : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of (EqMaps α κ))

/-- The homotopy of the restrictions along the ends of an equivariant homotopy. -/
def homotopyPrecomp (Φ : C(I × B, A)) (hΦ : ∀ t h b, Φ (t, β h b) = α h (Φ (t, b)))
    {φ ψ : C(EqMaps α κ, EqMaps β κ)} (h₀ : ∀ f b, φ f b = f (Φ (0, b)))
    (h₁ : ∀ f b, ψ f b = f (Φ (1, b))) : φ.Homotopy ψ where
  toFun q := precompHomotopy Φ hΦ q.2 q.1
  continuous_toFun := ContinuousEval.continuous_eval.comp
    (((precompHomotopy Φ hΦ).continuous.comp continuous_snd).prodMk continuous_fst)
  map_zero_left f := ext fun b ↦ (h₀ f b).symm
  map_one_left f := ext fun b ↦ (h₁ f b).symm

/-- **An equivariant homotopy equivalence `φ : B ⟶ A` induces a weak homotopy equivalence of
mapping spaces.** -/
theorem isWeakHomotopyEquivalence_precomp (φ : C(B, A)) (hφ : ∀ h b, φ (β h b) = α h (φ b))
    (ψ : C(A, B)) (hψ : ∀ h a, ψ (α h a) = β h (ψ a))
    (Φ : C(I × B, B)) (hΦ : ∀ t h b, Φ (t, β h b) = β h (Φ (t, b)))
    (hΦ₀ : ∀ b, Φ (0, b) = ψ (φ b)) (hΦ₁ : ∀ b, Φ (1, b) = b)
    (Ψ : C(I × A, A)) (hΨ : ∀ t h a, Ψ (t, α h a) = α h (Ψ (t, a)))
    (hΨ₀ : ∀ a, Ψ (0, a) = φ (ψ a)) (hΨ₁ : ∀ a, Ψ (1, a) = a) :
    SSet.IsWeakHomotopyEquivalence
      (TopCat.toSSet.map (TopCat.ofHom (precomp φ hφ : C(EqMaps α κ, EqMaps β κ)))) := by
  let F : TopCat.of (EqMaps α κ) ⟶ TopCat.of (EqMaps β κ) := TopCat.ofHom (precomp φ hφ)
  let F' : TopCat.of (EqMaps β κ) ⟶ TopCat.of (EqMaps α κ) := TopCat.ofHom (precomp ψ hψ)
  have H₁ : TopCat.Homotopy (F ≫ F') (𝟙 _) :=
    homotopyPrecomp Ψ hΨ (fun f a ↦ (congrArg f (hΨ₀ a)).symm) fun f a ↦ (congrArg f (hΨ₁ a)).symm
  have H₂ : TopCat.Homotopy (F' ≫ F) (𝟙 _) :=
    homotopyPrecomp Φ hΦ (fun f a ↦ (congrArg f (hΦ₀ a)).symm) fun f a ↦ (congrArg f (hΦ₁ a)).symm
  have K₁ := H₁.toSSet
  have K₂ := H₂.toSSet
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at K₁ K₂
  exact .of_homotopy _ K₁ K₂

end EqMaps

/-! ### Gluing along a cylinder -/

/-- A space `Q` glued from `U`, `W × I` and `V` along `(w, 0) ∼ f w` and `(w, 1) ∼ g w`. -/
structure CylinderModel {U V W : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] (f : W → U) (g : W → V) (Q : Type u) [TopologicalSpace Q] where
  /-- The end `U`. -/
  left : U → Q
  /-- The cylinder. -/
  cyl : W × I → Q
  /-- The end `V`. -/
  right : V → Q
  cyl_zero (w : W) : cyl (w, 0) = left (f w)
  cyl_one (w : W) : cyl (w, 1) = right (g w)
  isQuotientMap : IsQuotientMap (Sum.elim left (Sum.elim cyl right))
  /-- Compatible functions descend. -/
  desc {Z : Type u} (a : U → Z) (c : W × I → Z) (b : V → Z) (h₀ : ∀ w, c (w, 0) = a (f w))
    (h₁ : ∀ w, c (w, 1) = b (g w)) :
    ∃ F : Q → Z, (∀ u, F (left u) = a u) ∧ (∀ x, F (cyl x) = c x) ∧ ∀ v, F (right v) = b v

namespace CylinderModel

variable {U V W Q : Type u} {P : Type*} [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace W]
  [TopologicalSpace Q] [TopologicalSpace P] {f : W → U} {g : W → V} (M : CylinderModel f g Q)

include M

/-- The inclusion `U → Q` of a cylinder model is continuous. -/
lemma continuous_left : Continuous M.left := M.isQuotientMap.continuous.comp continuous_inl
/-- The cylinder map `W × I → Q` of a cylinder model is continuous. -/
lemma continuous_cyl : Continuous M.cyl :=
  M.isQuotientMap.continuous.comp (continuous_inr.comp continuous_inl)
/-- The inclusion `V → Q` of a cylinder model is continuous. -/
lemma continuous_right : Continuous M.right :=
  M.isQuotientMap.continuous.comp (continuous_inr.comp continuous_inr)

/-- A property of points of `Q` that holds on the images of `U`, `W × I` and `V` holds everywhere. -/
lemma cases {p : Q → Prop} (h₁ : ∀ u, p (M.left u)) (h₂ : ∀ x, p (M.cyl x))
    (h₃ : ∀ v, p (M.right v)) (q : Q) : p q := by
  obtain ⟨u | x | v, rfl⟩ := M.isQuotientMap.surjective q
  exacts [h₁ u, h₂ x, h₃ v]

/-- Compatible continuous families of maps, parametrized by a locally compact space, descend to a
continuous family. -/
theorem exists_desc [LocallyCompactSpace P] (a : C(P × U, K)) (c : C(P × (W × I), K))
    (b : C(P × V, K)) (h₀ : ∀ p w, c (p, (w, 0)) = a (p, f w))
    (h₁ : ∀ p w, c (p, (w, 1)) = b (p, g w)) :
    ∃ F : C(P × Q, K), (∀ p u, F (p, M.left u) = a (p, u)) ∧
      (∀ p x, F (p, M.cyl x) = c (p, x)) ∧ ∀ p v, F (p, M.right v) = b (p, v) := by
  choose F hF₁ hF₂ hF₃ using fun p ↦
    M.desc (fun u ↦ a (p, u)) (fun x ↦ c (p, x)) (fun v ↦ b (p, v)) (h₀ p) (h₁ p)
  refine ⟨⟨fun q ↦ F q.1 q.2, M.isQuotientMap.continuous_lift_prod_right ?_⟩, hF₁, hF₂, hF₃⟩
  have e : (fun q : P × (U ⊕ (W × I) ⊕ V) ↦ F q.1 (Sum.elim M.left (Sum.elim M.cyl M.right) q.2)) ∘
      Homeomorph.prodSumDistrib.symm ∘ Sum.map id Homeomorph.prodSumDistrib.symm =
      Sum.elim a (Sum.elim c b) := by
    funext q
    rcases q with q | q | q
    exacts [hF₁ _ _, hF₂ _ _, hF₃ _ _]
  have h : Continuous ((fun q : P × (U ⊕ (W × I) ⊕ V) ↦
      F q.1 (Sum.elim M.left (Sum.elim M.cyl M.right) q.2)) ∘
      (((Homeomorph.refl _).sumCongr Homeomorph.prodSumDistrib.symm).trans
        Homeomorph.prodSumDistrib.symm)) := by
    refine Continuous.congr (f := Sum.elim a (Sum.elim c b)) (by fun_prop) fun q ↦ ?_
    rw [← e]
    rcases q with q | q | q <;> rfl
  exact (Homeomorph.comp_continuous_iff' _).1 h

end CylinderModel

/-- The action on a product. -/
def prodAct (γ : H → C(G, G)) (α : H → C(A, A)) (h : H) : C(G × A, G × A) := (γ h).prodMap (α h)

/-- The action on a product acts coordinatewise. -/
@[simp] lemma prodAct_apply (γ : H → C(G, G)) (α : H → C(A, A)) (h : H) (x : G × A) :
    prodAct γ α h x = (γ h x.1, α h x.2) := rfl

/-- The map `G × B ⟶ G × A` of a map `B ⟶ A`. -/
def idProd (G : Type u) [TopologicalSpace G] (φ : C(B, A)) : C(G × B, G × A) :=
  (ContinuousMap.id G).prodMap φ

/-- The map `idProd G φ` is the identity on `G` and `φ` on the second factor. -/
@[simp] lemma idProd_apply (φ : C(B, A)) (x : G × B) : idProd G φ x = (x.1, φ x.2) := rfl

namespace EqMaps

/-- A continuous family of equivariant maps is a continuous map of two variables. -/
lemma continuous_uncurry_family {P : Type*} [TopologicalSpace P] [LocallyCompactSpace A]
    {α : H → C(A, A)} {κ : H → C(K, K)} {a : P → EqMaps α κ} (ha : Continuous a) :
    Continuous fun q : P × A ↦ a q.1 q.2 :=
  ContinuousMap.continuous_uncurry_of_continuous ⟨fun p ↦ (a p).1, continuous_subtypeVal.comp ha⟩

end EqMaps

/-- A cylinder model with compatible actions. -/
structure EqCylinderModel {U V W Q : Type u} [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace W] [TopologicalSpace Q] (αU : H → C(U, U)) (αV : H → C(V, V))
    (αW : H → C(W, W)) (αQ : H → C(Q, Q)) (f : W → U) (g : W → V) extends
    CylinderModel f g Q where
  left_act (h : H) (u : U) : left (αU h u) = αQ h (left u)
  cyl_act (h : H) (w : W) (t : I) : cyl (αW h w, t) = αQ h (cyl (w, t))
  right_act (h : H) (v : V) : right (αV h v) = αQ h (right v)

namespace EqCylinderModel

variable {U V W Q : Type u} {P : Type*} [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace W]
  [TopologicalSpace Q] [TopologicalSpace P] {αU : H → C(U, U)} {αV : H → C(V, V)}
  {αW : H → C(W, W)} {αQ : H → C(Q, Q)} {f : C(W, U)} {g : C(W, V)}
  (M : EqCylinderModel αU αV αW αQ f g) (γ : H → C(G, G)) (κ : H → C(K, K))

/-- The restriction to `G × U`. -/
def resLeft : C(EqMaps (prodAct γ αQ) κ, EqMaps (prodAct γ αU) κ) :=
  EqMaps.precomp (idProd G ⟨M.left, M.continuous_left⟩)
    fun h x ↦ Prod.ext rfl (M.left_act h x.2)

/-- The restriction to `G × V`. -/
def resRight : C(EqMaps (prodAct γ αQ) κ, EqMaps (prodAct γ αV) κ) :=
  EqMaps.precomp (idProd G ⟨M.right, M.continuous_right⟩)
    fun h x ↦ Prod.ext rfl (M.right_act h x.2)

/-- The path of the restrictions to `G × W × {t}`. -/
def resPath : C(EqMaps (prodAct γ αQ) κ, C(I, EqMaps (prodAct γ αW) κ)) :=
  EqMaps.precompHomotopy
    ⟨fun q ↦ (q.2.1, M.cyl (q.2.2, q.1)), by have := M.continuous_cyl; fun_prop⟩
    fun t h x ↦ Prod.ext rfl (M.cyl_act h x.2 t)

variable {γ κ}

/-- The restriction to `G × U` precomposes with the inclusion `U → Q`. -/
@[simp] lemma resLeft_apply (F : EqMaps (prodAct γ αQ) κ) (x : G) (u : U) :
    M.resLeft γ κ F (x, u) = F (x, M.left u) := rfl
/-- The restriction to `G × V` precomposes with the inclusion `V → Q`. -/
@[simp] lemma resRight_apply (F : EqMaps (prodAct γ αQ) κ) (x : G) (v : V) :
    M.resRight γ κ F (x, v) = F (x, M.right v) := rfl
/-- The path of restrictions at time `t` precomposes with the cylinder at height `t`. -/
@[simp] lemma resPath_apply (F : EqMaps (prodAct γ αQ) κ) (t : I) (x : G) (w : W) :
    M.resPath γ κ F t (x, w) = F (x, M.cyl (w, t)) := rfl

/-- An equivariant map on `G × Q` is determined by its restrictions. -/
theorem hom_ext {F F' : EqMaps (prodAct γ αQ) κ} (h₁ : M.resLeft γ κ F = M.resLeft γ κ F')
    (h₂ : M.resRight γ κ F = M.resRight γ κ F') (h₃ : M.resPath γ κ F = M.resPath γ κ F') :
    F = F' := by
  ext ⟨x, q⟩
  refine M.toCylinderModel.cases (p := fun q ↦ F (x, q) = F' (x, q)) (fun u ↦ ?_) (fun y ↦ ?_)
    (fun v ↦ ?_) q
  · exact DFunLike.congr_fun h₁ (x, u)
  · exact DFunLike.congr_fun (DFunLike.congr_fun h₃ y.2) (x, y.1)
  · exact DFunLike.congr_fun h₂ (x, v)

/-- **A pair of families of equivariant maps on `G × U` and `G × V` and a homotopy of their
restrictions to `G × W` come from a family of equivariant maps on `G × Q`.** -/
theorem exists_lift [LocallyCompactSpace P] [LocallyCompactSpace G] [LocallyCompactSpace U]
    [LocallyCompactSpace V] [LocallyCompactSpace W]
    (a : C(P, EqMaps (prodAct γ αU) κ)) (b : C(P, EqMaps (prodAct γ αV) κ))
    (c : C(P, C(I, EqMaps (prodAct γ αW) κ)))
    (h₀ : ∀ p x w, c p 0 (x, w) = a p (x, f w)) (h₁ : ∀ p x w, c p 1 (x, w) = b p (x, g w)) :
    ∃ l : C(P, EqMaps (prodAct γ αQ) κ), ∀ p, M.resLeft γ κ (l p) = a p ∧
      M.resRight γ κ (l p) = b p ∧ M.resPath γ κ (l p) = c p := by
  have ha := EqMaps.continuous_uncurry_family a.continuous
  have hb := EqMaps.continuous_uncurry_family b.continuous
  have hc' : Continuous fun q : P × I ↦ c q.1 q.2 :=
    ContinuousMap.continuous_uncurry_of_continuous c
  have hc : Continuous fun q : (P × I) × (G × W) ↦ c q.1.1 q.1.2 q.2 :=
    ContinuousMap.continuous_uncurry_of_continuous
      ⟨fun q : P × I ↦ (c q.1 q.2).1, continuous_subtypeVal.comp hc'⟩
  obtain ⟨F, hF₁, hF₂, hF₃⟩ := M.toCylinderModel.exists_desc (P := P × G) (K := K)
    ⟨fun q ↦ a q.1.1 (q.1.2, q.2), ha.comp (by fun_prop : Continuous fun q : (P × G) × U ↦
      (q.1.1, (q.1.2, q.2)))⟩
    ⟨fun q ↦ c q.1.1 q.2.2 (q.1.2, q.2.1), hc.comp (by fun_prop : Continuous
      fun q : (P × G) × (W × I) ↦ ((q.1.1, q.2.2), (q.1.2, q.2.1)))⟩
    ⟨fun q ↦ b q.1.1 (q.1.2, q.2), hb.comp (by fun_prop : Continuous fun q : (P × G) × V ↦
      (q.1.1, (q.1.2, q.2)))⟩
    (fun p w ↦ h₀ p.1 p.2 w) (fun p w ↦ h₁ p.1 p.2 w)
  let F' : C(P × (G × Q), K) := F.comp ⟨fun q ↦ ((q.1, q.2.1), q.2.2), by fun_prop⟩
  have heq (p : P) (h : H) (x : G × Q) : F' (p, prodAct γ αQ h x) = κ h (F' (p, x)) := by
    obtain ⟨x, q⟩ := x
    change F ((p, γ h x), αQ h q) = κ h (F ((p, x), q))
    refine M.toCylinderModel.cases
      (p := fun q ↦ F ((p, γ h x), αQ h q) = κ h (F ((p, x), q))) (fun u ↦ ?_) (fun y ↦ ?_)
      (fun v ↦ ?_) q
    · rw [← M.left_act, hF₁, hF₁]
      exact (a p).apply_act h (x, u)
    · obtain ⟨w, t⟩ := y
      rw [← M.cyl_act, hF₂, hF₂]
      exact (c p t).apply_act h (x, w)
    · rw [← M.right_act, hF₃, hF₃]
      exact (b p).apply_act h (x, v)
  refine ⟨⟨fun p ↦ ⟨F'.curry p, heq p⟩, F'.curry.continuous.subtype_mk _⟩, fun p ↦ ⟨?_, ?_, ?_⟩⟩
  · ext ⟨x, u⟩; exact hF₁ (p, x) u
  · ext ⟨x, v⟩; exact hF₃ (p, x) v
  · ext t ⟨x, w⟩; exact hF₂ (p, x) (w, t)

end EqCylinderModel

/-! ### From families over simplices to maps of simplicial sets -/

open Opposite Simplicial Convexity in
/-- If families over the simplices lift uniquely to `E`, then so do maps into the singular
simplicial sets. -/
theorem exists_toSSet_lift {E E₁ E₂ E₃ Y Y' : TopCat.{u}} (r₁ : E ⟶ E₁) (r₂ : E ⟶ E₂) (r₃ : E ⟶ E₃)
    (s₁ : E₁ ⟶ Y) (e₀ : E₃ ⟶ Y) (s₂ : E₂ ⟶ Y') (e₁ : E₃ ⟶ Y')
    (hinj : ∀ x y : E, r₁ x = r₁ y → r₂ x = r₂ y → r₃ x = r₃ y → x = y)
    (hex : ∀ (n : ℕ) (a : C(StdSimplex ℝ (Fin (n + 1)), E₁)) (b : C(StdSimplex ℝ (Fin (n + 1)), E₂))
      (c : C(StdSimplex ℝ (Fin (n + 1)), E₃)), (∀ p, e₀ (c p) = s₁ (a p)) →
      (∀ p, e₁ (c p) = s₂ (b p)) → ∃ l : C(StdSimplex ℝ (Fin (n + 1)), E),
        ∀ p, r₁ (l p) = a p ∧ r₂ (l p) = b p ∧ r₃ (l p) = c p)
    {T : SSet.{u}} (a : T ⟶ TopCat.toSSet.obj E₁) (b : T ⟶ TopCat.toSSet.obj E₂)
    (c : T ⟶ TopCat.toSSet.obj E₃) (h₀ : c ≫ TopCat.toSSet.map e₀ = a ≫ TopCat.toSSet.map s₁)
    (h₁ : c ≫ TopCat.toSSet.map e₁ = b ≫ TopCat.toSSet.map s₂) :
    ∃ l : T ⟶ TopCat.toSSet.obj E, l ≫ TopCat.toSSet.map r₁ = a ∧ l ≫ TopCat.toSSet.map r₂ = b ∧
      l ≫ TopCat.toSSet.map r₃ = c := by
  have key (n : SimplexCategoryᵒᵖ) (t : T.obj n) : ∃ l : (TopCat.toSSet.obj E).obj n,
      (TopCat.toSSet.map r₁).app n l = a.app n t ∧ (TopCat.toSSet.map r₂).app n l = b.app n t ∧
        (TopCat.toSSet.map r₃).app n l = c.app n t := by
    induction n using Opposite.rec with | op n
    induction n using SimplexCategory.rec with | _ n
    obtain ⟨l, hl⟩ := hex n (E₁.toSSetObjEquiv _ (a.app _ t)) (E₂.toSSetObjEquiv _ (b.app _ t))
      (E₃.toSSetObjEquiv _ (c.app _ t))
      (fun p ↦ DFunLike.congr_fun (congrArg (Y.toSSetObjEquiv (op ⦋n⦌))
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) t)) p)
      (fun p ↦ DFunLike.congr_fun (congrArg (Y'.toSSetObjEquiv (op ⦋n⦌))
        (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) t)) p)
    refine ⟨(E.toSSetObjEquiv _).symm l, ?_, ?_, ?_⟩
    · apply (E₁.toSSetObjEquiv _).injective
      ext p
      exact (hl p).1
    · apply (E₂.toSSetObjEquiv _).injective
      ext p
      exact (hl p).2.1
    · apply (E₃.toSSetObjEquiv _).injective
      ext p
      exact (hl p).2.2
  have huniq (n : SimplexCategoryᵒᵖ) (l l' : (TopCat.toSSet.obj E).obj n)
      (h₁ : (TopCat.toSSet.map r₁).app n l = (TopCat.toSSet.map r₁).app n l')
      (h₂ : (TopCat.toSSet.map r₂).app n l = (TopCat.toSSet.map r₂).app n l')
      (h₃ : (TopCat.toSSet.map r₃).app n l = (TopCat.toSSet.map r₃).app n l') : l = l' := by
    apply (E.toSSetObjEquiv _).injective
    ext p
    exact hinj _ _ (DFunLike.congr_fun (congrArg (E₁.toSSetObjEquiv _) h₁) p)
      (DFunLike.congr_fun (congrArg (E₂.toSSetObjEquiv _) h₂) p)
      (DFunLike.congr_fun (congrArg (E₃.toSSetObjEquiv _) h₃) p)
  choose l hl₁ hl₂ hl₃ using key
  have hn {X X' : SSet.{u}} (φ : X ⟶ X') {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : X.obj n) :
      φ.app m (X.map θ x) = X'.map θ (φ.app n x) :=
    ConcreteCategory.congr_hom (φ.naturality θ) x
  refine ⟨{ app := fun n ↦ TypeCat.ofHom (l n), naturality := fun n m θ ↦ ?_ }, ?_, ?_, ?_⟩
  · ext t
    refine huniq m _ _ ?_ ?_ ?_
    · exact (hl₁ _ _).trans ((hn a θ t).trans
        ((congrArg _ (hl₁ _ _).symm).trans (hn (TopCat.toSSet.map r₁) θ _).symm))
    · exact (hl₂ _ _).trans ((hn b θ t).trans
        ((congrArg _ (hl₂ _ _).symm).trans (hn (TopCat.toSSet.map r₂) θ _).symm))
    · exact (hl₃ _ _).trans ((hn c θ t).trans
        ((congrArg _ (hl₃ _ _).symm).trans (hn (TopCat.toSSet.map r₃) θ _).symm))
  · ext n t; exact hl₁ n t
  · ext n t; exact hl₂ n t
  · ext n t; exact hl₃ n t

open Opposite Simplicial Convexity in
/-- Maps into the singular simplicial set of `E` are equal if they are after jointly injective
maps out of `E`. -/
theorem toSSet_hom_ext {E E₁ E₂ E₃ : TopCat.{u}} (r₁ : E ⟶ E₁) (r₂ : E ⟶ E₂) (r₃ : E ⟶ E₃)
    (hinj : ∀ x y : E, r₁ x = r₁ y → r₂ x = r₂ y → r₃ x = r₃ y → x = y)
    {T : SSet.{u}} {l l' : T ⟶ TopCat.toSSet.obj E}
    (h₁ : l ≫ TopCat.toSSet.map r₁ = l' ≫ TopCat.toSSet.map r₁)
    (h₂ : l ≫ TopCat.toSSet.map r₂ = l' ≫ TopCat.toSSet.map r₂)
    (h₃ : l ≫ TopCat.toSSet.map r₃ = l' ≫ TopCat.toSSet.map r₃) : l = l' := by
  ext n t
  apply (E.toSSetObjEquiv _).injective
  ext p
  exact hinj _ _
    (DFunLike.congr_fun (congrArg (E₁.toSSetObjEquiv _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ n) t)) p)
    (DFunLike.congr_fun (congrArg (E₂.toSSetObjEquiv _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ n) t)) p)
    (DFunLike.congr_fun (congrArg (E₃.toSSetObjEquiv _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₃ n) t)) p)

end AtlasOfSpheres
