import AtlasOfSpheres.Theory.MilnorWitt.MotivicGmValues
import AtlasOfSpheres.Theory.Motivic.ComponentsPresheaf
import AtlasOfSpheres.Theory.Motivic.ConstantKan
import AtlasOfSpheres.Theory.Motivic.MotivicPoint
import AtlasOfSpheres.Theory.Motivic.MotivicWeakComparison
import AtlasOfSpheres.Theory.Simplicial.WeakEquivalencePi

/-!
# Contractions of the homotopy sheaves of the simplicial spheres

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

Over a field `k`, the homotopy sheaves of the simplicial sphere `Sⁿ` have vanishing contractions:

* `gmLoops_piGrp_sphere_eq_one`: the `𝔾ₘ`-loops of `π_{m+1}` of its fibrant replacement vanish.
* `nonempty_motivicPiAb_sphere`: `π_{m+2+w, w}(Sⁿ) = 0` for `w ≥ 1`, and
  `nonempty_motivicPiGrp_sphere`: `π_{1+w, w}(Sⁿ) = 0` for `w ≥ 1`.

The proof compares the fibrant replacement `R` of a constant space `L` with the sheaf `W = C(-, K)`
of locally constant functions, for an anodyne map `L ⟶ K` to a Kan complex. `W` is motivically
fibrant (`ConstantKan.lean`).

* The map `L ⟶ R` over the base extends to `K`, and `L ⟶ W` extends to `l : R ⟶ W`.
* On a connected scheme `W` has the value `K`, so `K ⟶ R` gives a map from `W` to the presheaf
  `T(V) = ∏_c R(V_c)` over the connected components (`ComponentsPresheaf.lean`).
* `R ⟶ W ⟶ T` agrees on `L` with the restriction `R ⟶ T`, a weak homotopy equivalence at every
  scheme. So `R ⟶ W ⟶ T` is one as well (`MotivicWeakComparison.lean`), and `l` is injective on
  homotopy groups (`SPsh.exists_constant_map`).
* Over a connected scheme `K ⟶ R ⟶ W = K` is a weak homotopy equivalence too, because it is the
  identity on `L`. By two out of six `l` is one there.
* Restriction along the unit section `V ⟶ 𝔾ₘ × V` is an isomorphism on `W`, so it is injective on
  the homotopy groups of `R`.

## References

* F. Morel and V. Voevodsky, _𝔸¹-homotopy theory of schemes_, Publ. Math. IHÉS 90 (1999), is the
  source of the notions; not read again for this file. The argument here is ours.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

variable {k : Type u} [Field k]

local notation "𝒮" => Spec (CommRingCat.of k)

namespace SmFtSite

variable (k) in
/-- `Spec k`, as an object of the site. -/
def base : SmFtSite 𝒮 := SmFtSite.mk' (𝟙 𝒮)

/-- The structure map to `Spec k`, in the site. -/
def toBase (V : SmFtSite 𝒮) : V ⟶ base k := SmFtSite.homMk V.obj.hom (Category.comp_id _)

/-- `Spec k` is terminal in the site. -/
lemma toBase_uniq {V : SmFtSite 𝒮} (f : V ⟶ base k) : f = toBase V :=
  SmFtSite.hom_ext ((Category.comp_id _).symm.trans (f.hom.w.trans (Category.comp_id _)))

end SmFtSite

/-- Over a connected scheme the locally constant functions are the constant ones. -/
theorem constantSPsh.isIso_eval {K : SSet.{u}} (V : SmFtSite 𝒮) [ConnectedSpace V.scheme]
    (v : V.scheme) : IsIso (constantSPsh.eval (k := k) (K := K) (V := op V) v) := by
  have (n : SimplexCategoryᵒᵖ) :
      IsIso ((constantSPsh.eval (k := k) (K := K) (V := op V) v).app n) := by
    refine (isIso_iff_bijective _).2 ⟨fun s t h ↦ ?_, fun a ↦
      ⟨(LocallyConstant.const V.scheme a : LocallyConstant V.scheme (K.obj n)), rfl⟩⟩
    let s' : LocallyConstant V.scheme (K.obj n) := s
    let t' : LocallyConstant V.scheme (K.obj n) := t
    have h' : s' v = t' v := h
    exact LocallyConstant.ext (f := s') (g := t') fun x ↦
      (s'.apply_eq_of_preconnectedSpace x v).trans
        (h'.trans (t'.apply_eq_of_preconnectedSpace v x))
  exact NatIso.isIso_of_isIso_app _

namespace SPsh

open SmFtSite

variable {K : SSet.{u}}

/-- A constant presheaf maps to `R` as its value maps to `R(Spec k)`. -/
def ofBase (R : SPsh 𝒮) (ψ : K ⟶ R.obj (op (base k))) :
    (SPsh.const 𝒮).obj K ⟶ R where
  app V := ψ ≫ R.map (toBase V.unop).op
  naturality V V' f := by
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (ψ ≫ ·) (Eq.trans ?_ (R.map_comp _ _))
    exact congrArg (fun t ↦ R.map t.op) (toBase_uniq (f.unop ≫ toBase V.unop)).symm

/-- The constant functions. -/
def constToConstant : (SPsh.const 𝒮).obj K ⟶ constantSPsh k K where
  app V :=
    { app n := TypeCat.ofHom fun x ↦
        (LocallyConstant.const V.unop.obj.left (show K.obj n from x) :
          LocallyConstant V.unop.obj.left (K.obj n))
      naturality _ _ _ := rfl }
  naturality _ _ _ := rfl

/-- The value of a constant function. -/
lemma constToConstant_eval {V : (SmFtSite 𝒮)ᵒᵖ} (v : V.unop.obj.left) :
    constToConstant.app V ≫ constantSPsh.eval v = 𝟙 (((SPsh.const 𝒮).obj K).obj V) := rfl

/-- The values of a locally constant function at two points of the same component agree. -/
lemma constant_eval_eq {V : (SmFtSite 𝒮)ᵒᵖ} {v v' : V.unop.obj.left}
    (h : ConnectedComponents.mk v = ConnectedComponents.mk v') :
    constantSPsh.eval (K := K) v = constantSPsh.eval v' := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  ext s
  let s' : LocallyConstant V.unop.obj.left (K.obj n) := s
  exact s'.apply_eq_of_isPreconnected (isPreconnected_connectedComponent (x := v))
    mem_connectedComponent (by
      rw [ConnectedComponents.coe_eq_coe.1 h]
      exact mem_connectedComponent)

/-- A point of a component. -/
def componentPoint (V : SmFtSite 𝒮) (c : ConnectedComponents V.obj.left) : V.obj.left :=
  (ConnectedComponents.surjective_coe c).choose

/-- The chosen point of a component lies in it. -/
lemma mk_componentPoint (V : SmFtSite 𝒮) (c : ConnectedComponents V.obj.left) :
    ConnectedComponents.mk (componentPoint V c) = c :=
  (ConnectedComponents.surjective_coe c).choose_spec

/-- A map `K ⟶ R(Spec k)` gives a map from the locally constant functions with values in `K` to
the product of `R` over the connected components. -/
def constantToComponents (R : SPsh 𝒮) (ψ : K ⟶ R.obj (op (base k))) :
    constantSPsh k K ⟶ R.componentsPresheaf where
  app V := Pi.lift fun c ↦ constantSPsh.eval (componentPoint V.unop c) ≫
    (ofBase R ψ).app (op (V.unop.component c))
  naturality V V' f := by
    refine Pi.hom_ext _ _ fun c ↦ ?_
    let ev := constantSPsh.eval (K := K) (V := V) (componentPoint V.unop (mapComponents f.unop c))
    refine (comp_piLift_π _ _ c).trans (Eq.symm ((comp_piLift_π _ _ c).trans ?_))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R.map (componentMap f.unop c).op)
      (limit.lift_π _ (Discrete.mk (mapComponents f.unop c)))).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (ev ≫ ·) (((ofBase R ψ).naturality (componentMap f.unop c).op).symm.trans
      (Category.id_comp _))).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ (ofBase R ψ).app (op (V'.unop.component c))) ?_
    refine (constant_eval_eq (K := K) (V := V)
      (v' := f.unop.hom.left (componentPoint V'.unop c)) ?_).trans rfl
    rw [mk_componentPoint]
    exact (congrArg (mapComponents f.unop) (mk_componentPoint V'.unop c)).symm

/-- The map `ofBase R ψ` extends the given map from the constant presheaf. -/
lemma comp_ofBase {L : SSet.{u}} (κ : L ⟶ K) {R : SPsh 𝒮} (ψ : K ⟶ R.obj (op (base k)))
    (j : (SPsh.const 𝒮).obj L ⟶ R) (hψ : κ ≫ ψ = j.app (op (base k))) (V : SmFtSite 𝒮) :
    κ ≫ (ofBase R ψ).app (op V) = j.app (op V) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hψ).trans ?_)
  exact (j.naturality (toBase V).op).symm.trans (Category.id_comp _)

/-- On constant functions, `constantToComponents` is the map to the product over the components. -/
lemma map_comp_constantToComponents {L : SSet.{u}} (κ : L ⟶ K) {R : SPsh 𝒮}
    (ψ : K ⟶ R.obj (op (base k))) (j : (SPsh.const 𝒮).obj L ⟶ R)
    (hψ : κ ≫ ψ = j.app (op (base k))) :
    (SPsh.const 𝒮).map κ ≫ constToConstant ≫ constantToComponents R ψ = j ≫ R.toComponents := by
  refine NatTrans.ext (funext fun V ↦ Pi.hom_ext _ _ fun c ↦ ?_)
  have e₃ : (constToConstant.app V ≫ (constantToComponents R ψ).app V) ≫
      Pi.π (fun c ↦ R.obj (op (V.unop.component c))) c =
        (ofBase R ψ).app (op (V.unop.component c)) := by
    refine (comp_piLift_π _ _ c).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ (ofBase R ψ).app (op (V.unop.component c)))
      (constToConstant_eval (componentPoint V.unop c))).trans (Category.id_comp _)
  have e₄ : (j.app V ≫ R.toComponents.app V) ≫
      Pi.π (fun c ↦ R.obj (op (V.unop.component c))) c = j.app (op (V.unop.component c)) := by
    refine (comp_piLift_π _ _ c).trans ?_
    exact (j.naturality (V.unop.componentι c).op).symm.trans (Category.id_comp _)
  refine Eq.trans ?_ e₄.symm
  refine (Category.assoc _ _ _).trans ?_
  exact (congrArg (κ ≫ ·) e₃).trans (comp_ofBase κ ψ j hψ _)

/-- *Over a connected scheme, a map `l : R ⟶ C(-, K)` that extends the constants is a weak homotopy
equivalence*, if it is one after a further map `g`. -/
lemma isWeakHomotopyEquivalence_app_constant_map {L : SSet.{u}} (κ : L ⟶ K)
    [hκw : IsWeakHomotopyEquivalence κ] {R : SPsh 𝒮} (ψ : K ⟶ R.obj (op (base k)))
    (j : (SPsh.const 𝒮).obj L ⟶ R) (hψ : κ ≫ ψ = j.app (op (base k)))
    (l : R ⟶ constantSPsh k K) (e : j ≫ l = (SPsh.const 𝒮).map κ ≫ constToConstant)
    {V : SmFtSite 𝒮} [ConnectedSpace V.scheme] {T : SSet.{u}}
    (g : (constantSPsh k K).obj (op V) ⟶ T)
    (h₄ : IsWeakHomotopyEquivalence (l.app (op V) ≫ g)) :
    IsWeakHomotopyEquivalence (l.app (op V)) := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V.scheme)
  have hev : IsIso (constantSPsh.eval (K := K) (V := op V) v) := constantSPsh.isIso_eval V v
  have h₁ : κ ≫ ((ofBase R ψ).app (op V) ≫ l.app (op V)) ≫ constantSPsh.eval v = κ := by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ constantSPsh.eval v) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ l.app (op V)) (comp_ofBase κ ψ j hψ V)).trans
        (NatTrans.congr_app e (op V))))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (κ ≫ ·) (constToConstant_eval (V := op V) v)).trans (Category.comp_id _)
  have h₂ : IsWeakHomotopyEquivalence
      (((ofBase R ψ).app (op V) ≫ l.app (op V)) ≫ constantSPsh.eval v) := by
    have : IsWeakHomotopyEquivalence
        (κ ≫ ((ofBase R ψ).app (op V) ≫ l.app (op V)) ≫ constantSPsh.eval v) := by
      rw [h₁]
      exact hκw
    exact .of_precomp κ _
  have h₃ : IsWeakHomotopyEquivalence ((ofBase R ψ).app (op V) ≫ l.app (op V)) :=
    .of_postcomp _ (constantSPsh.eval v)
  exact .of_comp_of_comp ((ofBase R ψ).app (op V)) (l.app (op V)) g

/-- *A fibrant replacement `R` of a constant space `L` maps to `C(-, K)` injectively on homotopy
groups*, for an anodyne map `L ⟶ K` to a Kan complex. Over a connected scheme it is a
weak homotopy equivalence. -/
theorem exists_constant_map [KanComplex K] [Nonempty (K _⦋0⦌)] {L : SSet.{u}} (κ : L ⟶ K)
    (hκ : anodyneExtensions κ) {A R : SPsh 𝒮} (α : A ≅ (SPsh.const 𝒮).obj L)
    (hR : IsMotivicFibrant R) (i : A ⟶ R) (hi : (motivicJ 𝒮).rlp.llp i) :
    ∃ l : R ⟶ constantSPsh k K, (∀ (V : (SmFtSite 𝒮)ᵒᵖ) (n : ℕ) (x : (R.obj V) _⦋0⦌)
      (y : ((constantSPsh k K).obj V) _⦋0⦌) (hx : (l.app V).app _ x = y),
      Function.Injective (KanComplex.π.map (l.app V) hx :
        KanComplex.π (n + 1) (R.obj V) x → KanComplex.π (n + 1) ((constantSPsh k K).obj V) y)) ∧
      ∀ (V : SmFtSite 𝒮) [ConnectedSpace V.scheme], IsWeakHomotopyEquivalence (l.app (op V)) := by
  have hRK (V : (SmFtSite 𝒮)ᵒᵖ) : KanComplex (R.obj V) := hR.kanComplex V.unop
  let j : (SPsh.const 𝒮).obj L ⟶ R := α.inv ≫ i
  -- the extension to `K`
  have : HasLiftingProperty κ (terminal.from (R.obj (op (base k)))) :=
    hκ _ ((fibration_iff _).1 inferInstance)
  have σ : CommSq (j.app (op (base k))) κ (terminal.from (R.obj (op (base k))))
    (terminal.from _) := ⟨Subsingleton.elim _ _⟩
  let ψ : K ⟶ R.obj (op (base k)) := σ.lift
  have hψ : κ ≫ ψ = j.app (op (base k)) := σ.fac_left
  -- the extension to `R`
  let q : A ⟶ constantSPsh k K := α.hom ≫ (SPsh.const 𝒮).map κ ≫ constToConstant
  have := hi _ (isMotivicFibrant_constantSPsh (k := k) (K := K))
  have τ : CommSq q i (terminal.from (constantSPsh k K)) (terminal.from R) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  let l : R ⟶ constantSPsh k K := τ.lift
  have hl : i ≫ l = q := τ.fac_left
  let g := constantToComponents R ψ
  have hT := hR.kanComplex_componentsPresheaf
  have hg : i ≫ l ≫ g = i ≫ R.toComponents := by
    rw [← Category.assoc, hl, ← cancel_epi α.inv]
    refine NatTrans.ext (funext fun V ↦ Pi.hom_ext _ _ fun c ↦ ?_)
    have e₁ : α.inv ≫ q ≫ g = (SPsh.const 𝒮).map κ ≫ constToConstant ≫ g := by
      simp [q]
    have e₂ : α.inv ≫ i ≫ R.toComponents = j ≫ R.toComponents := (Category.assoc _ _ _).symm
    rw [e₁, e₂]
    exact NatTrans.congr_app (map_comp_constantToComponents κ ψ j hψ) V =≫ Pi.π _ c
  have hw := isWeakHomotopyEquivalence_app_of_comp_eq hR i hi hT R.toComponents (l ≫ g)
    hR.isWeakHomotopyEquivalence_toComponents hg
  have hκw : IsWeakHomotopyEquivalence κ := hκ.isWeakHomotopyEquivalence
  refine ⟨l, fun V n x y hx a b hab ↦ ?_, fun V _ ↦ ?_⟩
  rotate_left
  · have e : j ≫ l = (SPsh.const 𝒮).map κ ≫ constToConstant := by
      refine (Category.assoc _ _ _).trans ((congrArg (α.inv ≫ ·) hl).trans ?_)
      simp [q]
    exact isWeakHomotopyEquivalence_app_constant_map κ ψ j hψ l e (g.app (op V)) (hw (op V))
  have := hw V
  refine π_map_injective_of_isWeakHomotopyEquivalence ((l ≫ g).app V) n
    (rfl : ((l ≫ g).app V).app _ x = _) ?_
  have hy : (g.app V).app _ y = ((l ≫ g).app V).app _ x :=
    congrArg ((g.app V).app _) hx.symm
  have e (a : KanComplex.π (n + 1) (R.obj V) x) : KanComplex.π.map ((l ≫ g).app V) rfl a =
      KanComplex.π.map (g.app V) hy (KanComplex.π.map (l.app V) hx a) :=
    (KanComplex.π.map_map (l.app V) hx (g.app V) hy a).symm
  rw [e, e, hab]

end SPsh

/-! ## The homotopy presheaves -/

open MotSpaceFtOn

variable (k) in
/-- The simplicial sphere as a constant presheaf. -/
def motSphereConstIso (n : ℕ) : (MotSpaceFtOn.forget 𝒮).obj (motSphereFt 𝒮 n 0) ≅
    (SPsh.const 𝒮).obj (PtSSet.sphere.{u} n).right :=
  NatIso.ofComponents (fun _ ↦ (Under.forget _).mapIso (ρ_ (PtSSet.sphere.{u} n))) fun f ↦ by
    refine Eq.trans ?_ (Category.comp_id _).symm
    refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
    exact congrArg (fun t : (PtSSet.sphere.{u} n ⊗ 𝟙_ TauCeti.PointedSSet.{u}) ⟶
        PtSSet.sphere.{u} n ⊗ 𝟙_ TauCeti.PointedSSet.{u} ↦ t.right)
      (MonoidalCategory.id_tensorHom_id _ _)

/-- *The `𝔾ₘ`-loops of the homotopy groups of the fibrant replacement of `Sⁿ` vanish.* -/
theorem gmLoops_piGrp_sphere_eq_one (n m : ℕ) (V : (SmFtSite 𝒮)ᵒᵖ)
    (a : (gmLoops ((motSphereFt 𝒮 n 0).fibrantReplacement.piGrp m)).obj V) : a = 1 := by
  let d := MorphismProperty.factorizationData anodyneExtensions (fibrations SSet.{u})
    (terminal.from (PtSSet.sphere.{u} n).right)
  have : KanComplex d.Z := by
    refine (isFibrant_iff _).2 ?_
    rw [Subsingleton.elim (terminal.from d.Z) d.p]
    exact ⟨d.hp⟩
  have : Nonempty (d.Z _⦋0⦌) := ⟨d.i.app _ (yonedaEquiv (PtSSet.sphere.{u} n).hom)⟩
  obtain ⟨l, hl, -⟩ := SPsh.exists_constant_map d.i d.hi (motSphereConstIso k n)
    (isMotivicFibrant_fibrantReplacement (motSphereFt 𝒮 n 0)) _ (SPsh.toFibrantReplacement_mem _)
  let R := (MotSpaceFtOn.forget 𝒮).obj (motSphereFt 𝒮 n 0).fibrantReplacement
  let f : op (V.unop.gmProdObj) ⟶ V := ((SmFtSite.gmUnit 𝒮).app V.unop).op
  let b := (motSphereFt 𝒮 n 0).fibrantReplacement.basePoint
  refine Subtype.ext ?_
  have ha : KanComplex.π.map (R.map f) (b.map_pt f) a.val = 1 := MonoidHom.mem_ker.1 a.property
  refine hl (op V.unop.gmProdObj) m (b.pt _) _ rfl (Eq.trans ?_ (KanComplex.π.map_one _ _).symm)
  have hy : ((constantSPsh k d.Z).map f).app _ ((l.app _).app _ (b.pt (op V.unop.gmProdObj))) =
      (l.app V).app _ (b.pt V) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (l.naturality f) _) _).symm.trans ?_
    exact congrArg ((l.app V).app _) (b.map_pt f)
  have : IsIso ((constantSPsh k d.Z).map f) := constantSPsh.isIso_map_gmUnit V.unop
  refine π_map_injective_of_isWeakHomotopyEquivalence ((constantSPsh k d.Z).map f) m hy
    (Eq.trans ?_ (KanComplex.π.map_one _ _).symm)
  refine (KanComplex.π_map_map_eq _ _ (R.map f) (l.app V) (l.naturality f).symm rfl hy
    (b.map_pt f) rfl a.val).trans ?_
  exact (congrArg _ ha).trans (KanComplex.π.map_one _ _)

variable (k)

/-- *`π_{1+w, w}(Sⁿ) = 0` for `w ≥ 1`*. -/
theorem nonempty_motivicPiGrp_sphere (n w : ℕ) : GrpSheaf.Iso
    (motivicPiGrp (motSphereFt 𝒮 n 0) 0 (w + 1)) (AbSheaf.toGrp (ZeroSheaf k)) :=
  nonempty_grpSheafify_iso_zero k fun V ↦ ⟨fun a b ↦
    (gmLoops_iterate_eq_one w (gmLoops_piGrp_sphere_eq_one n 0) V a).trans
      (gmLoops_iterate_eq_one w (gmLoops_piGrp_sphere_eq_one n 0) V b).symm⟩

/-- *`π_{m+2+w, w}(Sⁿ) = 0` for `w ≥ 1`*: the higher homotopy sheaves of a simplicial sphere have
vanishing contractions. -/
theorem nonempty_motivicPiAb_sphere (n m w : ℕ) : AbSheaf.Iso
    (motivicPiAb (motSphereFt 𝒮 n 0) (m + 1) (w + 1)) (ZeroSheaf k) :=
  ⟨(isZero_abSheafify (gmLoops_iterate_eq_one w
    (gmLoops_piGrp_sphere_eq_one n (m + 1)))).iso (isZero_zero _)⟩

end AtlasOfSpheres

end
