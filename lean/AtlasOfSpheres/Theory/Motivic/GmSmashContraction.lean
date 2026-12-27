import AtlasOfSpheres.Theory.Motivic.GmSmashCompare
import AtlasOfSpheres.Theory.Motivic.GmSmashSpace
import AtlasOfSpheres.Theory.Motivic.SphereContraction

/-!
# The smash powers of `𝔾ₘ` have no higher motivic homotopy sheaves

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `nonempty_motivicPiGrp_gmSmash`: over a field, `π_{n+1+w, w}(S^{q,q}) = 0` for all `n, w, q`.

`S^{q,q} = 𝔾ₘ^{∧q}` maps to its local model `Q_q` (`GmSmashCompare.lean`), which is motivically
fibrant and discrete (`GmSmashSpace.lean`), and this map is a bijection over connected schemes.
That is enough (`SPsh.exists_map_of_components`): let `R` be the fibrant replacement of a space `A`,
and `u : A ⟶ W` a map to a motivically fibrant presheaf that is an isomorphism over connected
schemes. Then `u` extends to `l : R ⟶ W`, and over the connected components `V_c` of `V` the maps
`W(V) ⟶ ∏_c W(V_c) ≅ ∏_c A(V_c) ⟶ ∏_c R(V_c)` give a presheaf map `W ⟶ T`. The composite
`R ⟶ W ⟶ T` agrees on `A` with the restriction `R ⟶ T`, a weak homotopy equivalence at every
scheme, so it is one as well (`MotivicWeakComparison.lean`), and `l` is injective on homotopy
groups. No descent for hypercovers is needed.

## References

None was read for this file; the argument is ours.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

variable {k : Type u} [Field k]

local notation "𝒮" => Spec (CommRingCat.of k)

/-- A connected component is connected. -/
instance SmFtSite.connectedSpace_component (V : SmFtSite 𝒮) (c : ConnectedComponents V.obj.left) :
    ConnectedSpace (V.component c).scheme := by
  refine isConnected_iff_connectedSpace.1 ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have h : ((componentOpen V (ConnectedComponents.mk x)) : Set V.obj.left) =
      connectedComponent x := by
    ext y
    exact ConnectedComponents.mem_opens.trans ConnectedComponents.coe_eq_coe'
  rw [h]
  exact isConnected_connectedComponent

namespace SPsh

open SmFtSite

/-- The map on the products over the connected components. -/
def componentsMap {A B : SPsh 𝒮} (φ : A ⟶ B) : A.componentsPresheaf ⟶ B.componentsPresheaf where
  app V := Pi.lift fun c ↦ Pi.π (fun c ↦ A.obj (op (V.unop.component c))) c ≫
    φ.app (op (V.unop.component c))
  naturality V V' f := by
    refine Pi.hom_ext _ _ fun c ↦ ?_
    refine (comp_piLift_π _ _ c).trans (Eq.symm ((comp_piLift_π _ _ c).trans ?_))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ B.map (componentMap f.unop c).op)
      (limit.lift_π _ (Discrete.mk (mapComponents f.unop c)))).trans ?_)
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (φ.naturality (componentMap f.unop c).op).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    have h : A.componentsPresheaf.map f ≫ Pi.π (fun c ↦ A.obj (op (V'.unop.component c))) c =
        Pi.π (fun c ↦ A.obj (op (V.unop.component c))) (mapComponents f.unop c) ≫
          A.map (componentMap f.unop c).op := limit.lift_π _ (Discrete.mk c)
    exact (congrArg (· ≫ φ.app (op (V'.unop.component c))) h.symm).trans (Category.assoc _ _ _)

/-- The restriction to the components is natural in the presheaf. -/
lemma comp_toComponents {A B : SPsh 𝒮} (φ : A ⟶ B) :
    φ ≫ B.toComponents = A.toComponents ≫ componentsMap φ := by
  refine NatTrans.ext (funext fun V ↦ Pi.hom_ext _ _ fun c ↦ ?_)
  refine (comp_piLift_π _ _ c).trans (Eq.symm ((comp_piLift_π _ _ c).trans ?_))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ.app (op (V.unop.component c)))
    (limit.lift_π _ (Discrete.mk c))).trans ?_)
  exact φ.naturality (V.unop.componentι c).op

/-- If `φ` is an isomorphism over connected schemes, `componentsMap φ` is an isomorphism. -/
lemma isIso_componentsMap {A B : SPsh 𝒮} (φ : A ⟶ B)
    (h : ∀ (V : SmFtSite 𝒮) c, IsIso (φ.app (op (V.component c)))) : IsIso (componentsMap φ) := by
  have (V : (SmFtSite 𝒮)ᵒᵖ) : IsIso ((componentsMap φ).app V) := by
    have := h V.unop
    have e : (componentsMap φ).app V = Limits.Pi.map fun c ↦ φ.app (op (V.unop.component c)) := by
      refine Pi.hom_ext _ _ fun c ↦ (limit.lift_π _ _).trans (Eq.symm ?_)
      exact Limits.Pi.map_π _ _
    rw [e]
    exact (Limits.Pi.mapIso fun c ↦ asIso (φ.app (op (V.unop.component c)))).isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- *A fibrant replacement `R` of `A` maps to `W` injectively on homotopy groups*, for a map
`u : A ⟶ W` to a motivically fibrant presheaf that is an isomorphism over connected schemes. -/
theorem exists_map_of_components {A R W : SPsh 𝒮} (hR : IsMotivicFibrant R)
    (hW : IsMotivicFibrant W) (i : A ⟶ R) (hi : (motivicJ 𝒮).rlp.llp i) (u : A ⟶ W)
    (hu : ∀ (V : SmFtSite 𝒮) c, IsIso (u.app (op (V.component c)))) :
    ∃ l : R ⟶ W, i ≫ l = u ∧ ∀ (V : (SmFtSite 𝒮)ᵒᵖ) (n : ℕ) (x : (R.obj V) _⦋0⦌)
      (y : (W.obj V) _⦋0⦌) [KanComplex (R.obj V)] [KanComplex (W.obj V)]
      (hx : (l.app V).app _ x = y), Function.Injective (KanComplex.π.map (l.app V) hx :
        KanComplex.π (n + 1) (R.obj V) x → KanComplex.π (n + 1) (W.obj V) y) := by
  have := hi _ hW
  have τ : CommSq u i (terminal.from W) (terminal.from R) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have hl : i ≫ τ.lift = u := τ.fac_left
  refine ⟨τ.lift, hl, fun V n x y _ _ hx a b hab ↦ ?_⟩
  have := isIso_componentsMap u hu
  let g : W ⟶ R.componentsPresheaf := W.toComponents ≫ inv (componentsMap u) ≫ componentsMap i
  have hT := hR.kanComplex_componentsPresheaf
  have hg : i ≫ τ.lift ≫ g = i ≫ R.toComponents := by
    rw [← Category.assoc, hl, comp_toComponents i, ← Category.assoc u, comp_toComponents u,
      Category.assoc, IsIso.hom_inv_id_assoc]
  have := isWeakHomotopyEquivalence_app_of_comp_eq hR i hi hT R.toComponents (τ.lift ≫ g)
    hR.isWeakHomotopyEquivalence_toComponents hg V
  refine π_map_injective_of_isWeakHomotopyEquivalence ((τ.lift ≫ g).app V) n
    (rfl : ((τ.lift ≫ g).app V).app _ x = _) ?_
  have hy : (g.app V).app _ y = ((τ.lift ≫ g).app V).app _ x :=
    congrArg ((g.app V).app _) hx.symm
  have e (a : KanComplex.π (n + 1) (R.obj V) x) : KanComplex.π.map ((τ.lift ≫ g).app V) rfl a =
      KanComplex.π.map (g.app V) hy (KanComplex.π.map (τ.lift.app V) hx a) :=
    (KanComplex.π.map_map (τ.lift.app V) hx (g.app V) hy a).symm
  rw [e, e, hab]

end SPsh

open MotSpaceFtOn

/-! ## The comparison map as a map of spaces -/

variable (k) in
/-- *The comparison map `𝔾ₘ^{∧q} ⟶ Q_q`* as a map of simplicial presheaves: a simplex goes to the
section of its first vertex. -/
def gmSmashToModelSPsh (q : ℕ) :
    (MotSpaceFtOn.forget 𝒮).obj (gmSmashFt 𝒮 q) ⟶ gmSmashModelSPsh k q where
  app V :=
    { app n := ((gmSmashFt 𝒮 q).obj V).right.map (IsDiscreteSSet.vertexMap n) ≫
        (gmSmashToModelNat k q).app V
      naturality n m f := by
        ext x
        refine congrArg ((gmSmashToModelNat k q).app V) ?_
        refine (ConcreteCategory.congr_hom
          (((gmSmashFt 𝒮 q).obj V).right.map_comp f (IsDiscreteSSet.vertexMap m)) x).symm.trans ?_
        exact IsDiscreteSSet.map_eq_map _ _ _ }
  naturality V V' f := by
    refine NatTrans.ext (funext fun n ↦ ?_)
    ext x
    refine (congrArg ((gmSmashToModelNat k q).app V') (ConcreteCategory.congr_hom
      (((gmSmashFt 𝒮 q).map f).right.naturality (IsDiscreteSSet.vertexMap n)) x).symm).trans ?_
    exact ConcreteCategory.congr_hom ((gmSmashToModelNat k q).naturality f) _

/-- Over a connected scheme the comparison map is an isomorphism. -/
lemma isIso_gmSmashToModelSPsh_app (q : ℕ) (V : SmFtSite 𝒮) [ConnectedSpace V.scheme] :
    IsIso ((gmSmashToModelSPsh k q).app (op V)) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso (((gmSmashToModelSPsh k q).app (op V)).app n) := by
    refine (isIso_iff_bijective _).2 ?_
    exact (gmSmashToModel_bijective (k := k) (q := q) (V := V)).comp
      (IsDiscreteSSet.bijective (X := ((gmSmashFt 𝒮 q).obj (op V)).right)
        (IsDiscreteSSet.vertexMap n))
  exact NatIso.isIso_of_isIso_app _

/-! ## The homotopy sheaves -/

/-- The homotopy groups of the fibrant replacement of `S^{q,q}` vanish in positive degree. -/
theorem piGrp_gmSmash_eq_one (q n : ℕ) (V : (SmFtSite 𝒮)ᵒᵖ)
    (a : ((motSphereFt 𝒮 0 q).fibrantReplacement.piGrp n).obj V) : a = 1 := by
  let α := (MotSpaceFtOn.forget 𝒮).mapIso (motSphereFtIsoGmSmash (S := 𝒮) q)
  obtain ⟨l, -, hl⟩ := SPsh.exists_map_of_components (W := gmSmashModelSPsh k q)
    (isMotivicFibrant_fibrantReplacement (motSphereFt 𝒮 0 q))
    (isFibrant_gmSmashSpace k q).out _ (SPsh.toFibrantReplacement_mem _)
    (α.hom ≫ gmSmashToModelSPsh k q) fun V c ↦ by
      have := isIso_gmSmashToModelSPsh_app q (V.component c)
      exact inferInstanceAs (IsIso (α.hom.app _ ≫ (gmSmashToModelSPsh k q).app _))
  have : IsDiscreteSSet ((gmSmashModelSPsh k q).obj V) :=
    inferInstanceAs (IsDiscreteSSet
      ((Functor.const SimplexCategoryᵒᵖ).obj ((gmSmashModel k q).obj V)))
  exact hl V n _ _ rfl
    ((subsingleton_π_succ (K := (gmSmashModelSPsh k q).obj V) n _).elim _ _)

variable (k)

/-- *`π_{n+1+w, w}(S^{q,q}) = 0`*: the smash powers of `𝔾ₘ` have no motivic homotopy sheaves in
positive simplicial degree. -/
theorem nonempty_motivicPiGrp_gmSmash (q n w : ℕ) : GrpSheaf.Iso
    (motivicPiGrp (motSphereFt 𝒮 0 q) n w) (AbSheaf.toGrp (ZeroSheaf k)) :=
  nonempty_grpSheafify_iso_zero k fun V ↦ ⟨fun a b ↦
    (gmLoops_iterate_eq_one w (piGrp_gmSmash_eq_one q n) V a).trans
      (gmLoops_iterate_eq_one w (piGrp_gmSmash_eq_one q n) V b).symm⟩

end AtlasOfSpheres

end
