import AtlasOfSpheres.Theory.Motivic.GmClopen
import AtlasOfSpheres.Theory.Motivic.MotivicFlasque

/-!
# The constant sheaf of a Kan complex is motivically fibrant

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For a simplicial set `K` let `C(-, K)` be the simplicial presheaf `V ↦ (n ↦ C(V, K_n))` of locally
constant functions on the smooth schemes of finite type over a field. If `K` is a nonempty Kan
complex, `C(-, K)` is flasque (`SPsh.IsFlasque`), so motivically fibrant. The point is the Kan
condition for the restriction `C(V, K) ⟶ C(U ×_X V, K)` of a distinguished square:

* a horn in `C(V, K)` is a locally constant family of horns in `K`, since a horn has finitely many
  faces (`isLocallyConstant_horn`);
* a given filler over the open part extends to a locally constant family of simplices on `V`
  (`locallyConstantPresheaf.surjective_map_wv`);
* where the extended simplex does not fill the horn, it is replaced by a filler that depends only on
  the horn, so the family stays locally constant (`exists_horn_filler`).

For `K` a model of `K(A, n)` this contains the vanishing of the Nisnevich cohomology of smooth
schemes with constant coefficients in positive degrees.

## Main results

* `constantSPsh k K`: the simplicial presheaf `C(-, K)`; `constantSPsh.eval`: its values at points.
* `isFlasque_constantSPsh`, `isMotivicFibrant_constantSPsh`.
* `constantSPsh.isIso_map_gmUnit`: restriction along the unit section `V ⟶ 𝔾ₘ × V` is an
  isomorphism on `C(-, K)`.

## Generality

Smooth schemes of finite type over any field, any nonempty Kan complex in the universe of the field.

## References

None was read for this file; the argument is ours.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra SSet
  SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

variable (k : Type u) [Field k] (K : SSet.{u})

local notation "𝒮" => Spec (CommRingCat.of k)

/-- *The simplicial presheaf `V ↦ C(V, K)` of locally constant functions* with values in a
simplicial set `K`. -/
def constantSPsh : SPsh 𝒮 where
  obj V :=
    { obj n := LocallyConstant V.unop.obj.left (K.obj n)
      map f := TypeCat.ofHom (LocallyConstant.map (K.map f))
      map_id n := by
        ext s x
        exact ConcreteCategory.congr_hom (K.map_id n) (show K.obj n from s x)
      map_comp f g := by
        ext s x
        exact ConcreteCategory.congr_hom (K.map_comp f g) (show K.obj _ from s x) }
  map f :=
    { app n := (locallyConstantPresheaf 𝒮 (K.obj n)).map f
      naturality _ _ _ := rfl }
  map_id V :=
    NatTrans.ext (funext fun n ↦ (locallyConstantPresheaf 𝒮 (K.obj n)).map_id V)
  map_comp f g :=
    NatTrans.ext (funext fun n ↦ (locallyConstantPresheaf 𝒮 (K.obj n)).map_comp f g)

namespace constantSPsh

variable {k K} {V : (SmFtSite (Spec (CommRingCat.of k)))ᵒᵖ}

/-- The value of a locally constant function at a point. -/
def eval (v : V.unop.obj.left) : (constantSPsh k K).obj V ⟶ K where
  app n := TypeCat.ofHom fun s ↦ (show LocallyConstant V.unop.obj.left (K.obj n) from s) v
  naturality _ _ _ := rfl

/-- Two maps to `C(V, K)` are equal if their values at all points are. -/
lemma hom_ext {X : SSet.{u}} {f g : X ⟶ (constantSPsh k K).obj V}
    (h : ∀ v, f ≫ eval v = g ≫ eval v) : f = g := by
  refine NatTrans.ext (funext fun n ↦ ?_)
  ext x
  exact LocallyConstant.ext fun v ↦ ConcreteCategory.congr_hom (NatTrans.congr_app (h v) n) x

/-- *A horn in `C(V, K)` is a locally constant family of horns in `K`.* -/
lemma isLocallyConstant_horn {n : ℕ} {i : Fin (n + 2)}
    (a : (Λ[n + 1, i] : SSet.{u}) ⟶ (constantSPsh k K).obj V) :
    IsLocallyConstant fun v : V.unop.obj.left ↦ a ≫ eval v := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro v
  have h (j : Fin (n + 2)) : ∀ᶠ y in nhds v, ∀ hj : j ≠ i,
      (a ≫ eval y).app _ (horn.face i j hj) = (a ≫ eval v).app _ (horn.face i j hj) := by
    by_cases hj : j = i
    · exact .of_forall fun y hj' ↦ (hj' hj).elim
    · let s : LocallyConstant V.unop.obj.left (K _⦋n⦌) := a.app _ (horn.face i j hj)
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 s.isLocallyConstant v] with y hy _
      exact hy
  filter_upwards [Filter.eventually_all.2 h] with y hy
  exact horn.hom_ext _ _ hy

variable [KanComplex K]

/-- *Fillers of horns in `C(V, K)`.* A horn `a` has a filler that agrees with a given simplex `x` at
each point where `x` fills `a`. -/
lemma exists_horn_filler {n : ℕ} {i : Fin (n + 2)}
    (a : (Λ[n + 1, i] : SSet.{u}) ⟶ (constantSPsh k K).obj V)
    (x : LocallyConstant V.unop.obj.left (K _⦋n + 1⦌)) :
    ∃ z : Δ[n + 1] ⟶ (constantSPsh k K).obj V, Λ[n + 1, i].ι ≫ z = a ∧
      ∀ v, Λ[n + 1, i].ι ≫ yonedaEquiv.symm (x v) = a ≫ eval v →
        z ≫ eval v = yonedaEquiv.symm (x v) := by
  classical
  choose F hF using fun h : (Λ[n + 1, i] : SSet.{u}) ⟶ K ↦ KanComplex.hornFilling h
  let G (p : ((Λ[n + 1, i] : SSet.{u}) ⟶ K) × K _⦋n + 1⦌) : K _⦋n + 1⦌ :=
    if Λ[n + 1, i].ι ≫ yonedaEquiv.symm p.2 = p.1 then p.2 else yonedaEquiv (F p.1)
  have hG (p) : Λ[n + 1, i].ι ≫ yonedaEquiv.symm (G p) = p.1 := by
    by_cases h : Λ[n + 1, i].ι ≫ yonedaEquiv.symm p.2 = p.1
    · rw [show G p = p.2 from ite_eq_left h, h]
    · rw [show G p = yonedaEquiv (F p.1) from ite_eq_right h, Equiv.symm_apply_apply, ← hF]
  let t : LocallyConstant V.unop.obj.left (K _⦋n + 1⦌) :=
    ⟨fun v ↦ G (a ≫ eval v, x v),
      ((isLocallyConstant_horn a).prodMk x.isLocallyConstant).comp G⟩
  let z : Δ[n + 1] ⟶ (constantSPsh k K).obj V := yonedaEquiv.symm t
  have hz (v) : z ≫ eval v = yonedaEquiv.symm (G (a ≫ eval v, x v)) := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact congrArg ((eval v).app _) (yonedaEquiv.apply_symm_apply t)
  refine ⟨z, hom_ext fun v ↦ ?_, fun v hv ↦ ?_⟩
  · rw [Category.assoc, hz, hG]
  · rw [hz, show G (a ≫ eval v, x v) = x v from ite_eq_left hv]

variable [Nonempty (K _⦋0⦌)]

omit [KanComplex K] in
/-- A simplicial set with a vertex has simplices in every degree. -/
lemma nonempty_obj (n : SimplexCategoryᵒᵖ) : Nonempty (K.obj n) :=
  ⟨K.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (Classical.arbitrary _)⟩

omit [Nonempty (K _⦋0⦌)] in
/-- *A restriction `C(V, K) ⟶ C(W, K)` that is onto in each degree is a Kan fibration.* -/
lemma fibration_map {W : (SmFtSite 𝒮)ᵒᵖ} (f : V ⟶ W)
    (hf : ∀ n, Function.Surjective (((constantSPsh k K).map f).app n)) :
    Fibration ((constantSPsh k K).map f) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨x, hx⟩ := hf _ (yonedaEquiv b)
  let x' : LocallyConstant V.unop.obj.left (K _⦋n + 1⦌) := x
  have hb (w : W.unop.obj.left) : yonedaEquiv.symm (x' (f.unop.hom.left w)) = b ≫ eval w := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_comp, ← hx]
    rfl
  obtain ⟨z, hz, hz'⟩ := exists_horn_filler a x'
  refine ⟨⟨{ l := z, fac_left := hz, fac_right := hom_ext fun w ↦ ?_ }⟩⟩
  have hw := hz' (f.unop.hom.left w) (by
    rw [hb, ← Category.assoc, ← sq.w, Category.assoc]
    rfl)
  exact (Category.assoc _ _ _).trans (Eq.trans hw (hb w))

/-- The locally constant functions with values in a Kan complex form a Kan complex. -/
instance : KanComplex ((constantSPsh k K).obj V) := by
  have := nonempty_obj (K := K)
  refine (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2 ?_)
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨z, hz, -⟩ := exists_horn_filler a (.const _ (Classical.arbitrary _))
  exact ⟨⟨{ l := z, fac_left := hz, fac_right := terminalIsTerminal.hom_ext _ _ }⟩⟩

omit [KanComplex K] [Nonempty (K _⦋0⦌)] in
/-- *Restriction along the unit section `V ⟶ 𝔾ₘ × V` is an isomorphism on `C(-, K)`.* -/
theorem isIso_map_gmUnit (V : SmFtSite 𝒮) :
    IsIso ((constantSPsh k K).map ((SmFtSite.gmUnit 𝒮).app V).op) := by
  have (n : SimplexCategoryᵒᵖ) :
      IsIso (((constantSPsh k K).map ((SmFtSite.gmUnit 𝒮).app V).op).app n) := by
    refine (isIso_iff_bijective _).2 ⟨locallyConstantPresheaf.injective_map_gmUnit V, fun s ↦
      ⟨(locallyConstantPresheaf 𝒮 (K.obj n)).map ((SmFtSite.gmProj 𝒮).app V).op s, ?_⟩⟩
    refine (ConcreteCategory.congr_hom ((locallyConstantPresheaf 𝒮 (K.obj n)).map_comp
      ((SmFtSite.gmProj 𝒮).app V).op ((SmFtSite.gmUnit 𝒮).app V).op) s).symm.trans ?_
    rw [← op_comp, SmFtSite.gmUnit_gmProj]
    exact ConcreteCategory.congr_hom ((locallyConstantPresheaf 𝒮 (K.obj n)).map_id _) s
  exact NatIso.isIso_of_isIso_app _

end constantSPsh

variable {k K} [KanComplex K] [Nonempty (K _⦋0⦌)]

/-- *`C(-, K)` is flasque and `𝔸¹`-invariant.* -/
theorem isFlasque_constantSPsh : (constantSPsh k K).IsFlasque where
  kan V := inferInstance
  empty V hV := by
    have := constantSPsh.nonempty_obj (K := K)
    have hu (n) : Unique (((constantSPsh k K).obj (op V)).obj n) :=
      { default := (.const _ (Classical.arbitrary _) : LocallyConstant V.obj.left (K.obj n))
        uniq := fun s ↦ LocallyConstant.ext fun x ↦ hV.elim x }
    have hT : IsTerminal ((constantSPsh k K).obj (op V)) :=
      IsTerminal.ofUniqueHom
        (fun X ↦
          { app n := TypeCat.ofHom fun _ ↦ (hu n).default
            naturality _ n _ := by
              ext
              exact ((hu n).uniq _).trans ((hu n).uniq _).symm })
        fun X m ↦ by
          ext n x
          exact (hu n).uniq _
    have : IsIso (stdSimplex.isTerminalObj₀.from ((constantSPsh k K).obj (op V))) :=
      isIso_of_isTerminal hT stdSimplex.isTerminalObj₀ _
    exact (isWeaklyContractible_iff_isWeakHomotopyEquivalence
      (stdSimplex.isTerminalObj₀.from _)).2 inferInstance
  square D := .of_forall_isPullback_app fun n ↦ locallyConstantPresheaf.isPullback D
  fibration D := constantSPsh.fibration_map _ fun n ↦
    have := constantSPsh.nonempty_obj (K := K) n
    locallyConstantPresheaf.surjective_map_wv D
  affineLine U := by
    have (n : SimplexCategoryᵒᵖ) : IsIso (((constantSPsh k K).map U.affineLineπ.op).app n) :=
      locallyConstantPresheaf.isIso_map_affineLineπ U
    have : IsIso ((constantSPsh k K).map U.affineLineπ.op) := NatIso.isIso_of_isIso_app _
    infer_instance

/-- *The constant sheaf of a nonempty Kan complex is motivically fibrant*, over a field. -/
theorem isMotivicFibrant_constantSPsh : (constantSPsh k K).IsMotivicFibrant :=
  isFlasque_constantSPsh.isMotivicFibrant

end AtlasOfSpheres

end
