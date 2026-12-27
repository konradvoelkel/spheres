import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteFactorization
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# The codiscrete simplicial set on a set, and the line in it

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `codiscrete A`: the simplicial set with `n`-simplices all maps `[n] ⟶ A`, that is the nerve of
  the groupoid with objects `A` and one arrow between any two. For `A` not empty it is a
  contractible Kan complex: `codiscrete A ⟶ Δ[0]` lifts against every monomorphism, because a map to
  `codiscrete A` is a function on vertices (`rlp_codiscrete`).
* `line`: the simplicial subset of `codiscrete ℤ` of the monotone maps `[n] ⟶ ℤ` with values in
  `{m, m + 1}` for some `m`, a chain of intervals. It is weakly contractible
  (`isWeaklyContractible_line`): a finite simplicial set maps to a segment
  `[a, a + N]`, and `(s, t) ↦ min (s, a + N + t)` contracts the segment `[a, a + N + 1]` to
  `[a, a + N]`.

## Generality

Any universe; the integers are lifted to it.

## References

None was read for this file.
-/

universe u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SSet
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace AtlasOfSpheres

/-! ## The codiscrete simplicial set -/

/-- *The codiscrete simplicial set on `A`*: an `n`-simplex is a map `[n] ⟶ A`. -/
def codiscrete (A : Type u) : SSet.{u} where
  obj n := Fin (n.unop.len + 1) → A
  map f := TypeCat.ofHom fun s ↦ s ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

variable {A : Type u}

/-- The value of a simplex at `j` is its restriction to the vertex `j`. -/
lemma codiscrete_apply {n : SimplexCategoryᵒᵖ} (s : (codiscrete A).obj n)
    (j : Fin (n.unop.len + 1)) :
    (codiscrete A).map (SimplexCategory.const ⦋0⦌ n.unop j).op s = fun _ ↦ s j := rfl

/-- The map to `codiscrete A` given by a function on the vertices. -/
def codiscreteLift {X : SSet.{u}} (g : X _⦋0⦌ → A) : X ⟶ codiscrete A where
  app n := TypeCat.ofHom fun x j ↦ g (X.map (SimplexCategory.const ⦋0⦌ n.unop j).op x)
  naturality m n f := by
    ext x
    funext j
    refine congrArg g ?_
    refine (ConcreteCategory.congr_hom (X.map_comp f (SimplexCategory.const ⦋0⦌ n.unop j).op)
      x).symm.trans (congrArg (fun t ↦ X.map t x) (Quiver.Hom.unop_inj ?_))
    ext : 3
    rfl

/-- A map to `codiscrete A` is given by its values on vertices. -/
lemma codiscrete_app_apply {X : SSet.{u}} (f : X ⟶ codiscrete A) {n : SimplexCategoryᵒᵖ}
    (x : X.obj n) (j : Fin (n.unop.len + 1)) :
    f.app n x j = f.app (op ⦋0⦌) (X.map (SimplexCategory.const ⦋0⦌ n.unop j).op x) 0 :=
  (congrFun (ConcreteCategory.congr_hom
    (f.naturality (SimplexCategory.const ⦋0⦌ n.unop j).op) x) 0).symm

/-- Two maps to `codiscrete A` that agree on vertices are equal. -/
lemma codiscrete_hom_ext {X : SSet.{u}} {f g : X ⟶ codiscrete A}
    (h : ∀ x : X _⦋0⦌, f.app (op ⦋0⦌) x 0 = g.app (op ⦋0⦌) x 0) : f = g := by
  ext n x
  funext j
  exact (codiscrete_app_apply f x j).trans ((h _).trans (codiscrete_app_apply g x j).symm)

/-- `codiscrete A ⟶ Δ[0]` is a trivial fibration for `A` not empty. -/
theorem rlp_codiscrete [Nonempty A] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (stdSimplex.isTerminalObj₀.from (codiscrete A)) := by
  intro X Y i hi
  have : Mono i := hi
  refine ⟨fun {a b} _ ↦ ?_⟩
  have hi' : Function.Injective (i.app (op ⦋0⦌)) :=
    (CategoryTheory.mono_iff_injective _).1 inferInstance
  refine ⟨⟨codiscreteLift (Function.extend (i.app (op ⦋0⦌)) (fun x ↦ a.app (op ⦋0⦌) x 0)
    fun _ ↦ Classical.arbitrary A), ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  refine codiscrete_hom_ext fun x ↦ ?_
  let g := Function.extend (i.app (op ⦋0⦌)) (fun x ↦ a.app (op ⦋0⦌) x 0)
    fun _ ↦ Classical.arbitrary A
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  have h' : Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (i.app (op ⦋0⦌) x) = i.app (op ⦋0⦌) x := by
    rw [h]
    exact ConcreteCategory.congr_hom (Y.map_id (op ⦋0⦌)) _
  exact (congrArg g h').trans (hi'.extend_apply _ _ x)

/-- A codiscrete simplicial set on a nonempty set is a Kan complex. -/
instance [Nonempty A] : KanComplex (codiscrete A) := by
  have : Fibration (stdSimplex.isTerminalObj₀.from (codiscrete A)) :=
    (modelCategoryQuillen.fibration_iff _).2
      (MorphismProperty.antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ rlp_codiscrete)
  have : IsFibrant (Δ[0] : SSet.{u}) := by
    rw [isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀]
    infer_instance
  exact isFibrant_of_fibration (stdSimplex.isTerminalObj₀.from (codiscrete A))

/-- A codiscrete simplicial set on a nonempty set is weakly contractible. -/
instance [Nonempty A] : IsWeaklyContractible (codiscrete A) :=
  (isWeaklyContractible_iff_isWeakHomotopyEquivalence _).2
    (isWeakHomotopyEquivalence_of_rlp_monomorphisms rlp_codiscrete)

/-! ## Segments and the line -/

/-- The integers in the universe `u`. -/
abbrev IntU : Type u := ULift.{u} ℤ

/-- The simplices of the line: monotone, and the values differ by at most `1`. -/
def IsStep {n : ℕ} (s : Fin (n + 1) → IntU.{u}) : Prop :=
  ∀ i j, i ≤ j → (s i).down ≤ (s j).down ∧ (s j).down ≤ (s i).down + 1

/-- *The line*: the chain of intervals `[m, m + 1]` in `codiscrete ℤ`. -/
def line : (codiscrete IntU.{u}).Subcomplex where
  obj n := {s | IsStep (n := n.unop.len) s}
  map f _ hs _ _ hij := hs _ _ (f.unop.toOrderHom.monotone hij)

/-- *The segment `[a, a + N]`* of the line. -/
def segment (a : ℤ) (N : ℕ) : (codiscrete IntU.{u}).Subcomplex where
  obj n := {s | IsStep (n := n.unop.len) s ∧ ∀ i, a ≤ (s i).down ∧ (s i).down ≤ a + N}
  map f _ hs := ⟨fun _ _ hij ↦ hs.1 _ _ (f.unop.toOrderHom.monotone hij), fun _ ↦ hs.2 _⟩

/-- A segment lies in the line. -/
lemma segment_le_line (a : ℤ) (N : ℕ) : segment.{u} a N ≤ line := fun _ _ h ↦ h.1

/-- A segment lies in the next longer one. -/
lemma segment_le_succ (a : ℤ) (N : ℕ) : segment.{u} a N ≤ segment a (N + 1) := fun _ _ h ↦
  ⟨h.1, fun i ↦ ⟨(h.2 i).1, by have := (h.2 i).2; push_cast; omega⟩⟩

/-- The retraction of a segment onto the next shorter one. -/
def segmentRetract (a : ℤ) (N : ℕ) :
    (segment.{u} a (N + 1) : SSet.{u}) ⟶ (segment.{u} a N : SSet.{u}) where
  app n := TypeCat.ofHom fun s ↦ ⟨fun i ↦ ⟨min (s.val i).down (a + N)⟩, by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have := s.property.1 i j hij
      dsimp only
      omega
    · have := s.property.2 i
      dsimp only
      omega⟩
  naturality _ _ _ := rfl

/-- The homotopy `(s, t) ↦ min (s, a + N + t)`. -/
def segmentHomotopy (a : ℤ) (N : ℕ) :
    (segment.{u} a (N + 1) : SSet.{u}) ⊗ Δ[1] ⟶ (segment.{u} a (N + 1) : SSet.{u}) where
  app n := TypeCat.ofHom fun x ↦
    ⟨fun i ↦ ⟨min (x.1.val i).down (a + N + ((stdSimplex.objEquiv x.2).toOrderHom i : ℕ))⟩, by
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · have h := x.1.property.1 i j hij
        have ht : ((stdSimplex.objEquiv x.2).toOrderHom i : ℕ) ≤
          (stdSimplex.objEquiv x.2).toOrderHom j :=
            (stdSimplex.objEquiv x.2).toOrderHom.monotone hij
        have hj := ((stdSimplex.objEquiv x.2).toOrderHom j).isLt
        have h2 := x.1.property.2 j
        push_cast at h2
        dsimp only [SimplexCategory.len_mk] at hj ⊢
        omega
      · have h2 := x.1.property.2 i
        dsimp only
        omega⟩
  naturality _ _ _ := rfl

/-- A segment is weakly contractible. -/
instance isWeaklyContractible_segment (a : ℤ) (N : ℕ) :
    IsWeaklyContractible (segment.{u} a N : SSet.{u}) := by
  induction N with
  | zero =>
    let x : (segment.{u} a 0 : SSet.{u}) _⦋0⦌ :=
      ⟨fun _ ↦ ⟨a⟩, fun _ _ _ ↦ ⟨le_rfl, by dsimp only; omega⟩, fun _ ↦ ⟨le_rfl, by simp⟩⟩
    refine .of_homotopy (x := x) (.ofEq ?_)
    ext n s
    refine funext fun i ↦ ULift.down_injective ?_
    have := s.property.2 i
    change a = (s.val i).down
    push_cast at this
    omega
  | succ N ih =>
    have : IsWeakHomotopyEquivalence (segmentRetract.{u} a N) := by
      refine .of_homotopy _ (g := Subcomplex.homOfLE (segment_le_succ a N))
        ⟨segmentHomotopy a N, ?_, ?_, ?_⟩ (.ofEq ?_)
      · ext n s
        refine funext fun i ↦ ULift.down_injective ?_
        change min (s.val i).down (a + N + ((0 : ℕ) : ℤ)) = min (s.val i).down (a + N)
        simp
      · ext n s
        refine funext fun i ↦ ULift.down_injective ?_
        change min (s.val i).down (a + N + ((1 : ℕ) : ℤ)) = (s.val i).down
        have := (s.property.2 i).2
        push_cast at this ⊢
        omega
      · ext n x
        exact x.1.property.elim
      · ext n s
        refine funext fun i ↦ ULift.down_injective ?_
        change min (s.val i).down (a + N) = (s.val i).down
        have := (s.property.2 i).2
        omega
    exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (segmentRetract.{u} a N)).2 ih

/-- *The line is weakly contractible.* -/
instance isWeaklyContractible_line : IsWeaklyContractible (line.{u} : SSet.{u}) := by
  refine isWeaklyContractible_iff_forall_finite_exists_comp_eq.2 fun X _ f ↦ ?_
  let g (x : X _⦋0⦌) : ℤ := ((f.app _ x).val 0).down
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ x, |g x| ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun x ↦ (g x).natAbs).bddAbove
    refine ⟨M, fun x ↦ ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hM ⟨x, rfl⟩
  have h (n) (x : X.obj n) : (f.app n x).val ∈ (segment.{u} (-M) (2 * M)).obj n := by
    refine ⟨(f.app n x).property, fun i ↦ ?_⟩
    have e := codiscrete_app_apply (f ≫ line.ι) x i
    have h := abs_le.1 (hM (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x))
    have e' : ((f.app n x).val i).down = g (X.map (SimplexCategory.const ⦋0⦌ n.unop i).op x) :=
      congrArg ULift.down e
    push_cast
    omega
  exact ⟨_, isWeaklyContractible_segment (-M) (2 * M),
    { app n := TypeCat.ofHom fun x ↦ ⟨_, h n x⟩
      naturality m n φ := by
        ext x
        exact Subtype.ext (congrArg (fun y : line.toSSet.obj n ↦ y.val)
          (ConcreteCategory.congr_hom (f.naturality φ) x)) },
    Subcomplex.homOfLE (segment_le_line _ _), rfl⟩

end AtlasOfSpheres

end
