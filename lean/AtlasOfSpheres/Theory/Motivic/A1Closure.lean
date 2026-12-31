import AtlasOfSpheres.Theory.Motivic.SequentialUnion
import AtlasOfSpheres.Theory.Motivic.MotivicCotensor

/-!
# Coproducts and tensors of A¹-equivalences

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

* `isA1Equiv_sigmaMap`: a small coproduct of A¹-equivalences is an A¹-equivalence.
* `isA1Equiv_tensor`: the tensor of an A¹-equivalence with a simplicial set is an A¹-equivalence.

Both follow from one description of A¹-equivalences (`nonempty_zigzag`): an A¹-equivalence is joined
to maps of two kinds, those with the left lifting property of `J` and the objectwise anodyne
ones, and each kind is stable under coproducts and tensors.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite
  HomotopicalAlgebra SSet

noncomputable section

namespace AtlasOfSpheres.SPsh

variable {S : Scheme.{u}}

variable (S) in
/-- The maps that are anodyne on every scheme. -/
def objectwiseAnodyne : MorphismProperty (SPsh S) := fun _ _ f ↦
  ∀ V, anodyneExtensions (f.app V)

lemma isA1Equiv_of_objectwiseAnodyne {X Y : SPsh S} {f : X ⟶ Y} (h : objectwiseAnodyne S f) :
    IsA1Equiv f :=
  isA1Equiv_of_objectwise f fun V ↦ (h V).isWeakHomotopyEquivalence

/-- The ends of a cylinder are objectwise anodyne. -/
lemma objectwiseAnodyne_cylι (A : SPsh S) (i : Fin 2) : objectwiseAnodyne S (cylι A i) := by
  intro V
  have : IsIso (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) :=
    ⟨⟨(CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
        stdSimplex.isTerminalObj₀).inv,
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _,
      stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  have e : (cylι A i).app V = (ρ_ (A.obj V)).inv ≫
      A.obj V ◁ (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u})) ≫
        A.obj V ◁ (stdSimplex.δ i : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    congrArg ((ρ_ (A.obj V)).inv ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _)
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ (.of_isIso _) (MorphismProperty.comp_mem _ _ _
    (.of_isIso _) ((anodyneExtensions_δ i).whiskerLeft (A.obj V)))

/-- The inclusion of the target in the mapping cylinder is objectwise anodyne. -/
lemma objectwiseAnodyne_mapCylInr {A B : SPsh S} (s : A ⟶ B) :
    objectwiseAnodyne S (mapCylInr s) := fun V ↦ by
  have h : anodyneExtensions (((evaluation (SmFtSite S)ᵒᵖ SSet.{u}).obj V).map (cylι A 1)) :=
    objectwiseAnodyne_cylι A 1 V
  exact MorphismProperty.of_isPushout ((isPushout_mapCyl s).map ((evaluation _ _).obj V)).flip h

/-- *The zigzag of an A¹-equivalence* `f : X ⟶ Y`. -/
structure Zigzag {X Y : SPsh S} (f : X ⟶ Y) where
  /-- The cylinder. -/
  C : SPsh S
  /-- The fibrant replacement of the source. -/
  R : SPsh S
  /-- The common target. -/
  K : SPsh S
  /-- The source in the cylinder. -/
  e : X ⟶ C
  /-- The projection. -/
  p : C ⟶ Y
  /-- The target in the cylinder. -/
  c : Y ⟶ C
  /-- The source in its replacement. -/
  a : X ⟶ R
  /-- The replacement in the common target. -/
  b : R ⟶ K
  /-- The cylinder in the common target. -/
  d : C ⟶ K
  ep : e ≫ p = f
  cp : c ≫ p = 𝟙 Y
  ed : e ≫ d = a ≫ b
  ha : (motivicJ S).rlp.llp a
  hd : (motivicJ S).rlp.llp d
  hb : objectwiseAnodyne S b
  hc : objectwiseAnodyne S c

lemma Zigzag.isA1Equiv {X Y : SPsh S} {f : X ⟶ Y} (z : Zigzag f) : IsA1Equiv f := by
  have h₁ : IsA1Equiv z.e := (isA1Equiv_of_llp z.hd).of_postcomp (by
    rw [z.ed]
    exact (isA1Equiv_of_llp z.ha).comp (isA1Equiv_of_objectwiseAnodyne z.hb))
  have h₂ : IsA1Equiv z.p := (isA1Equiv_of_objectwiseAnodyne z.hc).of_precomp (by
    rw [z.cp]
    exact isA1Equiv_of_isIso _)
  rw [← z.ep]
  exact h₁.comp h₂

/-- The sequence that has a given map as its first transition map. -/
def seqObj {X C : SPsh S} (_ : X ⟶ C) (n : ℕ) : SPsh S := Nat.casesOn n X fun _ ↦ C

/-- The transition maps. -/
def seqMap {X C : SPsh S} (e : X ⟶ C) (n : ℕ) : seqObj e n ⟶ seqObj e (n + 1) :=
  Nat.casesOn n e fun _ ↦ 𝟙 C

open Sequence in
/-- An A¹-equivalence has a zigzag. -/
theorem nonempty_zigzag {X Y : SPsh S} {f : X ⟶ Y} (h : IsA1Equiv f) : Nonempty (Zigzag f) := by
  have hc := objectwiseAnodyne_mapCylInr f
  have hp : IsA1Equiv (mapCylπ f) := (isA1Equiv_of_objectwiseAnodyne hc).of_precomp (by
    rw [mapCylInr_π]
    exact isA1Equiv_of_isIso _)
  have he : IsA1Equiv (mapCylι f) := hp.of_postcomp (by rwa [mapCylι_π])
  let F := seqMap (mapCylι f)
  have hF (n : ℕ) (V : (SmFtSite S)ᵒᵖ) : Mono ((F n).app V) := by
    cases n with
    | zero => exact mono_mapCylι_app f V
    | succ n => exact inferInstanceAs (Mono (𝟙 _))
  have hF' (n : ℕ) : IsA1Equiv (F n) := by
    cases n with
    | zero => exact he
    | succ n => exact isA1Equiv_of_isIso (𝟙 _)
  exact ⟨{
    C := mapCyl f
    R := (stage F 0).R
    K := (stage F 1).R
    e := mapCylι f
    p := mapCylπ f
    c := mapCylInr f
    a := (stage F 0).r
    b := (stage F 0).map F
    d := (stage F 1).r
    ep := mapCylι_π f
    cp := mapCylInr_π f
    ed := (stage F 0).w F
    ha := (stage F 0).llp
    hd := (stage F 1).llp
    hb := anodyne_map hF hF' 0
    hc := hc }⟩

/-! ## Coproducts -/

lemma objectwiseAnodyne_sigmaMap {ι : Type u} {X Y : ι → SPsh S} {f : ∀ i, X i ⟶ Y i}
    (h : ∀ i, objectwiseAnodyne S (f i)) : objectwiseAnodyne S (Limits.Sigma.map f) := fun V ↦ by
  have := MorphismProperty.colimMap
    (W := anodyneExtensions.{u}.inverseImage ((evaluation (SmFtSite S)ᵒᵖ SSet.{u}).obj V))
    (Discrete.natTrans (F := Discrete.functor X) (G := Discrete.functor Y) fun i ↦ f i.as)
    fun i ↦ h i.as V
  exact this

/-- *A small coproduct of A¹-equivalences is an A¹-equivalence.* -/
theorem isA1Equiv_sigmaMap {ι : Type u} {X Y : ι → SPsh S} {f : ∀ i, X i ⟶ Y i}
    (h : ∀ i, IsA1Equiv (f i)) : IsA1Equiv (Limits.Sigma.map f) := by
  let z (i : ι) : Zigzag (f i) := (nonempty_zigzag (h i)).some
  have hs {X' Y' : ι → SPsh S} {g : ∀ i, X' i ⟶ Y' i} (hg : ∀ i, (motivicJ S).rlp.llp (g i)) :
      (motivicJ S).rlp.llp (Limits.Sigma.map g) :=
    MorphismProperty.colimMap (W := (motivicJ S).rlp.llp)
      (Discrete.natTrans (F := Discrete.functor X') (G := Discrete.functor Y') fun i ↦ g i.as)
      fun i ↦ hg i.as
  exact Zigzag.isA1Equiv {
    C := ∐ fun i ↦ (z i).C
    R := ∐ fun i ↦ (z i).R
    K := ∐ fun i ↦ (z i).K
    e := Limits.Sigma.map fun i ↦ (z i).e
    p := Limits.Sigma.map fun i ↦ (z i).p
    c := Limits.Sigma.map fun i ↦ (z i).c
    a := Limits.Sigma.map fun i ↦ (z i).a
    b := Limits.Sigma.map fun i ↦ (z i).b
    d := Limits.Sigma.map fun i ↦ (z i).d
    ep := Limits.Sigma.hom_ext _ _ fun i ↦ by simp [reassoc_of% (z i).ep]
    cp := Limits.Sigma.hom_ext _ _ fun i ↦ by simp [reassoc_of% (z i).cp]
    ed := Limits.Sigma.hom_ext _ _ fun i ↦ by simp [reassoc_of% (z i).ed]
    ha := hs fun i ↦ (z i).ha
    hd := hs fun i ↦ (z i).hd
    hb := objectwiseAnodyne_sigmaMap fun i ↦ (z i).hb
    hc := objectwiseAnodyne_sigmaMap fun i ↦ (z i).hc }

/-! ## Tensors with a simplicial set -/

/-- The cotensor with the empty simplicial set is terminal. -/
def isTerminalCotensorBot (K : SSet.{u}) (Z : SPsh S) : IsTerminal
    (((cotensor S).obj (op ((⊥ : K.Subcomplex) : SSet.{u}))).obj Z) :=
  IsTerminal.ofUniqueHom (fun A ↦ ((cotensorAdjunction₂ S).adj _).homEquiv A Z
    { app V := { app n := TypeCat.ofHom fun x ↦ x.1.2.elim
                 naturality n m f := by
                  refine ConcreteCategory.hom_ext _ _ fun x ↦ x.1.2.elim }
      naturality V W f := by
        refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ x.1.2.elim) })
    fun A m ↦ (((cotensorAdjunction₂ S).adj _).homEquiv A Z).symm.injective
      (NatTrans.ext (funext fun V ↦ NatTrans.ext (funext fun n ↦
        ConcreteCategory.hom_ext _ _ fun x ↦ x.1.2.elim)))

/-- The cotensor of a map with the right lifting property has it. -/
lemma rlp_cotensor_map (K : SSet.{u}) {X Y : SPsh S} {p : X ⟶ Y} (hp : (motivicJ S).rlp p) :
    (motivicJ S).rlp (((cotensor S).obj (op K)).map p) := by
  let i := (⊥ : K.Subcomplex).ι
  have hX := isTerminalCotensorBot K X
  have hY := isTerminalCotensorBot K Y
  have : IsIso (((cotensor S).obj (op ((⊥ : K.Subcomplex) : SSet.{u}))).map p) :=
    isIso_of_isTerminal hX hY _
  let sq : (cotensor S).PullbackObjObj i p :=
    { pt := ((cotensor S).obj (op K)).obj Y
      fst := hX.from _
      snd := 𝟙 _
      isPullback := (IsPullback.of_vert_isIso ⟨hY.hom_ext _ _⟩)
      π := ((cotensor S).obj (op K)).map p
      π_fst := hX.hom_ext _ _
      π_snd := Category.comp_id _ }
  exact rlp_cotensor_π hp i sq

/-- *The tensor of an A¹-equivalence with a simplicial set is an A¹-equivalence.* -/
theorem isA1Equiv_tensor (K : SSet.{u}) {X Y : SPsh S} {f : X ⟶ Y} (h : IsA1Equiv f) :
    IsA1Equiv (((tensorBifunctor S).obj K).map f) := by
  obtain ⟨z⟩ := nonempty_zigzag h
  let T := (tensorBifunctor S).obj K
  have hl {X' Y' : SPsh S} {g : X' ⟶ Y'} (hg : (motivicJ S).rlp.llp g) :
      (motivicJ S).rlp.llp (T.map g) := fun _ _ p hp ↦
    (((cotensorAdjunction₂ S).adj K).hasLiftingProperty_iff g p).2 (hg _ (rlp_cotensor_map K hp))
  have ho {X' Y' : SPsh S} {g : X' ⟶ Y'} (hg : objectwiseAnodyne S g) :
      objectwiseAnodyne S (T.map g) := fun V ↦ (hg V).whiskerLeft K
  exact Zigzag.isA1Equiv {
    C := T.obj z.C
    R := T.obj z.R
    K := T.obj z.K
    e := T.map z.e
    p := T.map z.p
    c := T.map z.c
    a := T.map z.a
    b := T.map z.b
    d := T.map z.d
    ep := by rw [← T.map_comp, z.ep]
    cp := by rw [← T.map_comp, z.cp, T.map_id]
    ed := by rw [← T.map_comp, z.ed, T.map_comp]
    ha := hl z.ha
    hd := hl z.hd
    hb := ho z.hb
    hc := ho z.hc }

end AtlasOfSpheres.SPsh

end
