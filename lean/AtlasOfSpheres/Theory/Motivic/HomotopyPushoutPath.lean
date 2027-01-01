import AtlasOfSpheres.Theory.Motivic.JoinCover
import AtlasOfSpheres.Theory.Motivic.HomotopySquare
import AtlasOfSpheres.Theory.Motivic.PuncturedSpheres

/-!
# Maps out of a homotopy pushout, given by a path in affine space

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

For maps `a : D ⟶ A` and `b : D ⟶ B` of presheaves of sets, `dbl a b` is the double mapping
cylinder, the homotopy pushout of `A ⟵ D ⟶ B` (`dbl`, `dblMap`, `dblDesc`). A homotopy along the
affine line does not give a map out of it, as the cylinder is the simplicial one; `pathDbl a b` is
an equivalent model that has an affine line glued in at the end `A` (`isA1Equiv_pathProj`).

Main result: `isA1Equiv_pathDesc`. Let `Φ : D × 𝔸³ ⟶ Y` be `a` followed by `f : A ⟶ Y` at
`(0, 0, 0)` and `b` followed by `g : B ⟶ Y` at `(1, 1, 1)`. Its restriction to the diagonal is a map
`pathDbl a b ⟶ Y`. Suppose that two parts `P`, `Q` cover `Y`, that `Φ` maps the plane `s₃ = 0` to
`P` and the line `s₁ = s₂ = 1` to `Q`, and that `A ⟶ P`, `B ⟶ Q` and the map `D ⟶ P ∩ Q` at the
common point `(1, 1, 0)` are A¹-equivalences. Then the map `pathDbl a b ⟶ Y` is an A¹-equivalence.
The diagonal itself need not respect the cover.

Every base scheme; the hypothesis `NisnevichLocal S` holds for every scheme `S`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open AtlasOfSpheres.Steinberg AtlasOfSpheres.SPsh

noncomputable section

namespace AtlasOfSpheres

open JoinCover

variable {S : Scheme.{u}}

/-! ## The double mapping cylinder -/

section Dbl

variable {A B D A' B' D' A'' B'' D'' Y : Pts S} (a : D ⟶ A) (b : D ⟶ B) {a' : D' ⟶ A'}
  {b' : D' ⟶ B'} {a'' : D'' ⟶ A''} {b'' : D'' ⟶ B''}

/-- *The homotopy pushout* of `A ⟵ D ⟶ B`: the double mapping cylinder. -/
abbrev dbl : SPsh S := pushout (mapCylι (dis.map a)) (dis.map b)

/-- The end `A`. -/
def dblInl : dis.obj A ⟶ dbl a b := mapCylInr (dis.map a) ≫ pushout.inl _ _

/-- The end `B`. -/
def dblInr : dis.obj B ⟶ dbl a b := pushout.inr _ _

variable {a b}

lemma dis_w {X₁ X₂ X₃ X₄ : Pts S} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₄} {h : X₁ ⟶ X₃} {k : X₃ ⟶ X₄}
    (w : f ≫ g = h ≫ k) : dis.map f ≫ dis.map g = dis.map h ≫ dis.map k := by
  rw [← Functor.map_comp, w, Functor.map_comp]

/-- The map of homotopy pushouts of a map of diagrams. -/
def dblMap (d : D ⟶ D') (α : A ⟶ A') (β : B ⟶ B') (wa : d ≫ a' = a ≫ α) (wb : d ≫ b' = b ≫ β) :
    dbl a b ⟶ dbl a' b' :=
  pushout.map _ _ _ _ (mapCylMap (dis.map d) (dis.map α) (dis_w wa)) (dis.map β) (dis.map d)
    (mapCylι_map _ _ _).symm (dis_w wb)

/-- The map out of the homotopy pushout given by a commutative square. -/
def dblDesc (f : A ⟶ Y) (g : B ⟶ Y) (w : a ≫ f = b ≫ g) : dbl a b ⟶ dis.obj Y :=
  pushout.desc (mapCylπ _ ≫ dis.map f) (dis.map g) (by
    rw [← Category.assoc, mapCylι_π]
    exact dis_w w)

lemma dblInl_map {d : D ⟶ D'} {α : A ⟶ A'} {β : B ⟶ B'} (wa : d ≫ a' = a ≫ α)
    (wb : d ≫ b' = b ≫ β) : dblInl a b ≫ dblMap d α β wa wb = dis.map α ≫ dblInl a' b' := by
  rw [dblInl, dblMap, Category.assoc, pushout.inl_desc, ← Category.assoc, mapCylInr_map,
    Category.assoc, dblInl]

lemma dblInr_map {d : D ⟶ D'} {α : A ⟶ A'} {β : B ⟶ B'} (wa : d ≫ a' = a ≫ α)
    (wb : d ≫ b' = b ≫ β) : dblInr a b ≫ dblMap d α β wa wb = dis.map β ≫ dblInr a' b' :=
  pushout.inr_desc _ _ _

lemma dblInl_desc {f : A ⟶ Y} {g : B ⟶ Y} (w : a ≫ f = b ≫ g) :
    dblInl a b ≫ dblDesc f g w = dis.map f := by
  rw [dblInl, dblDesc, Category.assoc, pushout.inl_desc, ← Category.assoc, mapCylInr_π,
    Category.id_comp]

lemma dblInr_desc {f : A ⟶ Y} {g : B ⟶ Y} (w : a ≫ f = b ≫ g) :
    dblInr a b ≫ dblDesc f g w = dis.map g := pushout.inr_desc _ _ _

/-- A map of diagrams, followed by a map out of the homotopy pushout. -/
lemma dblMap_desc {d : D ⟶ D'} {α : A ⟶ A'} {β : B ⟶ B'} (wa : d ≫ a' = a ≫ α)
    (wb : d ≫ b' = b ≫ β) {f : A' ⟶ Y} {g : B' ⟶ Y} (w : a' ≫ f = b' ≫ g) {f' : A ⟶ Y} {g' : B ⟶ Y}
    (w' : a ≫ f' = b ≫ g') (hf : α ≫ f = f') (hg : β ≫ g = g') :
    dblMap d α β wa wb ≫ dblDesc f g w = dblDesc f' g' w' := by
  subst hf hg
  refine pushout.hom_ext ?_ ?_
  · rw [dblMap, pushout.inl_desc_assoc, dblDesc, dblDesc, Category.assoc, pushout.inl_desc,
      pushout.inl_desc, ← Category.assoc, mapCylMap_π, Category.assoc, Functor.map_comp]
  · rw [dblMap, pushout.inr_desc_assoc, dblDesc, dblDesc, Category.assoc, pushout.inr_desc,
      pushout.inr_desc, Functor.map_comp]

/-- A map out of the homotopy pushout, followed by a map. -/
lemma dblDesc_comp {f : A ⟶ Y} {g : B ⟶ Y} (w : a ≫ f = b ≫ g) {Z : Pts S} (k : Y ⟶ Z)
    (w' : a ≫ f ≫ k = b ≫ g ≫ k) :
    dblDesc f g w ≫ dis.map k = dblDesc (f ≫ k) (g ≫ k) w' := by
  refine pushout.hom_ext ?_ ?_
  · rw [dblDesc, dblDesc, pushout.inl_desc_assoc, pushout.inl_desc, Category.assoc,
      ← Functor.map_comp]
  · rw [dblDesc, dblDesc, pushout.inr_desc_assoc, pushout.inr_desc, ← Functor.map_comp]

lemma mapCylMap_comp {A₁ B₁ A₂ B₂ A₃ B₃ : SPsh S} {s₁ : A₁ ⟶ B₁} {s₂ : A₂ ⟶ B₂} {s₃ : A₃ ⟶ B₃}
    {p : A₁ ⟶ A₂} {q : B₁ ⟶ B₂} {p' : A₂ ⟶ A₃} {q' : B₂ ⟶ B₃} (h : p ≫ s₂ = s₁ ≫ q)
    (h' : p' ≫ s₃ = s₂ ≫ q') (k : (p ≫ p') ≫ s₃ = s₁ ≫ q ≫ q') :
    mapCylMap p q h ≫ mapCylMap p' q' h' = mapCylMap (p ≫ p') (q ≫ q') k := by
  refine pushout.hom_ext ?_ ?_
  · change mapCylInl s₁ ≫ _ = mapCylInl s₁ ≫ _
    rw [← Category.assoc, mapCylInl_map, Category.assoc, mapCylInl_map, mapCylInl_map,
      ← Category.assoc]
    exact congrArg (· ≫ _) (MonoidalCategory.comp_whiskerRight p p' _).symm
  · change mapCylInr s₁ ≫ _ = mapCylInr s₁ ≫ _
    rw [← Category.assoc, mapCylInr_map, Category.assoc, mapCylInr_map, mapCylInr_map,
      ← Category.assoc]

/-- Two maps of diagrams after each other. -/
lemma dblMap_comp {d : D ⟶ D'} {α : A ⟶ A'} {β : B ⟶ B'} (wa : d ≫ a' = a ≫ α)
    (wb : d ≫ b' = b ≫ β) {d' : D' ⟶ D''} {α' : A' ⟶ A''} {β' : B' ⟶ B''}
    (wa' : d' ≫ a'' = a' ≫ α') (wb' : d' ≫ b'' = b' ≫ β')
    (ka : (d ≫ d') ≫ a'' = a ≫ α ≫ α') (kb : (d ≫ d') ≫ b'' = b ≫ β ≫ β') :
    dblMap d α β wa wb ≫ dblMap d' α' β' wa' wb' = dblMap (d ≫ d') (α ≫ α') (β ≫ β') ka kb := by
  refine pushout.hom_ext ?_ ?_
  · rw [dblMap, dblMap, dblMap, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc,
      pushout.inl_desc, ← Category.assoc, mapCylMap_comp _ _ (by
        rw [← Functor.map_comp, ← Functor.map_comp]; exact dis_w ka)]
    simp only [Functor.map_comp]
  · rw [dblMap, dblMap, dblMap, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
      pushout.inr_desc, ← Category.assoc, ← Functor.map_comp]

/-- Maps of diagrams that agree give the same map. -/
lemma dblMap_congr {d e : D ⟶ D'} {α α' : A ⟶ A'} {β β' : B ⟶ B'} {wa : d ≫ a' = a ≫ α}
    {wb : d ≫ b' = b ≫ β} {wa' : e ≫ a' = a ≫ α'} {wb' : e ≫ b' = b ≫ β'} (hd : d = e)
    (ha : α = α') (hb : β = β') : dblMap d α β wa wb = dblMap e α' β' wa' wb' := by
  subst hd ha hb
  rfl

/-- *Gluing*: three A¹-equivalences give one of the homotopy pushouts. -/
theorem isA1Equiv_dblMap {d : D ⟶ D'} {α : A ⟶ A'} {β : B ⟶ B'} (wa : d ≫ a' = a ≫ α)
    (wb : d ≫ b' = b ≫ β) (hd : IsA1Equiv (dis.map d)) (hα : IsA1Equiv (dis.map α))
    (hβ : IsA1Equiv (dis.map β)) : IsA1Equiv (dblMap d α β wa wb) := by
  have hc : IsA1Equiv (mapCylMap (dis.map d) (dis.map α) (dis_w wa)) :=
    (isA1Equiv_mapCylπ _).of_postcomp (by
      rw [mapCylMap_π]
      exact (isA1Equiv_mapCylπ _).comp hα)
  exact isA1Equiv_of_isPushout_of_isPushout (.of_hasPushout _ _) (.of_hasPushout _ _)
    (mono_mapCylι_app _) (mono_mapCylι_app _) hd hc hβ (mapCylι_map _ _ _) (dis_w wb).symm
    (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)

/-- *Excision*: a square that is locally a pushout is a homotopy pushout. -/
theorem isA1Equiv_dblDesc (H : NisnevichLocal S) {f : A ⟶ Y} {g : B ⟶ Y} (sq : LocSquare a b f g) :
    IsA1Equiv (dblDesc f g sq.w) := by
  let k : dbl a b ⟶ dis.obj (pushout a b) :=
    dblDesc (pushout.inl a b) (pushout.inr a b) pushout.condition
  have hk : IsA1Equiv k :=
    isA1Equiv_of_isPushout_of_isPushout (.of_hasPushout _ _) (isPushout_dis (.of_hasPushout a b))
      (mono_mapCylι_app _) (mono_dis sq.inj_i) (a := 𝟙 _) (b := mapCylπ _) (c := 𝟙 _)
      (isA1Equiv_of_isIso _) (isA1Equiv_mapCylπ _) (isA1Equiv_of_isIso _)
      ((mapCylι_π _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) (pushout.inl_desc _ _ _)
      ((pushout.inr_desc _ _ _).trans (Category.id_comp _).symm)
  have e : k ≫ dis.map (pushout.desc f g sq.w) = dblDesc f g sq.w := by
    refine (dblDesc_comp _ _ (by rw [pushout.inl_desc, pushout.inr_desc, sq.w])).trans ?_
    congr 1
    · exact pushout.inl_desc _ _ _
    · exact pushout.inr_desc _ _ _
  rw [← e]
  exact hk.comp (H _ sq.isLocBij)

end Dbl

/-! ## The affine line in the cylinder -/

section Path

variable {A B D A' B' D' Y Y' : Pts S}

/-- `A` with a space `E` glued in along `D`. -/
abbrev glued {E : Pts S} (i : D ⟶ E) (a : D ⟶ A) : Pts S := pushout i a

/-- If `D ⟶ E` is an injective A¹-equivalence, then gluing in `E` does not change `A`. -/
lemma isA1Equiv_gluedInr {E : Pts S} (i : D ⟶ E) (a : D ⟶ A)
    (hi : ∀ V, Function.Injective (i.app V)) (h : IsA1Equiv (dis.map i)) :
    IsA1Equiv (dis.map (pushout.inr i a)) :=
  isA1Equiv_of_isPushout_of_isPushout (i := dis.map (𝟙 D)) (g := dis.map a) (l := dis.map a)
    (r := dis.map (𝟙 A))
    (IsPushout.of_horiz_isIso ⟨dis_w ((Category.id_comp a).trans (Category.comp_id a).symm)⟩)
    (isPushout_dis (.of_hasPushout i a))
    (mono_dis (i := 𝟙 D) fun _ _ _ h ↦ h) (mono_dis hi) (a := 𝟙 _)
    (b := dis.map i) (c := 𝟙 _) (isA1Equiv_of_isIso _) h (isA1Equiv_of_isIso _)
    (by rw [CategoryTheory.Functor.map_id]) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (dis_w pushout.condition.symm) (by rw [CategoryTheory.Functor.map_id])

lemma atInt_injective (F : Pts S) (c : ℤ) (V) : Function.Injective ((atInt F c).app V) :=
  fun _ _ h ↦ congrArg Prod.fst h

variable (a : D ⟶ A) (b : D ⟶ B)

/-- `A` with `D × 𝔸¹` glued in at `0`. -/
abbrev pathLeft : Pts S := glued (atInt D 0) a

/-- The map `D ⟶ pathLeft a` at the free end `1`. -/
def pathEnd : D ⟶ pathLeft a := atInt D 1 ≫ pushout.inl _ _

/-- *The homotopy pushout with an affine line in its cylinder.* -/
abbrev pathDbl : SPsh S := dbl (pathEnd a) b

lemma pathContr_w : atInt D 0 ≫ lineFst D ≫ a = a ≫ 𝟙 A := (Category.comp_id a).symm

/-- The contraction of the affine line. -/
def pathContr : pathLeft a ⟶ A := pushout.desc (lineFst D ≫ a) (𝟙 A) (pathContr_w a)

lemma pathEnd_contr : pathEnd a ≫ pathContr a = a := by
  rw [pathEnd, Category.assoc, pathContr, pushout.inl_desc]
  rfl

/-- The projection to the homotopy pushout: it contracts the affine line. -/
def pathProj : pathDbl a b ⟶ dbl a b :=
  dblMap (𝟙 D) (pathContr a) (𝟙 B) ((Category.id_comp _).trans (pathEnd_contr a).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

lemma dblInr_proj : dblInr (pathEnd a) b ≫ pathProj a b = dblInr a b := by
  rw [pathProj, dblInr_map, CategoryTheory.Functor.map_id, Category.id_comp]

theorem isA1Equiv_pathProj : IsA1Equiv (pathProj a b) := by
  refine isA1Equiv_dblMap _ _ (isA1Equiv_of_isIso (dis.map (𝟙 D))) ?_
    (isA1Equiv_of_isIso (dis.map (𝟙 B)))
  refine .of_precomp (isA1Equiv_gluedInr _ a (atInt_injective D 0) (isA1Equiv_atInt D 0)) ?_
  rw [← Functor.map_comp, pathContr, pushout.inr_desc]
  exact isA1Equiv_of_isIso (dis.map (𝟙 A))

variable {a b} {a' : D' ⟶ A'} {b' : D' ⟶ B'}

/-- `pathLeft` of a commutative square. -/
def pathLeftMap (d : D ⟶ D') (α : A ⟶ A') (wa : d ≫ a' = a ≫ α) : pathLeft a ⟶ pathLeft a' :=
  pushout.map (atInt D 0) a (atInt D' 0) a' (timesLineMap d) α d
    (rfl : d ≫ atInt D' 0 = atInt D 0 ≫ timesLineMap d) wa

lemma pathEnd_map (d : D ⟶ D') (α : A ⟶ A') (wa : d ≫ a' = a ≫ α) :
    d ≫ pathEnd a' = pathEnd a ≫ pathLeftMap d α wa := by
  rw [pathEnd, pathEnd, Category.assoc, pathLeftMap, pushout.inl_desc, ← Category.assoc,
    ← Category.assoc]
  rfl

/-- The map of a map of diagrams. -/
def pathMap (d : D ⟶ D') (α : A ⟶ A') (β : B ⟶ B') (wa : d ≫ a' = a ≫ α) (wb : d ≫ b' = b ≫ β) :
    pathDbl a b ⟶ pathDbl a' b' :=
  dblMap d (pathLeftMap d α wa) β (pathEnd_map d α wa) wb

/-- The projection is natural. -/
lemma pathMap_proj (d : D ⟶ D') (α : A ⟶ A') (β : B ⟶ B') (wa : d ≫ a' = a ≫ α)
    (wb : d ≫ b' = b ≫ β) :
    pathMap d α β wa wb ≫ pathProj a' b' = pathProj a b ≫ dblMap d α β wa wb := by
  have e : pathLeftMap d α wa ≫ pathContr a' = pathContr a ≫ α := by
    refine pushout.hom_ext ?_ ?_
    · rw [pathLeftMap, pushout.inl_desc_assoc, pathContr, pathContr, Category.assoc,
        pushout.inl_desc, pushout.inl_desc_assoc, Category.assoc, ← wa]
      rfl
    · rw [pathLeftMap, pushout.inr_desc_assoc, pathContr, pathContr, Category.assoc,
        pushout.inr_desc, pushout.inr_desc_assoc, Category.comp_id, Category.id_comp]
  have k : d ≫ 𝟙 D' = 𝟙 D ≫ d := (Category.comp_id _).trans (Category.id_comp _).symm
  have k' : β ≫ 𝟙 B' = 𝟙 B ≫ β := (Category.comp_id _).trans (Category.id_comp _).symm
  rw [pathMap, pathProj, pathProj,
    dblMap_comp _ _ _ _ (by rw [e, ← Category.assoc, pathEnd_contr, Category.comp_id, wa])
      (by rw [k', Category.id_comp, Category.comp_id, wb]),
    dblMap_comp _ _ _ _ (by rw [← Category.assoc, pathEnd_contr, Category.id_comp, wa])
      (by rw [Category.id_comp, Category.id_comp, wb])]
  exact dblMap_congr k e k'

/-- *The map out of `pathDbl` given by a homotopy* `K` along the affine line from `a ≫ f` to
`b ≫ g`. -/
def pathDesc (K : timesLine D ⟶ Y) (f : A ⟶ Y) (g : B ⟶ Y) (h₀ : atInt D 0 ≫ K = a ≫ f)
    (h₁ : atInt D 1 ≫ K = b ≫ g) : pathDbl a b ⟶ dis.obj Y :=
  dblDesc (pushout.desc K f h₀) g (by rw [pathEnd, Category.assoc, pushout.inl_desc, h₁])

lemma dblInr_pathDesc {K : timesLine D ⟶ Y} {f : A ⟶ Y} {g : B ⟶ Y} (h₀ : atInt D 0 ≫ K = a ≫ f)
    (h₁ : atInt D 1 ≫ K = b ≫ g) :
    dblInr (pathEnd a) b ≫ pathDesc K f g h₀ h₁ = dis.map g := dblInr_desc _

/-- *A homotopy of maps of diagrams.* If a map `k : Y ⟶ Y'` carries the homotopy `K` to `K'`, then
the square of the maps out of the homotopy pushouts commutes. -/
theorem pathDesc_naturality {K : timesLine D ⟶ Y} {f : A ⟶ Y} {g : B ⟶ Y}
    (h₀ : atInt D 0 ≫ K = a ≫ f) (h₁ : atInt D 1 ≫ K = b ≫ g) {K' : timesLine D' ⟶ Y'}
    {f' : A' ⟶ Y'} {g' : B' ⟶ Y'} (h₀' : atInt D' 0 ≫ K' = a' ≫ f')
    (h₁' : atInt D' 1 ≫ K' = b' ≫ g')
    (d : D ⟶ D') (α : A ⟶ A') (β : B ⟶ B') (wa : d ≫ a' = a ≫ α) (wb : d ≫ b' = b ≫ β) (k : Y ⟶ Y')
    (hK : K ≫ k = timesLineMap d ≫ K') (hf : f ≫ k = α ≫ f') (hg : g ≫ k = β ≫ g') :
    pathDesc K f g h₀ h₁ ≫ dis.map k = pathMap d α β wa wb ≫ pathDesc K' f' g' h₀' h₁' := by
  have e : pushout.desc K f h₀ ≫ k = pathLeftMap d α wa ≫ pushout.desc K' f' h₀' := by
    refine pushout.hom_ext ?_ ?_
    · rw [pathLeftMap, pushout.inl_desc_assoc, pushout.inl_desc_assoc, Category.assoc,
        pushout.inl_desc, hK]
    · rw [pathLeftMap, pushout.inr_desc_assoc, pushout.inr_desc_assoc, Category.assoc,
        pushout.inr_desc, hf]
  have w : pathEnd a ≫ pushout.desc K f h₀ ≫ k = b ≫ g ≫ k := by
    rw [pathEnd, Category.assoc, pushout.inl_desc_assoc, ← Category.assoc, h₁, Category.assoc]
  rw [pathDesc, pathDesc, pathMap, dblDesc_comp _ _ w]
  exact (dblMap_desc _ _ _ w e.symm hg.symm).symm

end Path

/-! ## A path in `𝔸³` -/

section Cube

variable {A B D Y : Pts S}

/-- `D × 𝔸³`, with the points `(((d, s₁), s₂), s₃)`. -/
abbrev cube (D : Pts S) : Pts S := timesLine (timesLine (timesLine D))

/-- The section of `D × 𝔸²` at a pair of integers. -/
abbrev at₂ (D : Pts S) (i j : ℤ) : D ⟶ timesLine (timesLine D) := atInt D i ≫ atInt _ j

/-- The section of `D × 𝔸³` at a triple of integers. -/
abbrev at₃ (D : Pts S) (i j k : ℤ) : D ⟶ cube D := at₂ D i j ≫ atInt _ k

/-- The diagonal `s ↦ (s, s, s)`. -/
def diagCube (D : Pts S) : timesLine D ⟶ cube D where
  app _ := TypeCat.ofHom fun x ↦ tl (tl x x.2) x.2
  naturality _ _ _ := rfl

lemma isA1Equiv_at₂ (D : Pts S) (i j : ℤ) : IsA1Equiv (dis.map (at₂ D i j)) := by
  rw [Functor.map_comp]
  exact (isA1Equiv_atInt _ _).comp (isA1Equiv_atInt _ _)

lemma isA1Equiv_at₃ (D : Pts S) (i j k : ℤ) : IsA1Equiv (dis.map (at₃ D i j k)) := by
  rw [Functor.map_comp]
  exact (isA1Equiv_at₂ _ _ _).comp (isA1Equiv_atInt _ _)

lemma at₂_injective (D : Pts S) (i j : ℤ) (V) : Function.Injective ((at₂ D i j).app V) :=
  fun _ _ h ↦ congrArg (fun t ↦ t.1.1) h

lemma at₃_injective (D : Pts S) (i j k : ℤ) (V) : Function.Injective ((at₃ D i j k).app V) :=
  fun _ _ h ↦ congrArg (fun t ↦ t.1.1.1) h

variable {a : D ⟶ A} {b : D ⟶ B}

lemma diag_zero {Φ : cube D ⟶ Y} {f : A ⟶ Y} (h : at₃ D 0 0 0 ≫ Φ = a ≫ f) :
    atInt D 0 ≫ diagCube D ≫ Φ = a ≫ f := h

lemma diag_one {Φ : cube D ⟶ Y} {g : B ⟶ Y} (h : at₃ D 1 1 1 ≫ Φ = b ≫ g) :
    atInt D 1 ≫ diagCube D ≫ Φ = b ≫ g := h

/-- *The equivalence criterion*; see the head of the file. -/
theorem isA1Equiv_pathDesc (H : NisnevichLocal S) (Φ : cube D ⟶ Y) (f : A ⟶ Y) (g : B ⟶ Y)
    (h₀ : at₃ D 0 0 0 ≫ Φ = a ≫ f) (h₁ : at₃ D 1 1 1 ≫ Φ = b ≫ g) (P Q : Part Y)
    (cov : ∀ (V : SmFtSite S) (y : Y.obj (op V)), ∃ T : Sieve V, NisCover T ∧
      ∀ ⦃W⦄ (g : W ⟶ V), T g → P.mem _ (Y.map g.op y) ∨ Q.mem _ (Y.map g.op y))
    (hP : ∀ V x, P.mem V ((atInt (timesLine (timesLine D)) 0 ≫ Φ).app V x))
    (hQ : ∀ V x, Q.mem V ((timesLineMap (at₂ D 1 1) ≫ Φ).app V x))
    (hfP : ∀ V x, P.mem V (f.app V x)) (hgQ : ∀ V x, Q.mem V (g.app V x))
    (hf : IsA1Equiv (dis.map (Part.lift f P hfP))) (hg : IsA1Equiv (dis.map (Part.lift g Q hgQ)))
    (hD : IsA1Equiv (dis.map (Part.lift (at₃ D 1 1 0 ≫ Φ) (P.inter Q)
      fun V x ↦ ⟨hP V ((at₂ D 1 1).app V x), hQ V ((atInt D 0).app V x)⟩))) :
    IsA1Equiv (pathDesc (diagCube D ≫ Φ) f g (diag_zero h₀) (diag_one h₁)) := by
  -- the model with the whole cube
  let c : timesLine D ⟶ cube D := timesLineMap (at₂ D 1 1)
  let a₃ : timesLine D ⟶ glued (at₃ D 0 0 0) a := c ≫ pushout.inl _ _
  let b₁ : timesLine D ⟶ glued (atInt D 1) b := pushout.inl _ _
  have hb : atInt D 1 ≫ c ≫ Φ = b ≫ g := h₁
  let M : dbl a₃ b₁ ⟶ dis.obj Y :=
    dblDesc (pushout.desc Φ f h₀) (pushout.desc (c ≫ Φ) g hb) (by
      rw [Category.assoc, pushout.inl_desc, pushout.inl_desc])
  have iA : IsA1Equiv (dis.map (pushout.inr (at₃ D 0 0 0) a)) :=
    isA1Equiv_gluedInr _ a (at₃_injective D 0 0 0) (isA1Equiv_at₃ D 0 0 0)
  have iB : IsA1Equiv (dis.map (pushout.inr (atInt D 1) b)) :=
    isA1Equiv_gluedInr _ b (atInt_injective D 1) (isA1Equiv_atInt D 1)
  -- the broken path
  let a₂ : D ⟶ glued (at₂ D 0 0) a := at₂ D 1 1 ≫ pushout.inl _ _
  let b₂ : D ⟶ glued (atInt D 1) b := atInt D 0 ≫ pushout.inl _ _
  have iA₂ : IsA1Equiv (dis.map (pushout.inr (at₂ D 0 0) a)) :=
    isA1Equiv_gluedInr _ a (at₂_injective D 0 0) (isA1Equiv_at₂ D 0 0)
  let α₂ : glued (at₂ D 0 0) a ⟶ glued (at₃ D 0 0 0) a :=
    pushout.map _ _ _ _ (atInt _ 0) (𝟙 A) (𝟙 D) rfl
      ((Category.id_comp a).trans (Category.comp_id a).symm)
  have wa₂ : atInt D 0 ≫ a₃ = a₂ ≫ α₂ := by
    change atInt D 0 ≫ c ≫ pushout.inl _ _ = (at₂ D 1 1 ≫ pushout.inl _ _) ≫ α₂
    rw [Category.assoc, pushout.inl_desc]
    rfl
  have wb₂ : atInt D 0 ≫ b₁ = b₂ ≫ 𝟙 _ := (Category.comp_id _).symm
  let m₂ : dbl a₂ b₂ ⟶ dbl a₃ b₁ := dblMap (atInt D 0) α₂ (𝟙 _) wa₂ wb₂
  have hm₂ : IsA1Equiv m₂ := by
    refine isA1Equiv_dblMap _ _ (isA1Equiv_atInt D 0) (.of_precomp iA₂ ?_)
      (isA1Equiv_of_isIso (dis.map (𝟙 _)))
    rw [← Functor.map_comp, pushout.inr_desc, Category.id_comp]
    exact iA
  -- it is compared with the cover
  let P₂ : timesLine (timesLine D) ⟶ P.pts := Part.lift (atInt _ 0 ≫ Φ) P hP
  let Q₂ : timesLine D ⟶ Q.pts := Part.lift (c ≫ Φ) Q hQ
  let ρ : D ⟶ (P.inter Q).pts := Part.lift (at₃ D 1 1 0 ≫ Φ) (P.inter Q) fun V x ↦
    ⟨hP V ((at₂ D 1 1).app V x), hQ V ((atInt D 0).app V x)⟩
  have hp₂ : at₂ D 0 0 ≫ P₂ = a ≫ Part.lift f P hfP :=
    NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ by
      have k := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ V) x
      exact Subtype.ext k)
  have hq₂ : atInt D 1 ≫ Q₂ = b ≫ Part.lift g Q hgQ :=
    NatTrans.ext (funext fun V ↦ typ_ext fun x ↦ by
      have k := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ V) x
      exact Subtype.ext k)
  let πP : glued (at₂ D 0 0) a ⟶ P.pts := pushout.desc P₂ (Part.lift f P hfP) hp₂
  let πQ : glued (atInt D 1) b ⟶ Q.pts := pushout.desc Q₂ (Part.lift g Q hgQ) hq₂
  let iP : (P.inter Q).pts ⟶ P.pts := Part.incl fun _ _ h ↦ h.1
  let iQ : (P.inter Q).pts ⟶ Q.pts := Part.incl fun _ _ h ↦ h.2
  have sq : LocSquare iP iQ P.ι Q.ι := Part.locSquare_ι cov
  have wP : ρ ≫ iP = a₂ ≫ πP := by
    change _ = (at₂ D 1 1 ≫ pushout.inl _ _) ≫ πP
    rw [Category.assoc, pushout.inl_desc]
    rfl
  have wQ : ρ ≫ iQ = b₂ ≫ πQ := by
    change _ = (atInt D 0 ≫ pushout.inl _ _) ≫ πQ
    rw [Category.assoc, pushout.inl_desc]
    rfl
  let n : dbl a₂ b₂ ⟶ dbl iP iQ := dblMap ρ πP πQ wP wQ
  have hn : IsA1Equiv n := by
    refine isA1Equiv_dblMap _ _ hD (.of_precomp iA₂ ?_) (.of_precomp iB ?_)
    · rw [← Functor.map_comp, pushout.inr_desc]
      exact hf
    · rw [← Functor.map_comp, pushout.inr_desc]
      exact hg
  have w : a₂ ≫ πP ≫ P.ι = b₂ ≫ πQ ≫ Q.ι := by
    rw [← Category.assoc, ← wP, ← Category.assoc, ← wQ]
    rfl
  have e₁ : n ≫ dblDesc P.ι Q.ι sq.w = dblDesc (πP ≫ P.ι) (πQ ≫ Q.ι) w :=
    dblMap_desc _ _ _ w rfl rfl
  have e₂ : m₂ ≫ M = dblDesc (πP ≫ P.ι) (πQ ≫ Q.ι) w := by
    refine dblMap_desc _ _ _ w ?_ ?_
    · refine pushout.hom_ext ?_ ?_
      · rw [pushout.inl_desc_assoc, pushout.inl_desc_assoc, Category.assoc, pushout.inl_desc]
        rfl
      · rw [pushout.inr_desc_assoc, pushout.inr_desc_assoc, Category.assoc, pushout.inr_desc,
          Category.id_comp]
        rfl
    · rw [Category.id_comp]
      refine pushout.hom_ext ?_ ?_
      · rw [pushout.inl_desc, pushout.inl_desc_assoc]
        rfl
      · rw [pushout.inr_desc, pushout.inr_desc_assoc]
        rfl
  have hM : IsA1Equiv M := .of_precomp hm₂ (by
    rw [e₂, ← e₁]
    exact hn.comp (isA1Equiv_dblDesc H sq))
  -- the diagonal
  let α₁ : pathLeft a ⟶ glued (at₃ D 0 0 0) a :=
    pushout.map _ _ _ _ (diagCube D) (𝟙 A) (𝟙 D) rfl
      ((Category.id_comp a).trans (Category.comp_id a).symm)
  have wa₁ : atInt D 1 ≫ a₃ = pathEnd a ≫ α₁ := by
    rw [pathEnd, Category.assoc, pushout.inl_desc]
    rfl
  let m₁ : pathDbl a b ⟶ dbl a₃ b₁ :=
    dblMap (atInt D 1) α₁ (pushout.inr _ _) wa₁ pushout.condition
  have hm₁ : IsA1Equiv m₁ := by
    refine isA1Equiv_dblMap _ _ (isA1Equiv_atInt D 1) (.of_precomp
      (isA1Equiv_gluedInr _ a (atInt_injective D 0) (isA1Equiv_atInt D 0)) ?_) iB
    rw [← Functor.map_comp, pushout.inr_desc, Category.id_comp]
    exact iA
  have e₃ : m₁ ≫ M = pathDesc (diagCube D ≫ Φ) f g (diag_zero h₀) (diag_one h₁) := by
    refine dblMap_desc _ _ _ _ ?_ (pushout.inr_desc _ _ _)
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, pushout.inl_desc, Category.assoc, pushout.inl_desc]
    · rw [pushout.inr_desc_assoc, pushout.inr_desc, Category.assoc, pushout.inr_desc,
        Category.id_comp]
  rw [← e₃]
  exact hm₁.comp hM

end Cube

end AtlasOfSpheres

end
