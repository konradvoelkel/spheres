import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneCofibre
import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneLines
import AtlasOfSpheres.Theory.Motivic.SplitCayleyPlaneSpaces

/-!
# The motivic cell structure of `OP²`, from named hypotheses

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three. *Conditional*: the theorem has
hypotheses that Lean does not prove.

`OP2Inputs.cells`: over a field `k` of characteristic `0`, given `OP2Inputs k`, the line
`Z = Q₈` of `OP² = F₄/Spin₉` is A¹-equivalent to `S^{8,4}`, the cone of `Z ⟶ OP²` is `S^{16,8}`,
and `OP²` is the cone of a map `α : S^{15,8} ⟶ R Z`, with `R Z` the fibrant replacement of `Z`.
This is the theorem of `proofs/motivic-op2-cells.md`.

The fields of `OP2Inputs` are of two kinds, marked in their docstrings. *Published*: a theorem of
the literature, for all spaces of the kind it is stated for, or its application to this pair.
*Ours*: a step of the note, not refereed. Four are ours: `stable` (§2), `effective` (§3),
`op2_simplyConnected` (§4) and `attaching` (§5). `HomologyIso`, `P1Stable` and `TwoEffective` are
notions that the repository does not define, so they are variables: the theorem holds for any
predicates that satisfy the laws, and the intended ones are those of A¹-homology, of
`P¹`-spectra and of effective `S¹`-spectra. Lean cannot test that they do.

The three predicates separate nothing inside Lean: `stable`, `effective` and `conservativity`
together have exactly the strength of `HomologyIso (undMap (zToU _))` (take `P1Stable` to be
`HomologyIso` and `TwoEffective` anything). So Lean records that sections 2 and 3 of the note
are two arguments, and cannot notice if one of them were wrong.

What is proved and no longer a hypothesis: the algebra of section 0; `Z ≅ Q₈` (`zIsoQuadric`);
that every point of `U` over every field is joined to `Z` by lines in `U`
(`OP2.exists_chain_inZ`); that the map to the fibrant replacement is an A¹-equivalence
(`SPsh.isA1Equiv_toFibrantReplacement`) and that cones preserve A¹-equivalences
(`isA1Equiv_coneMap`); the two Zariski excisions that reduce the cofibre of `U ⟶ OP²` to that of
`𝔸¹⁶ ∖ 𝔸⁸ ⟶ 𝔸¹⁶` (`OP2.a1Iso_cone_uToOP2`), so homotopy purity is not used; the whole
deduction.

## Generality

Fields of characteristic `0`, as the note; the hypotheses `linear`, `quadric` are true over any
base, and no step of the deduction uses the characteristic.

## References

* A. Asok, B. Doran, J. Fasel, _Smooth models of motivic spheres and the clutching construction_,
  arXiv:1408.0413, Theorem 2.2.5 and the remark that `Q_{2n}` is A¹-`(n-1)`-connected.
* A. Asok, T. Bachmann, M. Hopkins, _On P¹-stabilization in unstable motivic homotopy theory_,
  arXiv:2306.04631v3, Theorem 2.2.30.
* F. Morel, _A¹-algebraic topology over a field_ (relative Hurewicz, van Kampen, connectivity);
  F. Morel, V. Voevodsky, _A¹-homotopy theory of schemes_, Proposition 3.2.17 (Thom spaces of
  trivial bundles); cited from the note and the other sources, not reopened.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial Opposite TauCeti

noncomputable section

namespace AtlasOfSpheres.OP2

variable {S : Scheme.{u}}

/-- A map of pointed spaces preserves the base points. -/
lemma pointMap_comp {A B : MotSpaceFtOn S} (a : A ⟶ B) :
    pointMap A ≫ (MotSpaceFtOn.forget S).map a = pointMap B := by
  refine NatTrans.ext (funext fun V ↦ ?_)
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv ((pointMap A).app V ≫ _) = SSet.yonedaEquiv ((pointMap B).app V)
  rw [SSet.yonedaEquiv_comp]
  dsimp [pointMap]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact congrArg (fun m ↦ m.app (op (SimplexCategory.mk 0))
    (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))) (Under.w (a.app V))

/-- The identification of `Z` with `Q₈` commutes with base change. -/
lemma zEquivQuadric_map {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (A : AlbertAlgebra R) (h : InZ A) :
    zEquivQuadric ⟨map f A, h.map f⟩ = quadricMap f (zEquivQuadric ⟨A, h⟩) := by
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · fin_cases i <;> rfl
  · fin_cases i
    · exact (map_neg f _).symm
    all_goals rfl
  · exact (map_neg f _).symm

lemma zEquivQuadric_pointE (R : Type*) [CommRing R] :
    zEquivQuadric ⟨pointE R, inZ_pointE⟩ = quadricPoint R 4 := by
  refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) ?_))
  · fin_cases i <;> rfl
  · fin_cases i
    · exact neg_zero
    all_goals rfl
  · rfl

variable (S) in
/-- *`Z` is the quadric `Q₈`* as motivic spaces. -/
def zIsoQuadric : zSpace S ≅ quadricSpace S 4 :=
  Functor.isoWhiskerRight (C := (SmFtSite S)ᵒᵖ) (show pointsPre (zCondition S) ≅ quadricPre S 4 from
    NatIso.ofComponents (fun V ↦ Pointed.Iso.mk zEquivQuadric (zEquivQuadric_pointE _))
      (fun g ↦ Pointed.Hom.ext (funext fun A ↦ zEquivQuadric_map _ A.1 A.2)))
    discretePointedSSet

/-- *Trivial `π₀` and `π₁`*: the motivic homotopy sheaves `π_{0,0}` and `π_{1,0}` of the pointed
space are points. -/
structure IsA1SimplyConnected (X : MotSpaceFtOn S) : Prop where
  /-- `π₀` is a point. -/
  zero : ∀ V, Subsingleton ((motivicPiSet X 0 0).obj.obj V)
  /-- `π₁` is trivial. -/
  one : ∀ V, Subsingleton ((motivicPiGrp X 0 0).obj.obj V)

/-- The cone of a map as a pointed space. -/
def conePointed (A : MotSpaceFtOn S) {B : SPsh S} (f : (MotSpaceFtOn.forget S).obj A ⟶ B) :
    MotSpaceFtOn S :=
  (conePoint A f).toPointed

/-- The underlying presheaf of a pointed space. -/
abbrev und (X : MotSpaceFtOn S) : SPsh S := (MotSpaceFtOn.forget S).obj X

/-- A map of pointed spaces on underlying presheaves. -/
abbrev undMap {X Y : MotSpaceFtOn S} (f : X ⟶ Y) : und X ⟶ und Y := (MotSpaceFtOn.forget S).map f

/-- The map of a pointed space to its fibrant replacement is an A¹-equivalence. -/
lemma isA1Equiv_und {S : Scheme.{u}} (X : MotSpaceFtOn S) :
    IsA1Equiv (undMap X.toFibrantReplacement) :=
  SPsh.isA1Equiv_toFibrantReplacement (und X)

/-- *The hypotheses* of the cell structure over a field `k`. -/
structure OP2Inputs (k : Type u) [Field k] [CharZero k] where
  /-- "induces an isomorphism on A¹-homology" (a notion of Morel). -/
  HomologyIso : ∀ {X Y : SPsh (Spec (CommRingCat.of k))}, (X ⟶ Y) → Prop
  /-- "is an equivalence of `P¹`-suspension spectra". -/
  P1Stable : ∀ {X Y : SPsh (Spec (CommRingCat.of k))}, (X ⟶ Y) → Prop
  /-- "the `S¹`-cofibre is 2-effective", in `SH^{S¹}(k)(2)`. -/
  TwoEffective : ∀ {X Y : SPsh (Spec (CommRingCat.of k))}, (X ⟶ Y) → Prop
  /-- Published. Being A¹-simply connected is invariant under A¹-equivalences of pointed
  spaces. -/
  simplyConnected_iff : ∀ {X Y : MotSpace k} (f : X ⟶ Y), IsA1Equiv (undMap f) →
    (IsA1SimplyConnected X ↔ IsA1SimplyConnected Y)
  /-- Published. The five lemma for the long exact sequence of A¹-homology of a cone (Morel). -/
  homology_of_cone : ∀ (A A' : MotSpace k) (B B' : SPsh (Spec (CommRingCat.of k)))
    (f : und A ⟶ B) (f' : und A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B') (h : undMap a ≫ f' = f ≫ b),
    HomologyIso (undMap a) → HomologyIso (coneMap a b h (pointMap_comp a)) → HomologyIso b
  /-- Published. An A¹-equivalence is a homology isomorphism. -/
  homology_of_equiv : ∀ {X Y : SPsh (Spec (CommRingCat.of k))} (f : X ⟶ Y),
    IsA1Equiv f → HomologyIso f
  /-- Published. A homology isomorphism of A¹-simply connected spaces is an A¹-equivalence
  (Morel's relative Hurewicz theorem). -/
  whitehead : ∀ {X Y : MotSpace k} (f : X ⟶ Y), IsA1SimplyConnected X → IsA1SimplyConnected Y →
    HomologyIso (undMap f) → IsA1Equiv (undMap f)
  /-- Published. Conservativity of `𝔾ₘ`-stabilization on 2-effective objects
  (Asok–Bachmann–Hopkins, Theorem 2.2.30, `ε(k) ≤ 2`): a map with 2-effective cofibre that is a
  `P¹`-stable equivalence is a homology isomorphism. -/
  conservativity : ∀ {X Y : SPsh (Spec (CommRingCat.of k))} (f : X ⟶ Y),
    P1Stable f → TwoEffective f → HomologyIso f
  /-- Published, for this pair (Asok–Morel, arXiv 0810.0324v5, Proposition 2.2.7: an A¹-chain
  connected smooth variety is A¹-connected). If every point of `U` over every field is joined to
  `Z` by lines in `U`, and `Z` is A¹-connected, then `U` is. The first premise is proved
  (`OP2.exists_chain_inZ`). -/
  connected_of_chains : (∀ (K : Type u) [Field K] (x : AlbertAlgebra K), IsRankOne x → InU x →
      ∃ z, InZ z ∧ Chain x z) →
    (∀ V, Subsingleton ((motivicPiSet (zSpace (Spec (CommRingCat.of k))) 0 0).obj.obj V)) →
    ∀ V, Subsingleton ((motivicPiSet (uSpace (Spec (CommRingCat.of k))) 0 0).obj.obj V)
  /-- Published tools, for this pair (the note, section 4): `π₁` of `U` is strongly A¹-invariant,
  and `H¹` with coefficients in it does not change when the closed `A` of codimension `8 ≥ 3` is
  removed (Morel), so `U` has no fundamental group once `OP²` has none. Asok–Doran excision is
  another route; neither source was reopened for this file. -/
  excision : IsA1SimplyConnected (op2Space (Spec (CommRingCat.of k))) →
    ∀ V, Subsingleton ((motivicPiGrp (uSpace (Spec (CommRingCat.of k))) 0 0).obj.obj V)
  /-- Published (Morel, A¹-van Kampen): the cone of a map from a motivic sphere of simplicial
  dimension at least `1` to an A¹-simply connected space is A¹-simply connected. -/
  cone_simplyConnected : ∀ (p q : ℕ), q + 1 ≤ p → ∀ (T : MotSpace k), IsA1SimplyConnected T →
    ∀ α : MotSphere k p q ⟶ T, IsA1SimplyConnected (conePointed (MotSphere k p q) (undMap α))
  /-- *Ours* (the note, section 5, put generally), from Morel's relative Hurewicz theorem: if
  `i : Z ⟶ X` is a map of A¹-simply connected spaces whose cone is the sphere `S^{p,q}` with
  `p - q ≥ 3`, then the generator of `π_{p,q}(X, Z)` has a boundary `α : S^{p-1,q} ⟶ R Z`, and the
  induced map of cofibres is an A¹-equivalence. No source states it in this form: besides relative
  Hurewicz it uses the contraction `π_n(X, Z)_{-q}(k)`, strict representatives in `R Z` and `R X`,
  and Morel's degree of self-maps of a sphere. Stated on fibrant replacements. -/
  attaching : ∀ (Z X : MotSpace k) (i : Z ⟶ X), IsA1SimplyConnected Z → IsA1SimplyConnected X →
    ∀ p q : ℕ, q + 3 ≤ p → A1Iso (cone Z (undMap i)) (und (MotSphere k p q)) →
    ∃ (α : MotSphere k (p - 1) q ⟶ Z.fibrantReplacement)
      (i' : Z.fibrantReplacement ⟶ X.fibrantReplacement)
      (_ : Z.toFibrantReplacement ≫ i' = i ≫ X.toFibrantReplacement)
      (g : conePointed (MotSphere k (p - 1) q) (undMap α) ⟶ X.fibrantReplacement)
      (h : undMap (𝟙 Z.fibrantReplacement) ≫ undMap i'
        = coneInc (MotSphere k (p - 1) q) (undMap α) ≫ undMap g),
      IsA1Equiv (coneMap (𝟙 _) (undMap g) h (pointMap_comp (𝟙 _)))
  /-- Published (Asok–Doran–Fasel, Theorem 2.2.5): `Q_{2n} ≃ (P¹)^{∧n}`, for every `n`. -/
  quadric : ∀ n : ℕ, 1 ≤ n →
    A1Iso (und (quadricSpace (Spec (CommRingCat.of k)) n)) (und (MotSphere k (2 * n) n))
  /-- Published (Asok–Doran–Fasel; Morel, Corollary 6.38): `Q_{2n}` is A¹-`(n-1)`-connected. -/
  quadric_simplyConnected : ∀ n : ℕ, 3 ≤ n →
    IsA1SimplyConnected (quadricSpace (Spec (CommRingCat.of k)) n)
  /-- Published, general (Morel–Voevodsky, _A¹-homotopy theory of schemes_, Proposition 3.2.17 and
  Lemma 3.2.15, cited and not reopened): the Thom space of the trivial bundle of rank `n` over
  `𝔸^m` is `(𝔸^m)₊ ∧ T^{∧n}`, where `𝔸^m` is contractible and `T ≃ ℙ¹`; so the cofibre of
  `𝔸^{n+m} ∖ 𝔸^m ⟶ 𝔸^{n+m}` is `S^{2n,n}`. -/
  linear : ∀ n m : ℕ, 1 ≤ n →
    A1Iso (cofib (linearIncl k (Fin n) (Fin m))) (und (MotSphere k (2 * n) n))
  /-- *Ours* (the note, section 2): `Z ⟶ U` is a `P¹`-stable equivalence. -/
  stable : P1Stable (undMap (zToU (Spec (CommRingCat.of k))))
  /-- *Ours* (the note, section 3): the cofibre of `Z ⟶ U` is 2-effective. -/
  effective : TwoEffective (undMap (zToU (Spec (CommRingCat.of k))))
  /-- *Ours* (the note, section 4, first paragraph, with Asok–Hoyois–Wendt): `OP²` is
  A¹-simply connected. -/
  op2_simplyConnected : IsA1SimplyConnected (op2Space (Spec (CommRingCat.of k)))

namespace OP2Inputs

variable {k : Type u} [Field k] [CharZero k] (H : OP2Inputs k)

include H

/-- `Z` is A¹-simply connected: it is `Q₈`. -/
lemma z_simplyConnected : IsA1SimplyConnected (zSpace (Spec (CommRingCat.of k))) := by
  refine (H.simplyConnected_iff (zIsoQuadric (Spec (CommRingCat.of k))).hom ?_).2
    (H.quadric_simplyConnected 4 (by norm_num))
  haveI : IsIso (undMap (zIsoQuadric (Spec (CommRingCat.of k))).hom) :=
    inferInstanceAs (IsIso ((MotSpaceFtOn.forget _).map _))
  exact isA1Equiv_of_isIso _

/-- `U` is A¹-simply connected: connected by the lines, `π₁` by excision. -/
lemma u_simplyConnected : IsA1SimplyConnected (uSpace (Spec (CommRingCat.of k))) :=
  ⟨H.connected_of_chains (fun _ _ _ h hU ↦ exists_chain_inZ h hU) H.z_simplyConnected.zero,
    H.excision H.op2_simplyConnected⟩

/-- *The cofibre of `U ⟶ OP²` is `S^{16,8}`*: two Zariski excisions and the linear case. -/
theorem purity : A1Iso (cone (uSpace (Spec (CommRingCat.of k))) (undMap (uToOP2 _)))
    (und (MotSphere k 16 8)) :=
  (a1Iso_cone_uToOP2 (k := k)).trans (H.linear 8 8 (by omega))

/-- *`Z ⟶ U` is an A¹-equivalence.* -/
theorem isA1Equiv_zToU : IsA1Equiv (undMap (zToU (Spec (CommRingCat.of k)))) :=
  H.whitehead _ H.z_simplyConnected H.u_simplyConnected
    (H.conservativity _ H.stable H.effective)

/-- *The cofibre of the line in the plane is `S^{16,8}`.* -/
theorem cone_line :
    A1Iso (cone (zSpace (Spec (CommRingCat.of k)))
      (undMap (zToU (Spec (CommRingCat.of k)) ≫ uToOP2 _))) (und (MotSphere k 16 8)) := by
  refine .trans (.of_equiv (coneMap (zToU _) (𝟙 _) ?_ (pointMap_comp _))
    (isA1Equiv_coneMap _ _ _ _ H.isA1Equiv_zToU (isA1Equiv_of_isIso _))) H.purity
  rw [Category.comp_id, undMap, undMap, ← Functor.map_comp]

/-- *`OP²` is a cofibre of a map `S^{15,8} ⟶ Q₈`*, the theorem of
`proofs/motivic-op2-cells.md`, from the hypotheses. -/
theorem cells :
    A1Iso (und (zSpace (Spec (CommRingCat.of k)))) (und (MotSphere k 8 4)) ∧
    A1Iso (cone (zSpace (Spec (CommRingCat.of k)))
      (undMap (zToU (Spec (CommRingCat.of k)) ≫ uToOP2 _))) (und (MotSphere k 16 8)) ∧
    ∃ α : MotSphere k 15 8 ⟶ (zSpace (Spec (CommRingCat.of k))).fibrantReplacement,
      A1Iso (cone (MotSphere k 15 8) (undMap α)) (und (op2Space (Spec (CommRingCat.of k)))) := by
  have hZ : A1Iso (und (zSpace (Spec (CommRingCat.of k)))) (und (MotSphere k 8 4)) := by
    haveI : IsIso (undMap (zIsoQuadric (Spec (CommRingCat.of k))).hom) :=
      inferInstanceAs (IsIso ((MotSpaceFtOn.forget _).map _))
    exact .trans (.of_equiv _ (isA1Equiv_of_isIso
      (undMap (zIsoQuadric (Spec (CommRingCat.of k))).hom))) (H.quadric 4 (by norm_num))
  refine ⟨hZ, H.cone_line, ?_⟩
  set Z := zSpace (Spec (CommRingCat.of k))
  set X := op2Space (Spec (CommRingCat.of k))
  obtain ⟨α, i', hi, g, h, hg⟩ := H.attaching Z X _ H.z_simplyConnected H.op2_simplyConnected
    16 8 (by norm_num) H.cone_line
  refine ⟨α, ?_⟩
  have hRZ : IsA1SimplyConnected Z.fibrantReplacement :=
    (H.simplyConnected_iff _ (isA1Equiv_und Z)).1 H.z_simplyConnected
  have hRX : IsA1SimplyConnected X.fibrantReplacement :=
    (H.simplyConnected_iff _ (isA1Equiv_und X)).1 H.op2_simplyConnected
  have hC := H.cone_simplyConnected 15 8 (by norm_num) _ hRZ α
  have hH : H.HomologyIso (undMap g) :=
    H.homology_of_cone _ _ _ _ _ _ (𝟙 _) (undMap g) h
      (H.homology_of_equiv _ (isA1Equiv_of_isIso (undMap (𝟙 Z.fibrantReplacement))))
      (H.homology_of_equiv _ hg)
  have hge : IsA1Equiv (undMap g) := H.whitehead g hC hRX hH
  exact .trans (.of_equiv (undMap g) hge) (.symm (.of_equiv _ (isA1Equiv_und X)))

end OP2Inputs

end AtlasOfSpheres.OP2

end
