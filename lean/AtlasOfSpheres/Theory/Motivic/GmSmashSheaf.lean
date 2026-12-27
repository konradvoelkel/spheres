import AtlasOfSpheres.Theory.Motivic.GmSmashModel
import AtlasOfSpheres.Theory.Motivic.MotivicGm

/-!
# The local model `Q_q` of `𝔾ₘ^{∧q}` is a Nisnevich sheaf

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

The presheaf of sets `gmSmashModel k q` (`GmSmashModel.lean`) satisfies the two conditions of a
Nisnevich sheaf on smooth `k`-schemes of finite type in the form the motivic criterion uses
(`SPsh.IsLocalDiscrete`, Morel–Voevodsky §3.1, Proposition 1.4): it is a point on the empty scheme
(`gmSmashModel.isTerminal_of_isEmpty`), and it sends every elementary distinguished square to a
pullback square (`gmSmashModel.isPullback`). V4, step 1, second half (the sheaf property).

The proof works with points and germs and uses four facts.

* *Open maps pull the locus back exactly* (`mem_oneLocus_of_isOpenMap`): along an open map to a
  reduced scheme, where the pullback of `g` is locally `1`, `g` is locally `1` at the image. So the
  live part of a pulled-back section is the preimage of the live part (`GmSmashRep.pull_live`) for
  the four maps of a distinguished square (open immersions and étale maps are open).
* *Sets glue along a distinguished square* (`SmFtSite.DistSquare.exists_glue_set`): `j` and `p`
  together hit every point, `p` is injective over the complement of `U` (TauCeti's
  `isIso_pullback_snd`), and points of `U ×_X V` exist over every pair with the same image. A set
  whose two preimages are open is open, so clopens glue to clopens.
* *Units glue* (`SmFtSite.DistSquare.exists_unit_glue`): `𝔾ₘ` is representable
  (`isPullback_pointsFt`).
* *A unit can be made `1` off a clopen* (`exists_isPiecewise`): the sheaf property of the
  structure sheaf for the cover by the clopen and its complement.

Gluing two sections: their live parts agree over `U ×_X V`, so they glue to a clopen; their entries,
made `1` off the live parts, agree over `U ×_X V`, so they glue to units.

## Not here

That the map from the vertices of `𝔾ₘ^{∧q}` to `Q_q` is a local isomorphism (step 1, last part); the
`𝔸¹`-invariance (step 2).
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits TopologicalSpace

noncomputable section

namespace AtlasOfSpheres

/-! ### Germs -/

section Germs

open scoped Classical

variable {X Y : Scheme.{u}}

/-- *Along an open map to a reduced scheme the locus pulls back exactly*: where the pullback of
`g` is locally `1`, `g` is locally `1` at the image. -/
lemma mem_oneLocus_of_isOpenMap [IsReduced X] (f : Y ⟶ X) (hf : IsOpenMap f) (g : Γ(X, ⊤))
    {y : Y} (hy : y ∈ oneLocus (f.appTop g)) : f y ∈ oneLocus g := by
  let O : X.Opens := ⟨f '' oneLocus (f.appTop g), hf _ (isOpen_oneLocus _)⟩
  have hyO : f y ∈ O := ⟨y, hy, rfl⟩
  let s : Γ(X, O) := X.presheaf.map (homOfLE le_top : O ⟶ ⊤).op (g - 1)
  have hs : X.basicOpen s = ⊥ := by
    rw [Scheme.basicOpen_res]
    refine eq_bot_iff.2 fun x ⟨hxO, hxb⟩ ↦ ?_
    obtain ⟨n, hn, rfl⟩ := hxO
    have hn' : n ∈ Y.basicOpen (f.appTop (g - 1)) := by
      have := Scheme.preimage_basicOpen f (g - 1)
      exact this ▸ hxb
    rw [Scheme.mem_basicOpen _ _ _ trivial, map_sub, map_sub, map_one, map_one] at hn'
    rw [mem_oneLocus] at hn
    rw [hn, sub_self] at hn'
    exact not_isUnit_zero hn'
  have h0 := congrArg (X.presheaf.germ O (f y) hyO) (eq_zero_of_basicOpen_eq_bot s hs)
  rw [X.presheaf.germ_res_apply, map_zero, map_sub, map_one, sub_eq_zero] at h0
  exact h0

/-- Where two units have the same germ, their quotient is locally `1`. -/
lemma mem_unitLocus_mul_inv_of_germ_eq {a b : Γ(X, ⊤)ˣ} {x : X}
    (h : X.presheaf.germ ⊤ x trivial (a : Γ(X, ⊤)) = X.presheaf.germ ⊤ x trivial (b : Γ(X, ⊤))) :
    x ∈ unitLocus (a * b⁻¹) := by
  change X.presheaf.germ ⊤ x trivial ((a * b⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) = 1
  rw [Units.val_mul, map_mul, h, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    map_one]

/-- *A function that is `a` on a clopen `L` and `b` off it*: the structure sheaf glues along the
cover by `L` and its complement. -/
lemma exists_piecewise (L : Set X) (hL : IsClopen L) (a b : Γ(X, ⊤)) :
    ∃ c : Γ(X, ⊤), ∀ x, X.presheaf.germ ⊤ x trivial c =
      if x ∈ L then X.presheaf.germ ⊤ x trivial a else X.presheaf.germ ⊤ x trivial b := by
  let U : Bool → X.Opens := fun i ↦ bif i then ⟨L, hL.isOpen⟩ else ⟨Lᶜ, hL.compl.isOpen⟩
  let v : Bool → Γ(X, ⊤) := fun i ↦ bif i then a else b
  let sf : ∀ i, Γ(X, U i) := fun i ↦ X.presheaf.map (homOfLE le_top : U i ⟶ ⊤).op (v i)
  have hsf (i : Bool) (x : X) (hx : x ∈ U i) :
      X.presheaf.germ (U i) x hx (sf i) = X.presheaf.germ ⊤ x trivial (v i) :=
    X.presheaf.germ_res_apply _ _ _ _
  have hcover : (⊤ : X.Opens) ≤ iSup U := fun x _ ↦ by
    by_cases hx : x ∈ L
    · exact Opens.mem_iSup.2 ⟨true, hx⟩
    · exact Opens.mem_iSup.2 ⟨false, hx⟩
  obtain ⟨c, hc, -⟩ := X.sheaf.existsUnique_gluing' U ⊤ (fun i ↦ homOfLE le_top) hcover sf
    (by
      intro i j
      refine TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x hx ↦ ?_
      have h₁ := X.presheaf.germ_res_apply (Opens.infLELeft (U i) (U j)) x hx (sf i)
      have h₂ := X.presheaf.germ_res_apply (Opens.infLERight (U i) (U j)) x hx (sf j)
      refine h₁.trans (Eq.trans ?_ h₂.symm)
      rw [hsf, hsf]
      obtain ⟨hi, hj⟩ := hx
      cases i <;> cases j
      · rfl
      · exact absurd hj hi
      · exact absurd hi hj
      · rfl)
  refine ⟨c, fun x ↦ ?_⟩
  by_cases hx : x ∈ L
  · simp only [hx, ↓reduceIte]
    have := X.presheaf.germ_res_apply (homOfLE le_top : U true ⟶ ⊤) x hx c
    exact this.symm.trans ((congrArg (X.presheaf.germ (U true) x hx) (hc true)).trans
      (hsf true x hx))
  · simp only [hx, ↓reduceIte]
    have := X.presheaf.germ_res_apply (homOfLE le_top : U false ⟶ ⊤) x hx c
    exact this.symm.trans ((congrArg (X.presheaf.germ (U false) x hx) (hc false)).trans
      (hsf false x hx))

/-- The unit `c` is `t` on `L` and `1` off `L`, germ by germ. -/
def IsPiecewise (L : Set X) (t c : Γ(X, ⊤)ˣ) : Prop :=
  ∀ x, X.presheaf.germ ⊤ x trivial (c : Γ(X, ⊤)) =
    if x ∈ L then X.presheaf.germ ⊤ x trivial (t : Γ(X, ⊤)) else 1

/-- *A unit that is `t` on a clopen `L` and `1` off it.* -/
lemma exists_isPiecewise (L : Set X) (hL : IsClopen L) (t : Γ(X, ⊤)ˣ) :
    ∃ c : Γ(X, ⊤)ˣ, IsPiecewise L t c := by
  obtain ⟨c, hc⟩ := exists_piecewise L hL t 1
  obtain ⟨d, hd⟩ := exists_piecewise L hL ((t⁻¹ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) 1
  have hcd : c * d = 1 := TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x _ ↦ by
    change X.presheaf.germ ⊤ x trivial (c * d) = X.presheaf.germ ⊤ x trivial 1
    rw [map_mul, hc, hd]
    split_ifs
    · rw [← map_mul, Units.mul_inv]
    · rw [map_one, mul_one]
  refine ⟨⟨c, d, hcd, (mul_comm d c).trans hcd⟩, fun x ↦ ?_⟩
  rw [Units.val_mk, hc, map_one]

namespace IsPiecewise

variable {L : Set X} {t c : Γ(X, ⊤)ˣ}

/-- On `L`, the glued unit has the germs of `t`. -/
lemma germ_of_mem (h : IsPiecewise L t c) {x : X} (hx : x ∈ L) :
    X.presheaf.germ ⊤ x trivial (c : Γ(X, ⊤)) = X.presheaf.germ ⊤ x trivial (t : Γ(X, ⊤)) := by
  rw [h x]
  simp only [hx, ↓reduceIte]

/-- On `L`, the glued unit is `1` where `t` is `1`. -/
lemma mem_unitLocus_iff (h : IsPiecewise L t c) {x : X} (hx : x ∈ L) :
    x ∈ unitLocus c ↔ x ∈ unitLocus t := by
  simp only [mem_oneLocus, h.germ_of_mem hx]

/-- *Pulling back*: the pullback is the pullback of `t` on the preimage of `L`. -/
lemma pull (h : IsPiecewise L t c) (f : Y ⟶ X) :
    IsPiecewise (f ⁻¹' L) (unitsMap f t) (unitsMap f c) := fun y ↦ by
  have hc := Scheme.Hom.germ_stalkMap_apply f ⊤ y trivial (c : Γ(X, ⊤))
  have ht := Scheme.Hom.germ_stalkMap_apply f ⊤ y trivial (t : Γ(X, ⊤))
  change Y.presheaf.germ ⊤ y trivial (f.appTop c) = if f y ∈ L then
    Y.presheaf.germ ⊤ y trivial (f.appTop t) else 1
  rw [h (f y)] at hc
  split_ifs at hc ⊢
  · exact hc.symm.trans ht
  · rw [map_one] at hc
    exact hc.symm

/-- *Two piecewise units with the same germs on the pieces are equal.* -/
lemma eq {L' : Set X} {t' c' : Γ(X, ⊤)ˣ} (h : IsPiecewise L t c) (h' : IsPiecewise L' t' c')
    (hL : L = L') (ht : ∀ x ∈ L, X.presheaf.germ ⊤ x trivial (t : Γ(X, ⊤)) =
      X.presheaf.germ ⊤ x trivial (t' : Γ(X, ⊤))) : c = c' :=
  Units.ext <| TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x _ ↦ by
    change X.presheaf.germ ⊤ x trivial (c : Γ(X, ⊤)) = X.presheaf.germ ⊤ x trivial (c' : Γ(X, ⊤))
    rw [h x, h' x, ← hL]
    split_ifs with hx
    · exact ht x hx
    · rfl

end IsPiecewise

end Germs

/-! ### Points of a distinguished square -/

namespace SmFtSite.DistSquare

variable {S : Scheme.{u}} (D : SmFtSite.DistSquare S)

/-- *`j` and `p` together hit every point.* -/
lemma jointly_surjective (x : D.X.obj.left) : (∃ u, D.Q.j u = x) ∨ ∃ v, D.Q.p v = x := by
  by_cases hx : x ∈ Set.range D.Q.j
  · exact Or.inl hx
  · obtain ⟨v, hv, -⟩ := D.Q.exists_isIso_residueFieldMap_p x hx
    exact Or.inr ⟨v, hv⟩

/-- *`p` is injective over the complement of `U`.* -/
lemma p_injective_off {v v' : D.Q.V} (h : D.Q.p v = D.Q.p v')
    (hv : D.Q.p v ∉ Set.range D.Q.j) : v = v' := by
  let I := Scheme.IdealSheafData.vanishingIdeal D.Q.j.opensRange.compl
  obtain ⟨z, hz⟩ :=
    (Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_opensRange_compl_iff D.Q.j _).2 hv
  obtain ⟨w, hw₁, hw₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := D.Q.p)
    (g := I.subschemeι) v z hz.symm
  obtain ⟨w', hw₁', hw₂'⟩ := Scheme.Pullback.exists_preimage_pullback (f := D.Q.p)
    (g := I.subschemeι) v' z (h.symm.trans hz.symm)
  have key (a) : inv (pullback.snd D.Q.p I.subschemeι) (pullback.snd D.Q.p I.subschemeι a) = a := by
    rw [← Scheme.Hom.comp_apply, IsIso.hom_inv_id]
    rfl
  have hww : w = w' := by rw [← key w, ← key w', hw₂, hw₂']
  rw [← hw₁, ← hw₁', hww]

/-- Points of `U ×_X V` exist over every pair with the same image. -/
lemma exists_pullback_point {u : D.Q.U} {v : D.Q.V} (h : D.Q.j u = D.Q.p v) :
    ∃ w, pullback.fst D.Q.j D.Q.p w = u ∧ pullback.snd D.Q.j D.Q.p w = v :=
  Scheme.Pullback.exists_preimage_pullback u v h

/-- *A set is determined by its two preimages.* -/
lemma set_ext {Z Z' : Set D.X.obj.left} (h₁ : D.Q.j ⁻¹' Z = D.Q.j ⁻¹' Z')
    (h₂ : D.Q.p ⁻¹' Z = D.Q.p ⁻¹' Z') : Z = Z' := by
  ext x
  rcases D.jointly_surjective x with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · exact Set.ext_iff.1 h₁ u
  · exact Set.ext_iff.1 h₂ v

/-- *A set whose two preimages are open is open.* -/
lemma isOpen_of_preimage {Z : Set D.X.obj.left} (h₁ : IsOpen (D.Q.j ⁻¹' Z))
    (h₂ : IsOpen (D.Q.p ⁻¹' Z)) : IsOpen Z := by
  have : Z = D.Q.j '' (D.Q.j ⁻¹' Z) ∪ D.Q.p '' (D.Q.p ⁻¹' Z) := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rcases D.jointly_surjective x with ⟨u, rfl⟩ | ⟨v, rfl⟩
      · exact Or.inl ⟨u, hx, rfl⟩
      · exact Or.inr ⟨v, hx, rfl⟩
    · rcases hx with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
      · exact hu
      · exact hv
  rw [this]
  exact (D.Q.j.isOpenMap _ h₁).union (D.Q.p.isOpenMap _ h₂)

/-- *A set whose two preimages are clopen is clopen.* -/
lemma isClopen_of_preimage {Z : Set D.X.obj.left} (h₁ : IsClopen (D.Q.j ⁻¹' Z))
    (h₂ : IsClopen (D.Q.p ⁻¹' Z)) : IsClopen Z :=
  ⟨isOpen_compl_iff.1 (D.isOpen_of_preimage h₁.compl.isOpen h₂.compl.isOpen),
    D.isOpen_of_preimage h₁.isOpen h₂.isOpen⟩

/-- *Sets glue along a distinguished square*: two sets with the same preimage in `U ×_X V` are
the preimages of one set. -/
lemma exists_glue_set (A : Set D.Q.U) (B : Set D.Q.V)
    (h : pullback.fst D.Q.j D.Q.p ⁻¹' A = pullback.snd D.Q.j D.Q.p ⁻¹' B) :
    ∃ Z : Set D.X.obj.left, D.Q.j ⁻¹' Z = A ∧ D.Q.p ⁻¹' Z = B := by
  have hA {u : D.Q.U} {v : D.Q.V} (huv : D.Q.j u = D.Q.p v) : u ∈ A ↔ v ∈ B := by
    obtain ⟨w, rfl, rfl⟩ := D.exists_pullback_point huv
    exact Set.ext_iff.1 h w
  refine ⟨D.Q.j '' A ∪ D.Q.p '' B, ?_, ?_⟩
  · ext u
    refine ⟨fun hu ↦ ?_, fun hu ↦ Or.inl ⟨u, hu, rfl⟩⟩
    rcases hu with ⟨a, ha, hau⟩ | ⟨b, hb, hbu⟩
    · rwa [← D.Q.j.isOpenEmbedding.injective hau]
    · exact (hA hbu.symm).2 hb
  · ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ Or.inr ⟨v, hv, rfl⟩⟩
    rcases hv with ⟨a, ha, hav⟩ | ⟨b, hb, hbv⟩
    · exact (hA hav).1 ha
    · by_cases hr : D.Q.p v ∈ Set.range D.Q.j
      · obtain ⟨u, hu⟩ := hr
        exact (hA hu).1 ((hA (hu.trans hbv.symm)).2 hb)
      · rwa [← D.p_injective_off hbv (hbv ▸ hr)]

lemma j_left : D.j.hom.left = D.Q.j := rfl
lemma p_left : D.p.hom.left = D.Q.p := rfl
lemma wu_left : D.wu.hom.left = pullback.fst D.Q.j D.Q.p := rfl
lemma wv_left : D.wv.hom.left = pullback.snd D.Q.j D.Q.p := rfl

/-- *Units glue along a distinguished square*: `𝔾ₘ` is representable. -/
lemma exists_unit_glue (s : Γ(D.U.scheme, ⊤)ˣ) (t : Γ(D.V.scheme, ⊤)ˣ)
    (h : unitsMap D.wu.hom.left s = unitsMap D.wv.hom.left t) :
    ∃ x : Γ(D.X.scheme, ⊤)ˣ, unitsMap D.j.hom.left x = s ∧ unitsMap D.p.hom.left x = t := by
  have nat {V W : SmFtSite S} (f : W ⟶ V) (y) : gmPointsEquiv W ((pointsFt (gmSm S)).map f.op y) =
      unitsMap f.hom.left (gmPointsEquiv V y) :=
    unitsMap_comp f.hom.left y.left (gmFunOn S)
  have sq := (Types.isPullback_iff _ _ _ _).1 (isPullback_pointsFt (gmSm S) D)
  obtain ⟨x, hx₁, hx₂⟩ := sq.2.2 ((gmPointsEquiv D.U).symm s) ((gmPointsEquiv D.V).symm t)
    ((gmPointsEquiv D.W).injective ((nat D.wu _).trans (Eq.trans (by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, h]) (nat D.wv _).symm)))
  refine ⟨gmPointsEquiv D.X x, (nat D.j x).symm.trans ?_, (nat D.p x).symm.trans ?_⟩
  · exact (congrArg (gmPointsEquiv D.U) hx₁).trans (Equiv.apply_symm_apply _ _)
  · exact (congrArg (gmPointsEquiv D.V) hx₂).trans (Equiv.apply_symm_apply _ _)

end SmFtSite.DistSquare

/-! ### The sheaf property -/

variable {k : Type u} [Field k] {q : ℕ}

local notation "𝒮" => Spec (CommRingCat.of k)

namespace GmSmashRep

/-- *Along an open map, the live part of the pullback is the preimage of the live part.* -/
lemma pull_live {V W : SmFtSite 𝒮} (f : W ⟶ V) (hf : IsOpenMap f.hom.left)
    (a : GmSmashRep k q V) : (pull f a).live = f.hom.left ⁻¹' a.live := by
  refine Set.Subset.antisymm (fun x hx ↦ hx.1) fun x hx ↦ ⟨hx, fun hx' ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx'
  exact Set.disjoint_left.1 (a.disjoint i) hx (mem_oneLocus_of_isOpenMap _ hf _ hi)

end GmSmashRep

namespace gmSmashModel

lemma map_mk {V W : (SmFtSite 𝒮)ᵒᵖ} (f : V ⟶ W) (a : GmSmashRep k q V.unop) :
    (gmSmashModel k q).map f ⟦a⟧ = ⟦GmSmashRep.pull f.unop a⟧ := rfl

/-- *`Q_q` is a point on the empty scheme.* -/
theorem isTerminal_of_isEmpty (V : SmFtSite 𝒮) (hV : IsEmpty V.obj.left) :
    Nonempty (IsTerminal ((gmSmashModel k q).obj (op V))) := by
  have : Unique ((gmSmashModel k q).obj (op V)) :=
    { default := point (op V)
      uniq := fun x ↦ Quotient.inductionOn x fun a ↦ Quotient.sound
        ⟨Set.eq_empty_of_isEmpty _ |>.trans (Set.eq_empty_of_isEmpty _).symm,
          fun _ x _ ↦ isEmptyElim x⟩ }
  exact ⟨(Types.isTerminalEquivUnique _).symm this⟩

/-- *A section of `Q_q` over `X` is determined by its pullbacks to the two members of an elementary
distinguished square.* -/
lemma eq_of_map_eq (D : SmFtSite.DistSquare 𝒮) (x y : (gmSmashModel k q).obj (op D.X))
    (h₁ : (gmSmashModel k q).map D.j.op x = (gmSmashModel k q).map D.j.op y)
    (h₂ : (gmSmashModel k q).map D.p.op x = (gmSmashModel k q).map D.p.op y) : x = y := by
  have hj : IsOpenMap D.j.hom.left := D.Q.j.isOpenMap
  have hp : IsOpenMap D.p.hom.left := D.Q.p.isOpenMap
  induction x using Quotient.inductionOn with | h a => ?_
  induction y using Quotient.inductionOn with | h b => ?_
  obtain ⟨l₁, e₁⟩ := Quotient.exact h₁
  obtain ⟨l₂, e₂⟩ := Quotient.exact h₂
  have hl : a.live = b.live := D.set_ext
    ((GmSmashRep.pull_live D.j hj a).symm.trans (l₁.trans (GmSmashRep.pull_live D.j hj b)))
    ((GmSmashRep.pull_live D.p hp a).symm.trans (l₂.trans (GmSmashRep.pull_live D.p hp b)))
  refine Quotient.sound ⟨hl, fun i x hx ↦ ?_⟩
  rcases D.jointly_surjective x with ⟨u, rfl⟩ | ⟨v, rfl⟩
  · have : u ∈ unitLocus (unitsMap D.j.hom.left (a.entry i) *
        (unitsMap D.j.hom.left (b.entry i))⁻¹) :=
      e₁ i ((GmSmashRep.pull_live D.j hj a).symm ▸ hx)
    rw [← map_inv, ← map_mul] at this
    exact mem_oneLocus_of_isOpenMap _ hj _ this
  · have : v ∈ unitLocus (unitsMap D.p.hom.left (a.entry i) *
        (unitsMap D.p.hom.left (b.entry i))⁻¹) :=
      e₂ i ((GmSmashRep.pull_live D.p hp a).symm ▸ hx)
    rw [← map_inv, ← map_mul] at this
    exact mem_oneLocus_of_isOpenMap _ hp _ this

/-- *`Q_q` sends elementary distinguished squares to pullback squares.* -/
theorem isPullback (D : SmFtSite.DistSquare 𝒮) :
    IsPullback ((gmSmashModel k q).map D.j.op) ((gmSmashModel k q).map D.p.op)
      ((gmSmashModel k q).map D.wu.op) ((gmSmashModel k q).map D.wv.op) := by
  have hj : IsOpenMap D.j.hom.left := D.Q.j.isOpenMap
  have hp : IsOpenMap D.p.hom.left := D.Q.p.isOpenMap
  have hwu : IsOpenMap D.wu.hom.left := (pullback.fst D.Q.j D.Q.p).isOpenMap
  have hwv : IsOpenMap D.wv.hom.left := (pullback.snd D.Q.j D.Q.p).isOpenMap
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, D.comm]
  · exact fun x y h ↦ eq_of_map_eq D x y h.1 h.2
  · -- gluing
    intro x y h
    induction x using Quotient.inductionOn with | h a => ?_
    induction y using Quotient.inductionOn with | h b => ?_
    obtain ⟨l, e⟩ := Quotient.exact h
    have hlu := GmSmashRep.pull_live D.wu hwu a
    have l' : pullback.fst D.Q.j D.Q.p ⁻¹' a.live = pullback.snd D.Q.j D.Q.p ⁻¹' b.live :=
      hlu.symm.trans (l.trans (GmSmashRep.pull_live D.wv hwv b))
    obtain ⟨Z, hZj, hZp⟩ := D.exists_glue_set a.live b.live l'
    have hZ : IsClopen Z := D.isClopen_of_preimage (hZj ▸ a.isClopen_live) (hZp ▸ b.isClopen_live)
    choose s hs using fun i ↦ exists_isPiecewise a.live a.isClopen_live (a.entry i)
    choose t ht using fun i ↦ exists_isPiecewise b.live b.isClopen_live (b.entry i)
    have hst (i : Fin q) : unitsMap D.wu.hom.left (s i) = unitsMap D.wv.hom.left (t i) :=
      ((hs i).pull _).eq ((ht i).pull _) l' fun w hw ↦ germ_unit_eq_of_mem_unitLocus
        (e i (hlu.symm ▸ hw))
    choose x hx using fun i ↦ D.exists_unit_glue (s i) (t i) (hst i)
    let c : GmSmashRep k q D.X :=
      { live := Z
        isClopen_live := hZ
        entry := x
        disjoint := fun i ↦ Set.disjoint_left.2 fun z hz hz' ↦ by
          rcases D.jointly_surjective z with ⟨u, rfl⟩ | ⟨v, rfl⟩
          · have hu : u ∈ a.live := hZj ▸ hz
            have := preimage_unitLocus_subset D.j.hom.left (x i) hz'
            rw [(hx i).1, (hs i).mem_unitLocus_iff hu] at this
            exact Set.disjoint_left.1 (a.disjoint i) hu this
          · have hv : v ∈ b.live := hZp ▸ hz
            have := preimage_unitLocus_subset D.p.hom.left (x i) hz'
            rw [(hx i).2, (ht i).mem_unitLocus_iff hv] at this
            exact Set.disjoint_left.1 (b.disjoint i) hv this }
    have hcj := GmSmashRep.pull_live D.j hj c
    have hcp := GmSmashRep.pull_live D.p hp c
    refine ⟨⟦c⟧, Quotient.sound ⟨hcj.trans hZj, fun i u hu ↦ ?_⟩,
      Quotient.sound ⟨hcp.trans hZp, fun i v hv ↦ ?_⟩⟩
    · have hu' : u ∈ a.live := hZj ▸ (hcj ▸ hu : u ∈ D.Q.j ⁻¹' Z)
      refine mem_unitLocus_mul_inv_of_germ_eq ?_
      exact (congrArg (fun z : Γ(D.U.scheme, ⊤)ˣ ↦ D.U.scheme.presheaf.germ ⊤ u trivial
        (z : Γ(D.U.scheme, ⊤))) (hx i).1).trans ((hs i).germ_of_mem hu')
    · have hv' : v ∈ b.live := hZp ▸ (hcp ▸ hv : v ∈ D.Q.p ⁻¹' Z)
      refine mem_unitLocus_mul_inv_of_germ_eq ?_
      exact (congrArg (fun z : Γ(D.V.scheme, ⊤)ˣ ↦ D.V.scheme.presheaf.germ ⊤ v trivial
        (z : Γ(D.V.scheme, ⊤))) (hx i).2).trans ((ht i).germ_of_mem hv')

end gmSmashModel

end AtlasOfSpheres

end
