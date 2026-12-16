import AtlasOfSpheres.MotivicSpectrum
import AtlasOfSpheres.VectorBundleSheaf
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Asok–Fasel's sheaves `𝐓'_{2n+2}` and `𝐅_{2n+1}`

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

* `𝐓'_{2n+2}` (Asok–Fasel, Duke 2014, arXiv:1204.0770, §3) is the cokernel of the map `φ_{2n+2}` from
  `π_{2n+1}(Sp_{2n+2}) = 𝐊^{Sp}_{2n+2}` to `π_{2n+1}(Sp_{2n+2}/Sp_{2n}) = 𝐊^{MW}_{2n+2}`.
* `𝐅_{2n+1}` (Asok–Fasel, JAMS 2015, arXiv:1209.5631v4, §4.3) is the cokernel of the map `χ_{2n+1}` from
  `𝐆𝐖^3_{2n+1} = π_{2n}(SL_{2n+1}/Sp_{2n})` to `𝐊^{MW}_{2n+1} = π_{2n}(SL_{2n+1}/SL_{2n})`.

Here both are defined as the cokernels of these maps of motivic homotopy sheaves, over any base. The
identifications of source and target with sheaves of K-theory, which the papers prove over (infinite)
perfect fields of characteristic not `2`, are not used and not formalized. A homogeneous space `G/H`
is the presheaf `U ↦ G(𝒪(U))/H(𝒪(U))`; its Nisnevich sheafification is the sheaf quotient.

* `cosetSpace S H`, `grpSpace S G`: these pointed motivic spaces.
* `slStab`, `spStab`: the inclusions `SL_{m} ⊂ SL_{m+1}`, `Sp_{2n} ⊂ Sp_{2n+2}`.
* `asokFaselTprime S n` (`𝐓'_{2n+2}`), `asokFaselF S n` (`𝐅_{2n+1}`), for `n ≥ 1`.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Matrix

-- As in `MotivicSpace.lean`: needed for the category instance of `SmSite S`.

noncomputable section

namespace AtlasOfSpheres

universe u

/-! ## Homogeneous spaces -/

/-- A subgroup functor of a functor from commutative rings to groups. -/
structure SubgroupFunctor (G : CommRingCat.{u} ⥤ GrpCat.{u}) where
  /-- The subgroups. -/
  obj (R : CommRingCat.{u}) : Subgroup (G.obj R)
  map_mem {R R' : CommRingCat.{u}} (f : R ⟶ R') {x : G.obj R} (hx : x ∈ obj R) :
    (G.map f).hom x ∈ obj R'

variable {G : CommRingCat.{u} ⥤ GrpCat.{u}}

/-- The pointed sets `G(R)`. -/
def grpPointed (G : CommRingCat.{u} ⥤ GrpCat.{u}) : CommRingCat.{u} ⥤ Pointed.{u} where
  obj R := ⟨G.obj R, 1⟩
  map f := ⟨(G.map f).hom, map_one _⟩

/-- The pointed sets `G(R)/H(R)`. -/
def cosetPointed (H : SubgroupFunctor G) : CommRingCat.{u} ⥤ Pointed.{u} where
  obj R := ⟨G.obj R ⧸ H.obj R, ((1 : G.obj R) : G.obj R ⧸ H.obj R)⟩
  map {R R'} f := ⟨Quotient.map' (G.map f).hom fun a b h ↦ by
      rw [QuotientGroup.leftRel_apply] at h ⊢
      rw [← map_inv, ← map_mul]
      exact H.map_mem f h,
    congrArg (QuotientGroup.mk (s := H.obj R')) (map_one _)⟩
  map_id R := by
    refine Pointed.Hom.ext (funext fun x ↦ ?_)
    induction x using QuotientGroup.induction_on with
    | H a => exact congrArg (QuotientGroup.mk (s := H.obj R)) (by simp)
  map_comp {R R' R''} f g := by
    refine Pointed.Hom.ext (funext fun x ↦ ?_)
    induction x using QuotientGroup.induction_on with
    | H a => exact congrArg (QuotientGroup.mk (s := H.obj R'')) (by simp)

/-- The projection `G ⟶ G/H`. -/
def grpToCoset (H : SubgroupFunctor G) : grpPointed G ⟶ cosetPointed H where
  app R := ⟨fun a ↦ QuotientGroup.mk a, rfl⟩

/-- The projection `G/H ⟶ G/K` for `H ≤ K`. -/
def cosetToCoset {H K : SubgroupFunctor G} (h : ∀ R, H.obj R ≤ K.obj R) :
    cosetPointed H ⟶ cosetPointed K where
  app R := ⟨Quotient.map' id fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact h R hab, rfl⟩
  naturality R R' f := by
    refine Pointed.Hom.ext (funext fun x ↦ ?_)
    induction x using QuotientGroup.induction_on with
    | H a => rfl

/-- The global functions `U ↦ 𝒪(U)` on the smooth `S`-schemes of finite type. -/
def smFtFunctions (S : Scheme.{u}) : (SmFtSite S)ᵒᵖ ⥤ CommRingCat.{u} :=
  (SmFtSite.toSm S ⋙ SmSite.toScheme S).op ⋙ Scheme.Γ

/-- The pointed motivic space `U ↦ P(𝒪(U))`, simplicially discrete. -/
def ringSpace (S : Scheme.{u}) : (CommRingCat.{u} ⥤ Pointed.{u}) ⥤ MotSpaceFtOn S :=
  (Functor.whiskeringLeft _ _ _).obj (smFtFunctions S) ⋙
    (Functor.whiskeringRight _ _ _).obj discretePointedSSet

/-- The motivic space of a group functor, pointed at `1`. -/
abbrev grpSpace (S : Scheme.{u}) (G : CommRingCat.{u} ⥤ GrpCat.{u}) : MotSpaceFtOn S :=
  (ringSpace S).obj (grpPointed G)

/-- The homogeneous space `G/H`, pointed at the class of `1`. -/
abbrev cosetSpace (S : Scheme.{u}) (H : SubgroupFunctor G) : MotSpaceFtOn S :=
  (ringSpace S).obj (cosetPointed H)

/-- The map of motivic homotopy sheaves `π_{n+1+w,w}` that a map of pointed spaces induces. -/
def motivicPiAbMap {S : Scheme.{u}} {X Y : MotSpaceFtOn S} (f : X ⟶ Y) (n w : ℕ) :
    motivicPiAb X n w ⟶ motivicPiAb Y n w :=
  (abSheafifyFunctor S).map (MotSpaceFtOn.motivicPiPresheafMap f n w)

/-! ## The special linear and the symplectic groups -/

section Groups

variable {l : Type} [DecidableEq l] [Fintype l] {R R' : Type u} [CommRing R] [CommRing R']

/-- The map `Sp_{2n}(R) → Sp_{2n}(R')` of a ring homomorphism. -/
def spMap (f : R →+* R') : symplecticGroup l R →* symplecticGroup l R' where
  toFun A := ⟨A.1.map f, SymplecticGroup.map_mem A.2 f⟩
  map_one' := Subtype.ext (map_one f.mapMatrix)
  map_mul' A B := Subtype.ext (map_mul f.mapMatrix A.1 B.1)

set_option backward.isDefEq.respectTransparency.types false in
/-- `A ↦ 1 ⊕ A`, the inclusion `SL_m ⊂ SL_{m+1}`. -/
def slStab : SpecialLinearGroup l R →* SpecialLinearGroup (Unit ⊕ l) R where
  toFun A := ⟨fromBlocks 1 0 0 A.1, by rw [det_fromBlocks_zero₂₁, det_one, one_mul, A.2]⟩
  map_one' := Subtype.ext fromBlocks_one
  map_mul' A B := Subtype.ext (by simp [fromBlocks_multiply])

theorem slStab_map (f : R →+* R') (A : SpecialLinearGroup l R) :
    slStab (SpecialLinearGroup.map f A) = SpecialLinearGroup.map f (slStab A) :=
  Subtype.ext (by
    change fromBlocks 1 0 0 (A.1.map f) = (fromBlocks 1 0 0 A.1).map f
    rw [fromBlocks_map, Matrix.map_one f (map_zero f) (map_one f), Matrix.map_zero f (map_zero f),
      Matrix.map_zero f (map_zero f)])

/-- A symplectic matrix as an element of `SL_{2n}`. -/
def spToSl : symplecticGroup l R →* SpecialLinearGroup (l ⊕ l) R where
  toFun A := ⟨A.1, SymplecticGroup.det_eq_one A.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem spToSl_map (f : R →+* R') (A : symplecticGroup l R) :
    spToSl (spMap f A) = SpecialLinearGroup.map f (spToSl A) := rfl

variable (l) in
/-- The bases `e₀, e, f₀, f` and `e₀, f₀, e, f` of the hyperbolic space of rank `2n + 2`. -/
def spIndex : (Unit ⊕ l) ⊕ (Unit ⊕ l) ≃ (Unit ⊕ Unit) ⊕ (l ⊕ l) :=
  Equiv.sumSumSumComm Unit l Unit l

omit [Fintype l] in
theorem J_submatrix : (fromBlocks (J Unit R) 0 0 (J l R)).submatrix (spIndex l) (spIndex l) =
    J (Unit ⊕ l) R := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [J, spIndex, Equiv.sumSumSumComm, Matrix.one_apply]

/-- The inclusion `Sp_{2n} ⊂ Sp_{2n+2}`: `A` on the span of `e, f` and `1` on the hyperbolic plane
of `e₀, f₀`. -/
def spStab : symplecticGroup l R →* symplecticGroup (Unit ⊕ l) R where
  toFun A := ⟨(fromBlocks 1 0 0 A.1).submatrix (spIndex l) (spIndex l), by
    rw [SymplecticGroup.mem_iff, ← J_submatrix, transpose_submatrix, submatrix_mul_equiv,
      submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
    have h := SymplecticGroup.mem_iff.1 A.2
    simp [h]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' A B := Subtype.ext (by
    simp [submatrix_mul_equiv, fromBlocks_multiply])

theorem spStab_map (f : R →+* R') (A : symplecticGroup l R) :
    spStab (spMap f A) = spMap f (spStab A) :=
  Subtype.ext (by
    change (fromBlocks 1 0 0 (A.1.map f)).submatrix _ _ =
      ((fromBlocks 1 0 0 A.1).submatrix _ _).map f
    rw [← submatrix_map, fromBlocks_map, Matrix.map_one f (map_zero f) (map_one f),
      Matrix.map_zero f (map_zero f), Matrix.map_zero f (map_zero f)])

variable (l)

/-- The functor `R ↦ SL_l(R)`. -/
def slFunctor : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (SpecialLinearGroup l R)
  map f := GrpCat.ofHom (SpecialLinearGroup.map f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The functor `R ↦ Sp_{2l}(R)`. -/
def spFunctor : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (symplecticGroup l R)
  map f := GrpCat.ofHom (spMap f.hom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `SL_m ⊂ SL_{m+1}`. -/
def slInSl : SubgroupFunctor (slFunctor.{u} (Unit ⊕ l)) where
  obj R := (slStab (l := l) (R := R)).range
  map_mem := by
    rintro R R' f _ ⟨A, rfl⟩
    exact ⟨SpecialLinearGroup.map f.hom A, slStab_map f.hom A⟩

/-- `Sp_{2n} ⊂ SL_{2n} ⊂ SL_{2n+1}`. -/
def spInSl : SubgroupFunctor (slFunctor.{u} (Unit ⊕ (l ⊕ l))) where
  obj R := ((slStab (l := l ⊕ l) (R := R)).comp spToSl).range
  map_mem := by
    rintro R R' f _ ⟨A, rfl⟩
    exact ⟨spMap f.hom A, slStab_map f.hom (spToSl A)⟩

theorem spInSl_le (R : CommRingCat.{u}) : (spInSl l).obj R ≤ (slInSl (l ⊕ l)).obj R := by
  rintro _ ⟨A, rfl⟩
  exact ⟨spToSl A, rfl⟩

/-- `Sp_{2n} ⊂ Sp_{2n+2}`. -/
def spInSp : SubgroupFunctor (spFunctor.{u} (Unit ⊕ l)) where
  obj R := (spStab (l := l) (R := R)).range
  map_mem := by
    rintro R R' f _ ⟨A, rfl⟩
    exact ⟨spMap f.hom A, spStab_map f.hom A⟩

end Groups

/-! ## The two sheaves -/

/-- **Asok–Fasel's sheaf `𝐓'_{2n+2}`**, for `n ≥ 1`: the cokernel of
`π_{2n+1}(Sp_{2n+2}) ⟶ π_{2n+1}(Sp_{2n+2}/Sp_{2n})` (arXiv:1204.0770, §3, before Lemma 3.1). -/
def asokFaselTprime (S : Scheme.{u}) (n : ℕ) : AbSheafOn S :=
  cokernel (motivicPiAbMap ((ringSpace S).map (grpToCoset (spInSp (Fin n)))) (2 * n) 0)

/-- **Asok–Fasel's sheaf `𝐅_{2n+1}`**, for `n ≥ 1`: the cokernel of
`π_{2n}(SL_{2n+1}/Sp_{2n}) ⟶ π_{2n}(SL_{2n+1}/SL_{2n})` (arXiv:1209.5631v4, proof of Theorem 4.3.1). -/
def asokFaselF (S : Scheme.{u}) (n : ℕ) : AbSheafOn S :=
  cokernel (motivicPiAbMap ((ringSpace S).map (cosetToCoset (spInSl_le (Fin n)))) (2 * n - 1) 0)

end AtlasOfSpheres
