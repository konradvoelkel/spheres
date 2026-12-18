import AtlasOfSpheres.Theory.KTheory.WaldhausenS
import AtlasOfSpheres.Theory.KTheory.GrothendieckWittFunctor

/-!
# The hermitian `R•`-construction

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti, no `sorry`, no axioms beyond the standard three.

Schlichting, arXiv:1209.0848v3, §4.2, p. 41: for `n ≥ 0` let `n̄ = {n' < ⋯ < 0' < 0 < ⋯ < n}`
with the strict duality `i ↔ i'`, and `R_n 𝓔 ⊂ Fun(Ar(n̄), 𝓔)` the flags. The duality of `𝓔`
induces one on `Fun(Ar(n̄), 𝓔)`, `(A^*)_{p,q} = (A_{q',p'})^*`.

* `Dbl n` is `n̄`, encoded as `Bool × Fin (n + 1)`: `(false, i) = i'`, `(true, i) = i`. The duality
  `(b, i) ↦ (!b, i)` commutes with `Dbl.map θ = id × θ` by definition, which keeps the simplicial
  structure strict.
* `funDuality δ σ`: the duality on `Arr P ⥤ C` of a duality `δ` on `C` and an order-reversing
  involution `σ` of `P`.
* `hermitianRForm 𝓔 n`: `R_n 𝓔` as a form category (flags, pointwise weak equivalences and
  conflations, the induced duality).
* `FormCategory.SymmCat 𝓕`: the category `(w𝓕)_h` of symmetric spaces and isometric weak
  equivalences.
* `hermitianR 𝓔`: the simplicial category `[n] ↦ (wR_n 𝓔)_h`, and `hermitianRForget 𝓔` the map
  (4.1) `(wR• 𝓔)_h ⟶ wS• 𝓔`, `(A, φ) ↦ A ∘ ι` (p. 41). Their simplicial identities and the
  naturality hold by `rfl`.
-/

open CategoryTheory Limits Opposite

namespace AtlasOfSpheres

universe v u

/-! ## The ordered set `n̄` -/

/-- `n̄ = {n' < ⋯ < 0' < 0 < ⋯ < n}`, as `Bool × Fin (n + 1)`: `(false, i) = i'`,
`(true, i) = i`. -/
def Dbl (n : ℕ) : Type :=
  Bool × Fin (n + 1)

namespace Dbl

variable {n m : ℕ}

/-- The position of an element in `ℤ`: `i' ↦ -1 - i`, `i ↦ i`. -/
def key (x : Dbl n) : ℤ :=
  if x.1 then (x.2 : ℤ) else -1 - (x.2 : ℤ)

instance : Preorder (Dbl n) :=
  Preorder.lift key

theorem le_iff {x y : Dbl n} : x ≤ y ↔ key x ≤ key y :=
  Iff.rfl

/-- The duality `i ↔ i'`. -/
def dual (x : Dbl n) : Dbl n :=
  (!x.1, x.2)

theorem key_dual (x : Dbl n) : key (dual x) = -1 - key x := by
  rcases x with ⟨b, i⟩
  cases b <;> simp [key, dual]

theorem dual_antitone : Antitone (dual : Dbl n → Dbl n) := fun x y h ↦ by
  rw [le_iff, key_dual, key_dual]
  rw [le_iff] at h
  omega

@[simp]
theorem dual_dual (x : Dbl n) : dual (dual x) = x := by
  rcases x with ⟨b, i⟩
  cases b <;> rfl

/-- The map `θ̄ = id × θ` of a monotone map `θ`. -/
def map (θ : Fin (n + 1) →o Fin (m + 1)) : Dbl n →o Dbl m where
  toFun x := (x.1, θ x.2)
  monotone' := by
    rintro ⟨b, i⟩ ⟨c, j⟩ (h : key ((b, i) : Dbl n) ≤ key ((c, j) : Dbl n))
    change key ((b, θ i) : Dbl m) ≤ key ((c, θ j) : Dbl m)
    have hm : ∀ a a' : Fin (n + 1), (a : ℕ) ≤ a' → (θ a : ℕ) ≤ θ a' := fun a a' h ↦
      θ.monotone (Fin.le_iff_val_le_val.2 h)
    cases b <;> cases c <;> simp only [key, Bool.false_eq_true, ↓reduceIte] at h ⊢
    · have := hm j i (by omega)
      omega
    · omega
    · omega
    · have := hm i j (by omega)
      omega

theorem dual_map (θ : Fin (n + 1) →o Fin (m + 1)) (x : Dbl n) : dual (map θ x) = map θ (dual x) :=
  rfl

/-- The inclusion `[n] ⊂ n̄`, `i ↦ i`. -/
def incl (n : ℕ) : Fin (n + 1) →o Dbl n where
  toFun i := (true, i)
  monotone' i j h := by
    change key ((true, i) : Dbl n) ≤ key ((true, j) : Dbl n)
    simp only [key, ↓reduceIte, Nat.cast_le]
    exact h

theorem map_incl (θ : Fin (n + 1) →o Fin (m + 1)) (i : Fin (n + 1)) :
    map θ (incl n i) = incl m (θ i) :=
  rfl

end Dbl

/-! ## The duality on functors out of `Arr P` -/

section FunDuality

variable {P : Type*} [Preorder P] (σ : P → P) (hσ : Antitone σ) (hσσ : ∀ p, σ (σ p) = p)

/-- The reversal `(p ≤ q) ↦ (σ q ≤ σ p)`. -/
def Arr.rev : Arr P ⥤ (Arr P)ᵒᵖ where
  obj x := op ⟨(σ x.1.2, σ x.1.1), hσ x.2⟩
  map {x y} f :=
    (homOfLE (show (⟨(σ y.1.2, σ y.1.1), hσ y.2⟩ : Arr P) ≤ ⟨(σ x.1.2, σ x.1.1), hσ x.2⟩
    from ⟨hσ (leOfHom f).2, hσ (leOfHom f).1⟩)).op

include hσσ in
theorem Arr.rev_rev (x : Arr P) :
    x = ((Arr.rev σ hσ).obj ((Arr.rev σ hσ).obj x).unop).unop :=
  Subtype.ext (Prod.ext (hσσ _).symm (hσσ _).symm)

variable {C : Type u} [Category.{v} C] [Preadditive C] (δ : DualityData C)

/-- The dual of a functor: `(A^*)_{p,q} = (A_{σ q, σ p})^*`. -/
def funDual : (Arr P ⥤ C)ᵒᵖ ⥤ (Arr P ⥤ C) where
  obj A := Arr.rev σ hσ ⋙ A.unop.op ⋙ δ.D
  map f := Functor.whiskerLeft (Arr.rev σ hσ) (Functor.whiskerRight (NatTrans.op f.unop) δ.D)

instance : (funDual σ hσ δ).Additive where
  map_add {A B f g} := by
    ext x
    change δ.D.map ((f + g).unop.app _).op = δ.D.map (f.unop.app _).op + δ.D.map (g.unop.app _).op
    rw [unop_add, NatTrans.app_add, op_add, Functor.map_add]
    rfl

/-- The double dual `D (D g)` of a morphism. -/
abbrev dd {X Y : C} (g : X ⟶ Y) : δ.D.obj (op (δ.D.obj (op X))) ⟶ δ.D.obj (op (δ.D.obj (op Y))) :=
  δ.D.map (δ.D.map g.op).op

omit [Preadditive C] in
theorem dd_comp_aux {D : Cᵒᵖ ⥤ C} {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z) :
    D.map (D.map a.op).op ≫ D.map (D.map b.op).op = D.map (D.map (a ≫ b).op).op := by
  rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp]

theorem dd_comp {X Y Z : C} (a : X ⟶ Y) (b : Y ⟶ Z) : dd δ a ≫ dd δ b = dd δ (a ≫ b) :=
  dd_comp_aux a b

/-- `σσ` on pairs. -/
abbrev Arr.rr (x : Arr P) : Arr P :=
  ((Arr.rev σ hσ).obj ((Arr.rev σ hσ).obj x).unop).unop

/-- The component at `x` of the identification of `A` with its double dual. -/
def funDualEtaApp (A : Arr P ⥤ C) (x : Arr P) :
    A.obj x ⟶ δ.D.obj (op (δ.D.obj (op (A.obj (Arr.rr σ hσ x))))) :=
  δ.η.hom.app (A.obj x) ≫ dd δ (A.map (eqToHom (Arr.rev_rev σ hσ hσσ x)))

omit [Preadditive C] in
theorem Arr.rr_le {x y : Arr P} (h : x ≤ y) : Arr.rr σ hσ x ≤ Arr.rr σ hσ y :=
  ⟨hσ (hσ h.1), hσ (hσ h.2)⟩

theorem funDual_funDual_map (A : Arr P ⥤ C) {x y : Arr P} (f : x ⟶ y) :
    ((funDual σ hσ δ).obj (op ((funDual σ hσ δ).obj (op A)))).map f =
      dd δ (A.map (homOfLE (Arr.rr_le σ hσ (leOfHom f)))) :=
  rfl

theorem funDualEtaApp_naturality (A : Arr P ⥤ C) {x y : Arr P} (f : x ⟶ y) :
    A.map f ≫ funDualEtaApp σ hσ hσσ δ A y =
      funDualEtaApp σ hσ hσσ δ A x ≫ dd δ (A.map (homOfLE (Arr.rr_le σ hσ (leOfHom f)))) := by
  have h₁ : A.map f ≫ δ.η.hom.app (A.obj y) = δ.η.hom.app (A.obj x) ≫ dd δ (A.map f) :=
    δ.η.hom.naturality (A.map f)
  rw [funDualEtaApp, funDualEtaApp, ← Category.assoc, h₁, Category.assoc, Category.assoc, dd_comp,
    dd_comp, ← A.map_comp, ← A.map_comp]
  exact congrArg (fun g ↦ δ.η.hom.app (A.obj x) ≫ dd δ (A.map g)) (Subsingleton.elim _ _)

theorem funDualEtaApp_natural {A B : Arr P ⥤ C} (f : A ⟶ B) (x : Arr P) :
    f.app x ≫ funDualEtaApp σ hσ hσσ δ B x =
      funDualEtaApp σ hσ hσσ δ A x ≫ dd δ (f.app (Arr.rr σ hσ x)) := by
  have h₁ : f.app x ≫ δ.η.hom.app (B.obj x) = δ.η.hom.app (A.obj x) ≫ dd δ (f.app x) :=
    δ.η.hom.naturality (f.app x)
  rw [funDualEtaApp, funDualEtaApp, ← Category.assoc, h₁, Category.assoc, Category.assoc, dd_comp,
    dd_comp, f.naturality]

/-- The triangle identity, componentwise. -/
theorem funDual_triangle_app (A : Arr P ⥤ C) (x : Arr P) :
    funDualEtaApp σ hσ hσσ δ ((funDual σ hσ δ).obj (op A)) x ≫
      δ.D.map (funDualEtaApp σ hσ hσσ δ A ((Arr.rev σ hσ).obj x).unop).op = 𝟙 _ := by
  let a := A.map (eqToHom (Arr.rev_rev σ hσ hσσ ((Arr.rev σ hσ).obj x).unop))
  let b := A.map ((Arr.rev σ hσ).map (eqToHom (Arr.rev_rev σ hσ hσσ x))).unop
  have hab : a ≫ b = 𝟙 _ := by
    simp only [a, b, ← A.map_comp]
    rw [Subsingleton.elim (_ ≫ _) (𝟙 _), A.map_id]
  have e₁ : funDualEtaApp σ hσ hσσ δ ((funDual σ hσ δ).obj (op A)) x =
      δ.η.hom.app (δ.D.obj (op (A.obj ((Arr.rev σ hσ).obj x).unop))) ≫ dd δ (δ.D.map b.op) :=
    rfl
  have e₂ : funDualEtaApp σ hσ hσσ δ A ((Arr.rev σ hσ).obj x).unop =
      δ.η.hom.app (A.obj ((Arr.rev σ hσ).obj x).unop) ≫ dd δ a :=
    rfl
  have hb : δ.η.hom.app (δ.D.obj (op (A.obj ((Arr.rev σ hσ).obj x).unop))) ≫ dd δ (δ.D.map b.op) =
      δ.D.map b.op ≫ δ.η.hom.app _ :=
    (δ.η.hom.naturality (δ.D.map b.op)).symm
  have ha : δ.D.map (dd δ a).op ≫ δ.D.map (δ.η.hom.app (A.obj ((Arr.rev σ hσ).obj x).unop)).op =
      δ.D.map (δ.η.hom.app _).op ≫ δ.D.map a.op := by
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp]
    exact congrArg (fun g ↦ δ.D.map g.op) (δ.η.hom.naturality a).symm
  rw [e₁, e₂]
  change (δ.η.hom.app (δ.D.obj (op (A.obj ((Arr.rev σ hσ).obj x).unop))) ≫ dd δ (δ.D.map b.op)) ≫
      δ.D.map ((dd δ a).op ≫ (δ.η.hom.app (A.obj ((Arr.rev σ hσ).obj x).unop)).op) =
    𝟙 (δ.D.obj (op (A.obj ((Arr.rev σ hσ).obj x).unop)))
  rw [δ.D.map_comp, ha, hb, Category.assoc, ← Category.assoc (δ.η.hom.app _), δ.triangle,
    Category.id_comp, ← δ.D.map_comp, ← op_comp, hab, op_id, δ.D.map_id]

/-- The identification of a functor with its double dual, as an isomorphism. -/
def funDualEta (A : Arr P ⥤ C) :
    A ≅ (funDual σ hσ δ).obj (op ((funDual σ hσ δ).obj (op A))) :=
  NatIso.ofComponents (fun x ↦ δ.η.app (A.obj x) ≪≫
      (δ.D.rightOp ⋙ δ.D).mapIso (A.mapIso (eqToIso (Arr.rev_rev σ hσ hσσ x))))
    fun f ↦ funDualEtaApp_naturality σ hσ hσσ δ A f

/-- **The duality on `Arr P ⥤ C`**, `(A^*)_{p,q} = (A_{σ q, σ p})^*`. -/
def funDuality : DualityData (Arr P ⥤ C) where
  D := funDual σ hσ δ
  η := NatIso.ofComponents (funDualEta σ hσ hσσ δ) fun {A B} f ↦ by
    ext x
    exact funDualEtaApp_natural σ hσ hσσ δ f x
  triangle A := by
    ext x
    exact funDual_triangle_app σ hσ hσσ δ A x

end FunDuality

/-! ## `R_n` as a form category -/

section R

variable {C : Type u} [Category.{v} C] [Preadditive C] (𝓔 : FormCategory C)

/-- **`R_n 𝓔`** as a form category: the flags on `n̄`, the duality `(A^*)_{p,q} = (A_{q',p'})^*`,
the pointwise weak equivalences and conflations. -/
def hermitianRForm (n : ℕ) : FormCategory (Arr (Dbl n) ⥤ C) where
  obj := IsFlag 𝓔
  duality := funDuality Dbl.dual Dbl.dual_antitone Dbl.dual_dual 𝓔.duality
  w := fun _ _ f ↦ ∀ x, 𝓔.w (f.app x)
  conf S := ∀ x, 𝓔.conf (S.map ((evaluation _ C).obj x))

end R

/-! ## The category `(w𝓕)_h` of symmetric spaces and isometric weak equivalences -/

namespace FormCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] (𝓕 : FormCategory C)

/-- An isometric weak equivalence `f : p ⟶ q`: a weak equivalence with `f^* ψ f = φ`. -/
@[ext]
structure Isometry (p q : 𝓕.SymmetricSpace) where
  /-- The underlying morphism. -/
  hom : p.1.1 ⟶ q.1.1
  w : 𝓕.w hom
  isom : hom ≫ q.1.2 ≫ 𝓕.duality.D.map hom.op = p.1.2

/-- The symmetric spaces, as a type of objects for `(w𝓕)_h`. -/
abbrev SymmCat : Type _ :=
  𝓕.SymmetricSpace

variable [𝓕.w.IsMultiplicative]

/-- **The category `(w𝓕)_h`** (Schlichting, arXiv:1209.0848v3, §1.9 and §4.2): symmetric spaces
and isometric weak equivalences. -/
instance : Category (𝓕.SymmCat) where
  Hom p q := 𝓕.Isometry p q
  id p := ⟨𝟙 _, 𝓕.w.id_mem _, by simp⟩
  comp {p q r} f g := ⟨f.hom ≫ g.hom, 𝓕.w.comp_mem _ _ f.w g.w, by
    have h : g.hom ≫ r.1.2 ≫ 𝓕.duality.D.map g.hom.op = q.1.2 := g.isom
    simp only [op_comp, Functor.map_comp, Category.assoc, reassoc_of% h, f.isom]⟩

@[ext]
theorem SymmCat.hom_ext {p q : 𝓕.SymmCat} {f g : p ⟶ q} (h : Isometry.hom f = Isometry.hom g) :
    f = g :=
  Isometry.ext h

end FormCategory

/-! ## The simplicial category `(wR• 𝓔)_h` and its map to `wS• 𝓔` -/

section Simplicial

variable {C : Type u} [Category.{v} C] [Preadditive C] (𝓔 : FormCategory C) [𝓔.w.IsMultiplicative]

instance (n : ℕ) : (hermitianRForm 𝓔 n).w.IsMultiplicative where
  id_mem _ _ := 𝓔.w.id_mem _
  comp_mem _ _ hf hg x := 𝓔.w.comp_mem _ _ (hf x) (hg x)

/-- Precomposition with `θ̄` on symmetric spaces of `R_m`. -/
def hermitianRPrecomp {n m : ℕ} (θ : Fin (n + 1) →o Fin (m + 1)) :
    (hermitianRForm 𝓔 m).SymmCat ⥤ (hermitianRForm 𝓔 n).SymmCat where
  obj p := ⟨⟨Arr.mapFunctor (Dbl.map θ) ⋙ p.1.1,
      Functor.whiskerLeft (Arr.mapFunctor (Dbl.map θ)) p.1.2⟩,
    p.2.1.precomp 𝓔 (Dbl.map θ), fun x ↦ p.2.2.1 _, by
      ext x
      exact NatTrans.congr_app p.2.2.2 _⟩
  map f := ⟨Functor.whiskerLeft (Arr.mapFunctor (Dbl.map θ)) f.hom, fun x ↦ f.w _, by
    ext x
    exact NatTrans.congr_app f.isom _⟩

/-- **The simplicial category `[n] ↦ (wR_n 𝓔)_h`.** -/
def hermitianR : SimplexCategoryᵒᵖ ⥤ Cat where
  obj n := Cat.of (hermitianRForm 𝓔 n.unop.len).SymmCat
  map θ := (hermitianRPrecomp 𝓔 θ.unop.toOrderHom).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The forgetful functor `(wR_n 𝓔)_h ⟶ wS_n 𝓔`, `(A, φ) ↦ A ∘ ι` along `[n] ⊂ n̄`. -/
def hermitianRForgetApp (n : ℕ) : (hermitianRForm 𝓔 n).SymmCat ⥤ flagCat 𝓔 (Fin (n + 1)) where
  obj p := ⟨⟨Arr.mapFunctor (Dbl.incl n) ⋙ p.1.1, p.2.1.precomp 𝓔 (Dbl.incl n)⟩⟩
  map f := ⟨ObjectProperty.homMk (Functor.whiskerLeft (Arr.mapFunctor (Dbl.incl n)) f.hom),
    fun x ↦ f.w _⟩

/-- **The map (4.1)** `(wR• 𝓔)_h ⟶ wS• 𝓔` of simplicial categories. -/
def hermitianRForget : hermitianR 𝓔 ⟶ waldhausenS 𝓔 where
  app n := (hermitianRForgetApp 𝓔 n.unop.len).toCatHom
  naturality _ _ _ := rfl

end Simplicial

end AtlasOfSpheres
