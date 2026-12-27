import AtlasOfSpheres.Theory.Motivic.MotivicGm
import AtlasOfSpheres.Theory.Motivic.MotivicHomotopySet

/-!
# The Steinberg relation in motivic homotopy: the statement and the core of a proof

Written by Claude (Anthropic) and checked by Lean; not generated from the atlas data. Mathlib and
TauCeti only, no `sorry`, no axioms beyond the standard three.

*The theorem is not proved here.* The file has its statement, for the homotopy groups of a
motivically fibrant space, the two hypotheses from which it is to be derived, and the group theory
of the proof. The argument and the plan are in `research/steinberg-relation.md`.

* `SteinbergRelation`: a class over $`\mathbb{G}_m \times \mathbb{G}_m` that is trivial on both
  axes is trivial at $`(a, 1 - a)`. For $`\pi_1` of all fibrant spaces this says that the suspension
  of $`(\mathbb{A}^1 \smallsetminus \{0, 1\})_+ \to \mathbb{G}_m \wedge \mathbb{G}_m` is null
  (Hoyois); this translation is not in Lean.
* `MayerVietoris`, `LineInvariant`: the hypotheses. Both hold for every motivically fibrant space;
  not proved here.
* `exists_extension`, `st_eq_one`: the two steps of the proof, as statements on groups.

Milnor–Witt K-theory, where the relation is part of the definition, does not occur.

## Generality

Every quasi-compact and separated base scheme: then the base is an object of the site.

## References

* M. Hoyois, _The Steinberg relation_ (2018), for the theorem and the idea of the proof.
* P. Hu, I. Kriz, _The Steinberg relation in A¹-stable homotopy_, IMRN 2001, 907–912.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

noncomputable section

namespace AtlasOfSpheres.Conditional.Steinberg

/-! ## The core of the proof -/

/-- Extension from $`\mathbb{G}_m \times \mathbb{G}_m` to `V`. The groups belong to
`V`, `V₁` $`= \mathbb{G}_m \times \mathbb{G}_m`, `T` and `T'`, opens of the plane, to its part
`X₁` over $`\mathbb{G}_m`, to the line $`\mathbb{G}_m \times 1` and to the base `O`. -/
theorem exists_extension {GV GV₁ GT GT' GX₁ GLine GO : Type*} [Group GV] [Group GV₁] [Group GT]
    [Group GT'] [Group GX₁] [Group GLine] [Group GO] {P₂ P₁ : Type*} (pt : P₂)
    (rV : GV →* GV₁) (r₁ : GV₁ →* GT') (rT : GT →* GT') (rX : GX₁ →* GV₁)
    (d : GT' → P₂) (j : P₂ → P₁) (hj : Function.Injective j)
    (hd₂ : ∀ w, d w = pt → ∃ v t, w = r₁ (rV v) * rT t)
    (hd₁ : ∀ a, j (d (r₁ a)) = j pt)
    (glue : ∀ a t, r₁ a = rT t → ∃ γ, rX γ = a)
    (s : GV₁ →* GLine) (p : GLine →* GV₁) (hline : ∀ γ, rX γ = p (s (rX γ)))
    (cL : GO →* GLine) (cV : GO →* GV) (hc : ∀ c, p (cL c) = rV (cV c))
    (e : GV →* GO) (he : ∀ v, s (rV v) = cL (e v)) (a : GV₁) (ha : s a = 1) :
    ∃ v, rV v = a := by
  obtain ⟨v, t, h⟩ := hd₂ (r₁ a) (hj (hd₁ a))
  obtain ⟨γ, hγ⟩ := glue ((rV v)⁻¹ * a) t (by rw [map_mul, map_inv, h]; group)
  have h1 : (rV v)⁻¹ * a = rV (cV (e v)⁻¹) := by
    rw [← hγ, hline γ, hγ, map_mul, map_inv, ha, he, mul_one, ← map_inv, ← hc, map_inv]
  exact ⟨v * cV (e v)⁻¹, by rw [map_mul, ← h1]; group⟩

/-- The three lines: a class on `V` and one on `W` with the same restriction `α` to
$`\mathbb{G}_m \times \mathbb{G}_m`, glued over the affine line, give that
$`\mathrm{st}^*\alpha` is constant with the value at the base point. -/
theorem st_eq_one {GV GW GG GA GA₀ GA₁ GX GO : Type*} [Group GV] [Group GW] [Group GG] [Group GA]
    [Group GA₀] [Group GA₁] [Group GX] [Group GO]
    (rV : GV →* GG) (rW : GW →* GG) (st : GG →* GX)
    (lV : GV →* GA₁) (lW : GW →* GA₀) (r₁ : GA₁ →* GX) (r₀ : GA₀ →* GX)
    (hV : ∀ v, r₁ (lV v) = st (rV v)) (hW : ∀ w, r₀ (lW w) = st (rW w))
    (a₁ : GA →* GA₁) (a₀ : GA →* GA₀)
    (glue : ∀ x y, r₁ x = r₀ y → ∃ ε, a₁ ε = x ∧ a₀ ε = y)
    (c : GO →* GA) (z : GA₁ →* GO) (hA : ∀ ε, ε = c (z (a₁ ε)))
    (b : GG →* GO) (hb : ∀ v, z (lV v) = b (rV v))
    (α : GG) (hα : b α = 1) (v : GV) (w : GW) (hv : rV v = α) (hw : rW w = α) : st α = 1 := by
  obtain ⟨ε, h₁, -⟩ := glue (lV v) (lW w) (by rw [hV, hW, hv, hw])
  rw [← hv, ← hV, ← h₁, hA ε, h₁, hb, hv, hα, map_one, map_one, map_one]

/-! ## The statement -/

variable (S : Scheme.{u}) [CompactSpace S] [S.IsSeparated]

/-- The base, as an object of the site. -/
def base : SmFtSite S := SmFtSite.mk' (𝟙 S)

/-- $`\mathbb{G}_m \times \mathbb{G}_m`. -/
def gmTwo : SmFtSite S := (base S).gmProdObj.gmProdObj

/-- The first coordinate of $`\mathbb{G}_m \times \mathbb{G}_m`. -/
def coordFst : Γ((gmTwo S).scheme, ⊤)ˣ := gmTautUnit (base S).gmProdObj.str

/-- The second coordinate. -/
def coordSnd : Γ((gmTwo S).scheme, ⊤)ˣ :=
  unitsMap (pullback.snd (gmScheme S).hom (base S).gmProdObj.str) (gmTautUnit (base S).str)

variable {S}

/-- The first unit of a point of $`\mathbb{G}_m \times \mathbb{G}_m`. -/
def fstUnit {U : SmFtSite S} (g : U ⟶ gmTwo S) : Γ(U.scheme, ⊤)ˣ := unitsMap g.hom.left (coordFst S)

/-- The second unit. -/
def sndUnit {U : SmFtSite S} (g : U ⟶ gmTwo S) : Γ(U.scheme, ⊤)ˣ := unitsMap g.hom.left (coordSnd S)

/-- *The Steinberg relation* for a presheaf of groups: an element over
$`\mathbb{G}_m \times \mathbb{G}_m` that is trivial
where one coordinate is `1` is trivial where the coordinates have the sum `1`. -/
def SteinbergRelation (P : (SmFtSite S)ᵒᵖ ⥤ GrpCat.{u}) : Prop :=
  ∀ α : P.obj (op (gmTwo S)),
    (∀ (V : SmFtSite S) (g : V ⟶ gmTwo S), fstUnit g = 1 → P.map g.op α = 1) →
    (∀ (V : SmFtSite S) (g : V ⟶ gmTwo S), sndUnit g = 1 → P.map g.op α = 1) →
    ∀ (U : SmFtSite S) (g : U ⟶ gmTwo S),
      (fstUnit g : Γ(U.scheme, ⊤)) + (sndUnit g : Γ(U.scheme, ⊤)) = 1 → P.map g.op α = 1

/-- *Mayer–Vietoris* for $`\pi_{n+1}` and $`\pi_n` of a fibrant space at distinguished squares. -/
structure MayerVietoris (Z : MotSpaceFtOn S) [Z.IsFibrant] (n : ℕ) where
  /-- The boundary map $`\pi_{n+1}(Z(W)) \to \pi_n(Z(X))`. -/
  d (D : SmFtSite.DistSquare S) : (Z.piGrp n).obj (op D.W) → (Z.piSet n).obj (op D.X)
  /-- It is natural for maps of squares. -/
  d_natural {D D' : SmFtSite.DistSquare S} (fX : D.X ⟶ D'.X) (fU : D.U ⟶ D'.U) (fV : D.V ⟶ D'.V)
    (fW : D.W ⟶ D'.W) (hU : fU ≫ D'.j = D.j ≫ fX) (hV : fV ≫ D'.p = D.p ≫ fX)
    (hWU : fW ≫ D'.wu = D.wu ≫ fU) (hWV : fW ≫ D'.wv = D.wv ≫ fV) (w) :
    d D ((Z.piGrp n).map fW.op w) = (Z.piSet n).map fX.op (d D' w)
  /-- Exactness at `W`. -/
  d_eq_iff (D : SmFtSite.DistSquare S) (w) : d D w = d D 1 ↔
    ∃ u v, w = (Z.piGrp n).map D.wu.op u * (Z.piGrp n).map D.wv.op v
  /-- Exactness at `U` and `V`. -/
  glue (D : SmFtSite.DistSquare S) (u v)
    (h : (Z.piGrp n).map D.wu.op u = (Z.piGrp n).map D.wv.op v) :
    ∃ x, (Z.piGrp n).map D.j.op x = u ∧ (Z.piGrp n).map D.p.op x = v

/-- *Invariance under $`\mathbb{A}^1`* of $`\pi_{n+1}` and $`\pi_n`. -/
structure LineInvariant (Z : MotSpaceFtOn S) [Z.IsFibrant] (n : ℕ) : Prop where
  group (U : SmFtSite S) : Function.Bijective ((Z.piGrp n).map U.affineLineπ.op)
  set (U : SmFtSite S) : Function.Bijective ((Z.piSet n).map U.affineLineπ.op)

end AtlasOfSpheres.Conditional.Steinberg
