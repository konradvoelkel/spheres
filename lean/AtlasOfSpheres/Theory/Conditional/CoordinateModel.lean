import AtlasOfSpheres.Theory.Conditional.ShiftMap
import AtlasOfSpheres.Theory.Conditional.TwoPrimary109Model

/-!
# Models with coordinates, in several stems

Tools for models of hypotheses that use maps between stems (`ShiftMap`) and one spectral sequence
that converges in two stems.

* `Coord l`: the group $`(\mathbb{Z}/2)^k` with one basis element in each filtration of the list
  `l`, and `coordMap`: a map that sends each coordinate of the target to one of the source or to
  zero. What it does to the filtration is a finite check.
* `outOf`: the projection of a model to its graded group, the other direction of `intoIn`.
* `ShiftMap.ofRaises`: a homomorphism that raises the filtration by $`j` is a map between stems,
  if neither side has differentials; `ShiftMap.comp` and `ShiftMap.precomp` add them.
* `otherStem`, `realizeIn_E_eq`: one spectral sequence with limits in two stems.

## Generality

The groups of `Coord` are killed by $`2`. The rest is for any group and any stems.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open CategoryTheory TauCeti StemSpectralSequence WeaklyConverging ConvergingStem

/-! ## Coordinates -/

/-- The group with one copy of $`\mathbb{Z}/2` for each entry of the list. -/
abbrev Coord (l : List ℤ) : Type := Fin l.length → ZMod 2

/-- Its filtration: the coordinate `c` lies in the filtration `l[c]`. -/
def coordFiltration (l : List ℤ) (h : ∀ x ∈ l, 0 ≤ x) : FiniteFiltration (Coord l) :=
  FiniteFiltration.pi fun c ↦ FiniteFiltration.oneStep (h l[c] (List.getElem_mem c.2))

lemma card_gr_coord {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) (s : ℤ) :
    Nat.card ((coordFiltration l h).Gr s) = 2 ^ l.count s := by
  rw [coordFiltration, FiniteFiltration.card_gr_pi]
  simp only [FiniteFiltration.card_gr_oneStep]
  exact (prod_ite_eq_two_pow l id s).trans rfl

/-- An element lies in $`F^s` if and only if its coordinates of lower filtration are zero. -/
lemma mem_coord {l : List ℤ} (h : ∀ x ∈ l, 0 ≤ x) {s : ℤ} {v : Coord l} :
    v ∈ (coordFiltration l h).stage s ↔ ∀ c : Fin l.length, l[c] < s → v c = 0 := by
  have h1 : ∀ c : Fin l.length, v c ∈ (FiniteFiltration.oneStep
      (h l[c] (List.getElem_mem c.2))).stage s ↔ (l[c] < s → v c = 0) := by
    intro c
    change v c ∈ (if s ≤ l[c] then (⊤ : AddSubgroup (ZMod 2)) else
      if s ≤ l[c] + 1 then ⊥ else ⊥) ↔ _
    by_cases hs : s ≤ l[c]
    · simp only [hs, ite_true, AddSubgroup.mem_top, true_iff]
      exact fun h ↦ absurd h (not_lt.2 hs)
    · simp only [hs, ite_false, ite_self, AddSubgroup.mem_bot]
      exact ⟨fun h _ ↦ h, fun h ↦ h (not_le.1 hs)⟩
  exact ⟨fun hv c ↦ (h1 c).1 (hv c trivial), fun hv c _ ↦ (h1 c).2 (hv c)⟩

lemma two_nsmul_coord {l : List ℤ} (v : Coord l) : 2 • v = 0 :=
  funext fun c ↦ ZModModule.char_nsmul_eq_zero 2 (v c)

/-- The map that takes the coordinate `c` of the target from the coordinate `f c` of the source. -/
def coordMap {l l' : List ℤ} (f : Fin l'.length → Option (Fin l.length)) : Coord l →+ Coord l' where
  toFun v c := (f c).elim 0 v
  map_zero' := funext fun c ↦ by cases f c <;> rfl
  map_add' v w := funext fun c ↦ by
    change (f c).elim 0 (v + w) = (f c).elim 0 v + (f c).elim 0 w
    cases f c <;> simp

/-- *What the map does to the filtration* is a finite check. -/
lemma coordMap_mem {l l' : List ℤ} {h : ∀ x ∈ l, 0 ≤ x} {h' : ∀ x ∈ l', 0 ≤ x}
    {f : Fin l'.length → Option (Fin l.length)} {j : ℤ}
    (hf : ∀ c, ∀ d ∈ f c, l[d] + j ≤ l'[c]) (s : ℤ) (v : Coord l)
    (hv : v ∈ (coordFiltration l h).stage s) :
    coordMap f v ∈ (coordFiltration l' h').stage (s + j) := by
  rw [mem_coord] at hv ⊢
  intro c hc
  change (f c).elim 0 v = 0
  cases hd : f c with
  | none => rfl
  | some d => exact hv d (by have := hf c d hd; lia)

/-- A choice of coordinates, by numbers: entry `c` of the list `L` is the coordinate of the source
for the coordinate `c` of the target, if there is one. -/
def pick (l l' : List ℤ) (L : List (Option ℕ)) (c : Fin l'.length) : Option (Fin l.length) :=
  (L.getD c.1 .none).bind fun k ↦ if h : k < l.length then some ⟨k, h⟩ else .none

/-- The basis element number `k`. -/
def basis (l : List ℤ) (k : ℕ) : Coord l := fun c ↦ if c.1 = k then 1 else 0

lemma basis_mem {l : List ℤ} {h : ∀ x ∈ l, 0 ≤ x} {s : ℤ} (k : ℕ)
    (hk : ∀ c : Fin l.length, l[c] < s → c.1 ≠ k) : basis l k ∈ (coordFiltration l h).stage s :=
  (mem_coord h).2 fun c hc ↦ ite_eq_right (hk c hc)

lemma basis_not_mem {l : List ℤ} {h : ∀ x ∈ l, 0 ≤ x} {s : ℤ} (c : Fin l.length) (hc : l[c] < s) :
    basis l c.1 ∉ (coordFiltration l h).stage s := fun h1 ↦ by
  have h2 := (mem_coord h).1 h1 c hc
  simp [basis] at h2

/-! ## The projection to the graded group -/

variable {G P : Type} [AddCommGroup G] [AddCommGroup P]

section OutOf

variable (n : ℤ) (F : FiniteFiltration G) (N : StemSpectralSequence) {b : ℤ} (hb : 2 ≤ b)
  (hN : ∀ x, Nat.card (N.group b x) = 1) (Y : ℤ × ℤ → AddCommGrpCat.{0})

/-- *The projection of a model to its graded group.* -/
def outOf : realizeIn n F N hb hN Y ⟶ realizeOnly n F where
  f := sndHom N (gradedIn n F Y) ≫ ofIn n F Y ≫ inrHom none (graded F)
  h _ := 𝟙 _
  comm x hx := by
    have h3 : (sndHom N (gradedIn n F Y) ≫ ofIn n F Y ≫ inrHom none (graded F)).limitPageMap x ≫
        (sndHom none (graded F)).limitPageMap x =
          (sndHom N (gradedIn n F Y)).limitPageMap x ≫ (ofIn n F Y).limitPageMap x := by
      rw [← SpectralSequence.limitPageMap_comp, ← SpectralSequence.limitPageMap_comp,
        Category.assoc, Category.assoc, inrHom_sndHom, Category.comp_id]
    have h4 : (FilteredObject.gr (stemDegrees.fil x)).map (𝟙 (filteredObject F)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    refine Eq.trans ?_ ((congrArg (_ ≫ ·) h4).trans (Category.comp_id _)).symm
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans (Category.assoc _ _ _))

end OutOf

/-- The order of a position in the stem of the limit, on any page. -/
lemma card_realizeIn {n : ℤ} {F : FiniteFiltration G} {N : StemSpectralSequence} {b : ℤ}
    {hb : 2 ≤ b} {hN : ∀ x, Nat.card (N.group b x) = 1} {Y : ℤ × ℤ → AddCommGrpCat.{0}} {r : ℤ}
    (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (StemSpectralSequence.group (realizeIn n F N hb hN Y).E r (n, s)) =
      Nat.card (N.group r (n, s)) * Nat.card (F.Gr s) := by
  refine (card_add N (gradedIn n F Y) hr _).trans (congrArg (_ * ·) ?_)
  have h1 := card_add none (graded F) le_rfl (n, s)
  rw [card_none 2 le_rfl, one_mul] at h1
  have h2 : Nat.card ((graded F).group 2 (n, s)) = Nat.card (F.Gr s) :=
    h1.symm.trans (card_realizeOnly s)
  exact (congrArg (fun A : AddCommGrpCat.{0} ↦ Nat.card A) (gradedInX_eq (Y := Y) F rfl)).trans h2

lemma card_realizeOnly_page {n : ℤ} {F : FiniteFiltration G} {r : ℤ} (hr : 2 ≤ r) (s : ℤ) :
    Nat.card (StemSpectralSequence.group (realizeOnly n F).E r (n, s)) = Nat.card (F.Gr s) := by
  have h1 := card_add none (graded F) le_rfl (n, s)
  have h2 := card_add none (graded F) hr (n, s)
  rw [card_none 2 le_rfl, one_mul] at h1
  rw [card_none r hr, one_mul] at h2
  exact h2.trans (h1.symm.trans (card_realizeOnly s))

/-! ## Maps between stems -/

namespace ConvergingStem.ShiftMap

variable {m n : ℤ} {j : ℤ}

/-- A map between stems, followed by a map of converging spectral sequences. -/
def comp {X : ConvergingStem m} {Y Z : ConvergingStem n} (f : ShiftMap X Y j) (φ : Y ⟶ Z) :
    ShiftMap X Z j where
  hom := (onGroups φ).comp f.hom
  page s := (onPageTwo φ (s + j)).comp (f.page s)
  detects h := (f.detects h).map φ

/-- A map between stems after a map of converging spectral sequences. -/
def precomp {W X : ConvergingStem m} {Y : ConvergingStem n} (φ : W ⟶ X) (f : ShiftMap X Y j) :
    ShiftMap W Y j where
  hom := f.hom.comp (onGroups φ)
  page s := (f.page s).comp (onPageTwo φ s)
  detects h := f.detects (Detects.map h φ)

variable {F : FiniteFiltration G} {D : FiniteFiltration P}

/-- Without differentials the page $`2` is the graded group. -/
lemma bijective_cycleClass (s : ℤ) : Function.Bijective
    (cycleClass (isFinite_realize (n := n) (hb := le_rfl) (hN := card_none 2 le_rfl)
      (F := F)) s) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    have h1 := (cycleClass_eq_zero_iff _ a).1 ha
    rw [boundaries_realizeOnly] at h1
    exact Subtype.ext h1
  · intro g
    obtain ⟨⟨p, hp⟩, rfl⟩ := QuotientAddGroup.mk_surjective g
    obtain ⟨a, ha⟩ := exists_detectsAt isFinite_realize hp
    exact ⟨⟨a, mem_permanentCycles ha⟩, cycleClass_eq _ (a := ⟨a, mem_permanentCycles ha⟩) ha hp⟩

/-- The page $`2` of a model without differentials. -/
def pageEquiv (n : ℤ) (F : FiniteFiltration G) (s : ℤ) :
    ((realizeOnly n F).E.page 2 le_rfl).X (n, s) ≃+
      (filtration (isFinite_realize (n := n) (hb := le_rfl) (hN := card_none 2 le_rfl)
        (F := F))).Gr s :=
  (AddSubgroup.topEquiv.symm.trans (AddEquiv.addSubgroupCongr
    (permanentCycles_realizeOnly (D := F) (n, s)).symm)).trans
      (AddEquiv.ofBijective _ (bijective_cycleClass s))

lemma pageEquiv_eq {s : ℤ} {a : ((realizeOnly n F).E.page 2 le_rfl).X (n, s)} {y : G}
    (h : DetectsAt (X := realizeOnly n F) s a y)
    (hy : y ∈ (filtration (isFinite_realize (n := n) (hb := le_rfl) (hN := card_none 2 le_rfl)
      (F := F))).stage s) :
    pageEquiv n F s a = QuotientAddGroup.mk ⟨y, hy⟩ :=
  cycleClass_eq _ (a := ⟨a, mem_permanentCycles h⟩) h hy

/-- The map on the graded groups of a homomorphism that raises the filtration by $`j`. -/
def _root_.AtlasOfSpheres.Conditional.FiniteFiltration.grMap (F : FiniteFiltration G)
    (D : FiniteFiltration P) (f : G →+ P) (hf : ∀ s, ∀ y ∈ F.stage s, f y ∈ D.stage (s + j))
    (s : ℤ) : F.Gr s →+ D.Gr (s + j) :=
  QuotientAddGroup.map _ _ ((f.comp (AddSubgroup.subtype _)).codRestrict (D.stage (s + j))
    fun y ↦ hf s y y.2) fun y hy ↦ by
      have h1 := hf (s + 1) y.1 hy
      rw [add_right_comm] at h1
      exact h1

/-- *A homomorphism that raises the filtration by $`j`* is a map between stems, in models without
differentials. -/
def ofRaises (m n : ℤ) (f : G →+ P) (hf : ∀ s, ∀ y ∈ F.stage s, f y ∈ D.stage (s + j)) :
    ShiftMap (realizeOnly m F) (realizeOnly n D) j :=
  have hf' : ∀ s, ∀ y ∈ (filtration (isFinite_realize (n := m) (hb := le_rfl)
      (hN := card_none 2 le_rfl) (F := F))).stage s, f y ∈ (filtration (isFinite_realize (n := n)
        (hb := le_rfl) (hN := card_none 2 le_rfl) (F := D))).stage (s + j) := by
    rw [filtration_realize, filtration_realize]
    exact hf
  { hom := f
    page := fun s ↦ (pageEquiv n D (s + j)).symm.toAddMonoidHom.comp
      ((FiniteFiltration.grMap _ _ f hf' s).comp (pageEquiv m F s).toAddMonoidHom)
    detects := fun {s a y} h ↦ by
      have hy := ConvergingStem.mem_stage isFinite_realize h
      obtain ⟨b, hb⟩ := exists_detectsAt isFinite_realize (hf' s y hy)
      have h1 : (pageEquiv n D (s + j)).symm
          (FiniteFiltration.grMap _ _ f hf' s (pageEquiv m F s a)) = b :=
        (AddEquiv.symm_apply_eq _).2 ((congrArg (FiniteFiltration.grMap _ _ f hf' s)
          (pageEquiv_eq h hy)).trans (pageEquiv_eq hb (hf' s y hy)).symm)
      exact h1.symm ▸ hb }

end ConvergingStem.ShiftMap

/-! ## One spectral sequence with limits in two stems -/

section Pair

variable (F : FiniteFiltration G) (D : FiniteFiltration P)

/-- The graded groups in the stems $`105` and $`106`, say: `D` in the stem $`n + 1` and `F` in
the stem $`n`. -/
def otherStem (n : ℤ) (D : FiniteFiltration P) (x : ℤ × ℤ) : AddCommGrpCat.{0} :=
  if x.1 = n then (FilteredObject.gr x.2).obj (filteredObject D) else AddCommGrpCat.of PUnit

/-- The two descriptions of the groups agree. -/
lemma gradedInX_otherStem {n n' : ℤ} (h : n ≠ n') :
    gradedInX n F (otherStem n' D) = gradedInX n' D (otherStem n F) := by
  funext x
  by_cases h1 : x.1 = n
  · have h2 : x.1 ≠ n' := fun h2 ↦ h (h1.symm.trans h2)
    simp only [gradedInX, otherStem, h1, h, ite_true, ite_false]
  · by_cases h2 : x.1 = n'
    · simp only [gradedInX, otherStem, h2, h.symm, ite_true, ite_false]
    · simp only [gradedInX, otherStem, h1, h2, ite_false]

/-- *The same spectral sequence converges in both stems.* -/
lemma realizeIn_E_eq {n n' : ℤ} (h : n ≠ n') (N : StemSpectralSequence) {b : ℤ} (hb : 2 ≤ b)
    (hN : ∀ x, Nat.card (N.group b x) = 1) :
    (realizeIn n F N hb hN (otherStem n' D)).E = (realizeIn n' D N hb hN (otherStem n F)).E :=
  congrArg (fun X ↦ N.add (constant X)) (gradedInX_otherStem F D h)

end Pair

end AtlasOfSpheres.Conditional
