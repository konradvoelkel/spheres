import AtlasOfSpheres.Theory.Conditional.ShiftMap

/-!
# One rule for extensions: classes that detect an element killed by $`p`

*Conditional.* To know a group from its spectral sequence one often needs that a class on the page
$`2` detects an element of the group that $`p` kills. Such elements come from a map of spectra with
a shift of the filtration whose image $`p` kills: the boundary map of a cofibre sequence, by the
geometric boundary theorem, or the product with a class of order $`p`. Here this is one rule.

* `ConvergingStem.killedClasses`: the classes of a position that detect an element killed by $`p`.
  Classes that are hit are among them.
* `KilledMap`: a `ShiftMap` whose image is killed by $`p`. It takes permanent cycles to such classes
  (`KilledMap.map_le_killedClasses`).
* `ConvergingStem.exists_killed`: such a class that is not hit gives an element of order dividing
  $`p` in exactly its filtration.
* `ConvergingStem.exists_killed_pair`: two such classes that are independent modulo the hit ones give
  two elements that are independent modulo the higher filtration.
* `ConvergingStem.stage_le_sup_killedBy`: if every permanent cycle of a filtration is such a class,
  there is no hidden extension by $`p` from that filtration.

## The hypotheses

The deductions are proved. What is assumed where they are used is the data of a `KilledMap`:

* that a map of spectra gives the map on the groups and on the page $`2`, with the property
  `ShiftMap.detects`. For the boundary map $`h \colon Y \to \Sigma W` of a cofibre sequence with
  $`E_*(h) = 0` this is the geometric boundary theorem (Ravenel, Theorem 2.3.4(a)–(c), p. 54), with
  $`j = 1` and the connecting homomorphism on the page $`2`; for the product with a class of the
  sphere it is Theorem 2.3.3 there;
* that $`p` kills the image: exactness of the homotopy groups, or $`p \alpha = 0`.

None of this is proved in Lean.

## Generality

Any stems, any prime, any shift, any spectral sequences with this indexing.

## References

D. C. Ravenel, _Complex cobordism and stable homotopy groups of spheres_, 2nd ed. (online),
§2.3, pp. 53–54.
-/

noncomputable section

namespace AtlasOfSpheres.Conditional

open TauCeti WeaklyConverging StemSpectralSequence

namespace ConvergingStem

variable {n : ℤ} (X : ConvergingStem n)

/-- The pairs of a class of the position $`(n, s)` and an element that it detects. -/
def detections (s : ℤ) : AddSubgroup ((X.E.page 2).X (n, s) × X.Group) where
  carrier := {q | DetectsAt s q.1 q.2}
  zero_mem' := Detects.zero_of_mem_next (X := X) (x := (n, s)) (Set.mem_singleton _) (zero_mem _)
  add_mem' h h' := Detects.add h h'
  neg_mem' := fun {q} h ↦ by
    have h0 : DetectsAt (X := X) s 0 0 :=
      Detects.zero_of_mem_next (X := X) (x := (n, s)) (Set.mem_singleton _) (zero_mem _)
    have := Detects.sub h0 h
    rwa [zero_sub, zero_sub] at this

/-- *The classes that detect an element killed by $`p`.* -/
def killedClasses (p : ℕ) (s : ℤ) : AddSubgroup ((X.E.page 2).X (n, s)) :=
  (X.detections s ⊓ AddSubgroup.prod ⊤ (killedBy X.Group p)).map (AddMonoidHom.fst _ _)

variable {X} {p : ℕ} {s : ℤ}

lemma mem_killedClasses {b : (X.E.page 2 le_rfl).X (n, s)} :
    b ∈ X.killedClasses p s ↔ ∃ z : X.Group, p • z = 0 ∧ DetectsAt s b z := by
  constructor
  · rintro ⟨q, ⟨hd, -, hk⟩, rfl⟩
    exact ⟨q.2, hk, hd⟩
  · rintro ⟨z, hk, hd⟩
    exact ⟨(b, z), ⟨hd, AddSubgroup.mem_top b, hk⟩, rfl⟩

/-- *A class that is hit detects $`0`*, so it is among them. -/
theorem boundaries_le_killedClasses :
    boundaries X.E (n, s) ≤ X.killedClasses p s := by
  intro b hb
  have hc : b ∈ permanentCycles X.E (n, s) :=
    carrier_mono (X.E.infiniteBoundaries_le_infiniteCycles (n, s)) hb
  obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := X) (x := (n, s)) (Set.mem_singleton _) hc
  have h1 : DetectsAt (X := X) s 0 y := Detects.zero_of_mem_next (X := X) (x := (n, s))
    (Set.mem_singleton _) ((Detects.mem_next_iff (X := X) (x := (n, s)) hy).2 hb)
  have h2 := Detects.sub hy h1
  rw [sub_zero, sub_self] at h2
  exact mem_killedClasses.2 ⟨0, smul_zero _, h2⟩

/-- *An element in the filtration of its class*: a class that detects an element killed by $`p` and
is not hit gives one that lies in $`F^s` and not in $`F^{s+1}`. -/
theorem exists_killed (h : X.IsFinite) {b : (X.E.page 2 le_rfl).X (n, s)}
    (hb : b ∈ X.killedClasses p s) (h0 : b ∉ boundaries X.E (n, s)) :
    ∃ x : X.Group, p • x = 0 ∧ x ∈ (filtration h).stage s ∧
      x ∉ (filtration h).stage (s + 1) := by
  obtain ⟨x, hx, hd⟩ := mem_killedClasses.1 hb
  exact ⟨x, hx, ConvergingStem.mem_stage h hd, fun h1 ↦ h0 ((mem_stage_succ_iff h hd).1 h1)⟩

/-- *Two independent classes give two independent elements.* -/
theorem exists_killed_pair (h : X.IsFinite) {b c : (X.E.page 2 le_rfl).X (n, s)}
    (hb : b ∈ X.killedClasses p s) (hc : c ∈ X.killedClasses p s)
    (h0 : b ∉ boundaries X.E (n, s))
    (h1 : c ∉ boundaries X.E (n, s) ⊔ AddSubgroup.zmultiples b) :
    ∃ x y : X.Group, p • x = 0 ∧ p • y = 0 ∧ x ∈ (filtration h).stage s ∧
      y ∈ (filtration h).stage s ∧ x ∉ (filtration h).stage (s + 1) ∧
      y ∉ (filtration h).stage (s + 1) ⊔ AddSubgroup.zmultiples x := by
  obtain ⟨x, hx, hd⟩ := mem_killedClasses.1 hb
  obtain ⟨y, hy, he⟩ := mem_killedClasses.1 hc
  refine ⟨x, y, hx, hy, ConvergingStem.mem_stage h hd, ConvergingStem.mem_stage h he,
    fun hx1 ↦ h0 ((mem_stage_succ_iff h hd).1 hx1), fun hy1 ↦ h1 ?_⟩
  obtain ⟨w, hw, v, hv, hwv⟩ := AddSubgroup.mem_sup.1 hy1
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hv
  have h2 : DetectsAt (X := X) s (c - k • b) (y - k • x) :=
    sub_mem (H := X.detections s) (x := (c, y)) (y := k • (b, x)) he (zsmul_mem hd k)
  have h3 : y - k • x = w := by rw [← hwv, add_sub_cancel_right]
  have h4 := (mem_stage_succ_iff h h2).1 (h3 ▸ hw)
  exact AddSubgroup.mem_sup.2 ⟨_, h4, k • b,
    zsmul_mem (AddSubgroup.mem_zmultiples b) k, sub_add_cancel _ _⟩

/-- *No hidden extension*: if every permanent cycle of the position detects an element killed by
$`p`, then every element of $`F^s` is such an element up to $`F^{s+1}`. -/
theorem stage_le_sup_killedBy (h : X.IsFinite)
    (hs : permanentCycles X.E (n, s) ≤ X.killedClasses p s) :
    (filtration h).stage s ≤ (filtration h).stage (s + 1) ⊔ killedBy X.Group p := by
  intro x hx
  obtain ⟨b, hb⟩ := exists_detectsAt h hx
  obtain ⟨z, hz, hd⟩ := mem_killedClasses.1 (hs (mem_permanentCycles hb))
  have h1 := Detects.sub hb hd
  rw [sub_self] at h1
  exact AddSubgroup.mem_sup.2 ⟨x - z, (mem_stage_succ_iff h h1).2 (zero_mem _), z, hz,
    sub_add_cancel _ _⟩

end ConvergingStem

open ConvergingStem

/-- *A map into the stem $`n` that raises the filtration by $`j` and whose image $`p` kills.* The
boundary map of a cofibre sequence and the product with a class of order $`p` are of this kind. -/
structure KilledMap (p : ℕ) {n : ℤ} (X : ConvergingStem n) (j : ℤ) where
  /-- The stem of the source. -/
  stem : ℤ
  /-- The spectral sequence of the source. -/
  source : ConvergingStem stem
  /-- The map, on the groups and on the page $`2` (`ShiftMap.detects` is the hypothesis). -/
  map : ShiftMap source X j
  /-- $`p` kills the image. -/
  killed : ∀ y, p • map.hom y = 0

namespace KilledMap

variable {p : ℕ} {n j : ℤ} {X : ConvergingStem n} (f : KilledMap p X j)

/-- *A permanent cycle goes to a class that detects an element killed by $`p`.* -/
theorem page_mem_killedClasses {t : ℤ} {a : (f.source.E.page 2 le_rfl).X (f.stem, t)}
    (ha : a ∈ permanentCycles f.source.E (f.stem, t)) :
    f.map.page t a ∈ X.killedClasses p (t + j) := by
  obtain ⟨y, hy⟩ := Detects.exists_of_mem (X := f.source) (x := (f.stem, t))
    (Set.mem_singleton _) ha
  exact mem_killedClasses.2 ⟨f.map.hom y, f.killed y, f.map.detects hy⟩

/-- The same for all permanent cycles of a position. -/
theorem map_le_killedClasses (t : ℤ) :
    (permanentCycles f.source.E (f.stem, t)).map (f.map.page t) ≤ X.killedClasses p (t + j) := by
  rintro _ ⟨a, ha, rfl⟩
  exact f.page_mem_killedClasses ha

end KilledMap

end AtlasOfSpheres.Conditional
