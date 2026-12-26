import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# When the image in the cofibre of 2 excludes a hidden 2-extension

An element $`y` of $`\pi_n(S)` is twice another one if and only if its image $`i(y)` in
$`\pi_n(S/2)` is zero. A table of the Adams spectral sequence says something about $`i(y)`, and two
readings of it are easily confused. Let $`y` be detected by $`a \in E_2(S)`:

* _the algebraic image_: $`i_*(a) \neq 0` in $`E_2(S/2)`;
* _the surviving image_: $`i_*(a)` is not hit by a differential of $`S/2`, so it is not zero in
  $`E_\infty(S/2)`.

The second excludes a hidden 2-extension onto $`y` (`CofibrePosition.not_two_dvd`), the first does
not (`exists_two_dvd_of_algebraicImage`): in $`S/2` more classes can be hit than in $`S`. The first
check of the stem 86 (2026-12-26) used the first reading for the second.

What a formal proof makes of the mistake is in `research/conditional-stems.md`: with the row stated
as the algebraic image, the step to "not divisible by 2" has no proof, as the example shows. With
the row stated as $`i(y) \neq 0`, the proof is one line (`not_two_dvd_of_image_ne_zero`), and Lean
does not object: the mistake is then in the hypothesis.

## Generality

One position of a map of spectral sequences, for any abelian groups. A `CofibrePosition` has what
the spectral sequences give at this position. `CofibreMap.position` in `MapOfStems.lean` makes one
from a map of converging spectral sequences; the example with a hidden extension is given only as a
position.
-/

namespace AtlasOfSpheres.Conditional

/-- What the Adams spectral sequences of $`S` and $`S/2` give at one position, for the map
$`i \colon \pi_n(S) \to \pi_n(S/2)`. -/
structure CofibrePosition where
  /-- The group $`\pi_n(S)`. -/
  S : Type
  /-- The group $`\pi_n(S/2)`. -/
  C : Type
  /-- The permanent cycles of $`E_2(S)` at the position. -/
  A : Type
  /-- The permanent cycles of $`E_2(S/2)` at the position. -/
  A' : Type
  [groupS : AddCommGroup S]
  [groupC : AddCommGroup C]
  [groupA : AddCommGroup A]
  [groupA' : AddCommGroup A']
  /-- The map $`i`. -/
  i : S →+ C
  /-- *Exactness* of $`\pi_n(S) \xrightarrow{2} \pi_n(S) \xrightarrow{i} \pi_n(S/2)`. -/
  i_eq_zero_iff : ∀ y, i y = 0 ↔ ∃ z, 2 • z = y
  /-- The map $`i_*` on $`E_2`. -/
  alg : A →+ A'
  /-- The classes of $`E_2(S)` that are hit by a differential. -/
  hit : AddSubgroup A
  /-- The classes of $`E_2(S/2)` that are hit by a differential. -/
  hit' : AddSubgroup A'
  /-- "The element $`y` is detected by $`a`." -/
  Detects : A → S → Prop
  /-- The same for $`S/2`. -/
  Detects' : A' → C → Prop
  /-- A map of spectral sequences: if $`a` detects $`y` and $`i_*(a)` is not hit, then $`i_*(a)`
  detects $`i(y)`. -/
  detects_map : ∀ a y, Detects a y → alg a ∉ hit' → Detects' (alg a) (i y)
  /-- An element detected by a class that is not hit is not zero. -/
  ne_zero_of_detects : ∀ a y, a ∉ hit → Detects a y → y ≠ 0
  /-- The same for $`S/2`. -/
  ne_zero_of_detects' : ∀ a y, a ∉ hit' → Detects' a y → y ≠ 0

namespace CofibrePosition

attribute [instance] groupS groupC groupA groupA'

variable (P : CofibrePosition)

/-- If $`i(y) \neq 0` in $`\pi_n(S/2)`, then $`y` is not twice another element. The hypothesis is
about homotopy, not about a row of a table. -/
theorem not_two_dvd_of_image_ne_zero {y : P.S} (h : P.i y ≠ 0) : ¬ ∃ z, 2 • z = y :=
  fun h2 ↦ h ((P.i_eq_zero_iff y).2 h2)

/-- *The surviving image excludes a hidden extension.* If $`a` detects $`y` and $`i_*(a)` is not hit
by a differential of $`S/2`, then $`y` is not twice another element. -/
theorem not_two_dvd {a : P.A} {y : P.S} (h : P.Detects a y) (ha : P.alg a ∉ P.hit') :
    ¬ ∃ z, 2 • z = y :=
  P.not_two_dvd_of_image_ne_zero (P.ne_zero_of_detects' _ _ ha (P.detects_map a y h ha))

end CofibrePosition

/-- The smallest example of a hidden extension that the algebraic image does not see:
$`\pi_n(S) = \mathbb{Z}/4` with $`y = 2` detected by $`a`, $`\pi_n(S/2) = \mathbb{Z}/2`, and
$`i_*(a) \neq 0` is hit by a differential of $`S/2`. -/
def hiddenExtension : CofibrePosition where
  S := ZMod 4
  C := ZMod 2
  A := ZMod 2
  A' := ZMod 2
  i := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
  i_eq_zero_iff := by decide
  alg := AddMonoidHom.id _
  hit := ⊥
  hit' := ⊤
  Detects a y := a = 1 ∧ y = 2
  Detects' _ _ := False
  detects_map _ _ _ h := (h (AddSubgroup.mem_top _)).elim
  ne_zero_of_detects := by rintro a y - ⟨-, rfl⟩; decide
  ne_zero_of_detects' _ _ _ h := h.elim

/-- *The algebraic image does not exclude a hidden extension.* There is a position with a class $`a`
that is not hit and detects $`y`, with $`i_*(a) \neq 0`, and $`y` is twice another element. So the
reading of the first check of the stem 86 is not a rule. -/
theorem exists_two_dvd_of_algebraicImage :
    ∃ (P : CofibrePosition) (a : P.A) (y : P.S),
      P.Detects a y ∧ a ∉ P.hit ∧ P.alg a ≠ 0 ∧ ∃ z, 2 • z = y :=
  ⟨hiddenExtension, (1 : ZMod 2), (2 : ZMod 4), ⟨rfl, rfl⟩,
    fun h ↦ absurd (AddSubgroup.mem_bot.1 h) (by decide : (1 : ZMod 2) ≠ 0),
    (by decide : (1 : ZMod 2) ≠ 0), (1 : ZMod 4), (by decide : 2 • (1 : ZMod 4) = 2)⟩

end AtlasOfSpheres.Conditional
