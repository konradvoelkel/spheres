# Certificates for derived values

Most values of the atlas are not stated by a source at their cell: the engine (`scripts/atlas/engine.py`) derives them. This note says which kinds of derivation there are, what a certificate for each has to contain, what Lean needs to check it, and in which order to
build them. **Built:** the engine on the typed domain, one kind end to end, the isomorphism rule for $S^2$ and $S^3$, and package 1, the values that rest only on a proved family or vanishing region. **Proposed:** the rest of §5. The rule is in [`SPEC.md`](../SPEC.md) §8.5.

## 1. What a certificate proves, and what it assumes

A certificate is the engine's own account of a derivation: the cited claims it started from, the step, the conclusion. Lean does not run the engine and does not trust it. It proves:

> *If the cited claims are true, the derived values are true.*

This has no `sorry`. It assumes, and does not prove:

- **the cited claims.** They are hypotheses. A second theorem takes them from the statements of the atlas. Where such a statement has no proof, its `sorry` is inherited, and `#print axioms` shows it. Where it is proved, the derived value is proved too;
- **that the Lean statement says what the source says.** That is the work of `citation_checked`, not of Lean;
- **what is not mathematics about groups:** which of several values a cell shows (`resolve`), its status and its verification level. Tests cover these (SPEC §7.7).

So a certificate finds mistakes of the engine: a wrong index, a region that is too large, a value changed on the way. It does not find a wrong citation. If a source is wrong, everything derived from it is wrong in the same way, with a valid certificate.

## 2. The kinds, counted

`uv run python scripts/derivation_certificates.py --counts` (2026-12-29):

| Kind | Values | Cells | Stated | Integral | Proved |
|---|---:|---:|---:|---:|---:|
| `cited`: an entry or a table cell; nothing is derived | 8,237 | 5,030 | 7,651 | 3,867 | 135 |
| `family`: a formula at given parameters | 24,005 | 8,372 | 21,781 | 5,934 | 902 |
| `transport`: along a map that is an isomorphism | 9,933 | 6,743 | 9,875 | 7,699 | 4,331 |
| `rule_vanishing`: a region where all groups are 0 | 6,632 | 5,558 | 4,470 | 4,049 | 306 |
| `base_change`: from one base field to others | 6,355 | 1,459 | 6,355 | 1,388 | 0 |
| `transport_sheaf`: the same as `transport` for sheaves | 2,545 | 860 | 2,545 | 1,592 | 584 |
| `rule_iso`: two spheres with the same groups | 395 | 34 | 395 | 115 | 92 |
| `transport_localized`: an isomorphism after localization | 345 | 27 | 41 | 0 | 0 |
| `rule_sum`: a group as a sum of two others | 341 | 242 | 341 | 227 | 42 |
| `completion`: from a group to its ℓ-completion | 302 | 302 | 302 | 302 | 0 |
| `exact_sequence`: a group between two known ones | 2 | 1 | 0 | 1 | 0 |

- **Values**: all that the engine finds; a cell can have several, from different sources or over different bases. **Cells**: those where one of them is shown over some base. A cell can count in several rows, so the column has no sum.
- **Stated**: the last step is by an item with a Lean statement. **Integral**: the value is a group written out, neither localized nor open. **Proved**: integral, and the last step is proved in Lean (`lean/proved.txt`).
- The kind is that of the *last* step. Before it there can be others: a value goes along one or two maps in most cases, along five in the longest.

Two readings matter for the order of work. In the rows `family` and `rule_vanishing` the last step is the whole derivation: **902 + 306 = 1,208 derived values rest only on items that Lean has proved.** With a certificate they are proved, without new mathematics. In the other rows
the premise still has to be proved, or stays a hypothesis.

## 3. What each kind needs

| Kind | The certificate contains | Lean must know | In the library |
|---|---|---|---|
| `family` | the family, the parameters, the cell, the value | the statement of the family; that the condition holds and the indices agree at these numbers | the statements; three instances are already used in the first certificate, by `decide` |
| `rule_vanishing` | the rule, the cell | the statement of the rule; that the cell lies in the region | the statements, for two thirds of the values |
| `rule_iso` | cited claims; for each value the number of its premise | the isomorphism; equality of two values as written | **built** for $S^2$, $S^3$. The motivic rule `hopf_iso` (27 values) needs its own `Claim` |
| `rule_sum` | the two summands' claims, the result | the splitting; that the engine's rearranged sum is the same group | the splittings of $S^4$ and $S^8$, $\operatorname{SO}(4)$, $\operatorname{SO}(8)$ are proved; rearranging is missing |
| `transport` | the chain: for each step the map rule, the direction, both cells | each map rule as a bijection; that a bijective homomorphism is an isomorphism; how the indices move | Freudenthal's theorem and the maps between classical and $C_2$ groups are proved; the motivic map rules are stated |
| `transport_sheaf` | the same, for sheaves | the same on sections or for sheaves | partly: some map rules are proved, `abh_p1_freudenthal_iso` is stated |
| `base_change` | the base rule, both bases | an isomorphism between the groups over two fields | stated, nothing proved |
| `completion` | the premise, the prime | $\mathbb{Z}/n\otimes\mathbb{Z}_\ell$, $\mathbb{Z}\otimes\mathbb{Z}_\ell$, and sums | only the orders of such products (`Theory/Foundations/PadicTensor.lean`); the rule itself is stated |
| `transport_localized` | the premise, the localization | localized values of both sides | 41 of 345 have a statement |
| `exact_sequence` | the sequence, the known terms | exactness, and the argument for the middle group | no statement; two values, not worth a check of its own |

Two parts are common to several kinds:

- **The notation of a group.** The engine writes a sum in a normal form: $\mathbb{Z}/2\oplus\mathbb{Z}/3$ and $\mathbb{Z}/6$ are the same value. Lean needs a normal form on `Value` with a proof that it keeps the group up to isomorphism (the Chinese remainder theorem is in mathlib). Isomorphism rules
  and most transports do not change the notation and do without it.
- **Conditions and indices.** The regions are expressions evaluated by Python, and the Lean statements have them translated. A certificate evaluates the Lean version at the cell, so it also tests the translation, but only at cells where the engine derived something. It does not notice a
  region that is too small.

## 4. The first certificate

`classical_hopf_iso`: $\pi_i(S^2)\cong\pi_i(S^3)$ for $i\geq3$, by the Hopf fibration. It is proved in Lean and changes no notation, which makes it the simplest kind that covers cells.

- **The program** `scripts/derivation_certificates.py --write` reads what the engine derived and writes `lean/AtlasOfSpheres/Derived/HopfIsomorphism.lean`: 92 cited claims (89 table cells, 3 instances of families) and 92 steps, 53 to $S^2$ and 39 to $S^3$. On 13 cells the value shown
  comes from this rule: $\pi_{25}$ to $\pi_{34}$, $\pi_{45}$ and $\pi_{53}$ of $S^2$, and $\pi_{35}$ of $S^3$. On the others it stands beside a cited one.
- **The check** `IsoRule.check` is a Boolean function that the kernel evaluates. `IsoRule.holds_of_check` proves it sound.
- **`holds_of_cited`**, the theorem of §1, rests on Lean's three standard axioms only. **`holds`** takes the cited claims from the atlas; most of those tables have no proof, so it rests on `sorry`.
- **Not covered:** 276 open values that the rule also carries, with bounds.
- **Refused**, in `tests/test_derivation_certificates.py`: a wrong derived group; a step from the wrong premise; and a wrong group in the cited claim *and* in what follows from it. The last one passes the check, as it must, and fails where the cited claim is compared with the
  statement of the atlas. The test runs Lean only with `LEAN=1`. Smaller refused examples are in `IsomorphismRule.lean` and are checked in every Lean build.

**Lemmas for single values** (package 1, the classical spheres): `lean/AtlasOfSpheres/Derived/ClassicalValues.lean` has one lemma for each of 444 values of `classical_degree` (90), `classical_vanishing` (89),
`pi_i_s1_vanishing` (89), `serre_stem_1` (88) and `serre_stem_2` (88), up to $S^{90}$. These are all the proved families and vanishing rules over the classical spheres with integral values. On 400 of the cells no table or entry has a value. A lemma is the
statement of the item at its numbers, so no list and no check function is needed; all 444 rest on the three standard axioms only.

**Cost**, measured on the module alone with the library built: 3.7 s and 3.6 GB at the peak, of which loading the imports is 2.0 s and 3.4 GB. So a lemma costs about 4 ms.

**Left out:** $\pi_0(S^1)$, which the vanishing rule covers and which is not a group; and the rational values of `serre_rational_unstable_q` and `_zero`, which are localized (`Value` has no rational vector space).

**Vanishing motivic sheaves** (package 1). Besides the classical ones, 763 derived values rest only on proved items through a family or a vanishing region, each on a cell of its own (2026-12-30):

| Shape of the value | Values | Cells shown |
|---|---:|---:|
| a motivic homotopy sheaf is zero (seven families) | 409 | 409 |
| a $C_2$-equivariant group of a sphere, of $\operatorname{SU}(n)$ or $\operatorname{Sp}(n)$ has one element | 192 | 187 |
| a value that is not zero ($C_2$, $\operatorname{SO}(2)$) | 93 | 93 |
| a group is zero as $\simeq$ `Unit` ($C_2$ stable, $\operatorname{SO}(2)$, one classical stable) | 69 | 63 |

All four shapes are built. `Theory/Derivations/SheafVanishing.lean` has the claim `SheafClaim`: $q\leq p$, and over every perfect field the sheaf $\boldsymbol{\pi}_{b+d,b}(S^{p,q})$ is trivial. `Derived/MotivicVanishing.lean` has one lemma for each value, the family at its numbers.

- The claim records **which statement** it makes, the one of the family: the sheaf of sets (35 values, $d=0$), of groups (285) or of abelian groups (89). For 210 of the 285, $d\geq2$, where the atlas speaks of an abelian sheaf: the families `gm_discrete_vanishing` and `gm_smash_discrete_vanishing` state the sheaf of groups, and
  that a trivial sheaf of groups gives the trivial sheaf of abelian groups is not proved in Lean.
- The hypothesis $q\leq p$ is part of the claim because `MotSphere` takes no proof of it and truncates $p-q$.
- **Cost**: the module takes 4.0 s and 3.8 GB at the peak, of which loading the imports is 2.4 s and 3.7 GB.

**The other three shapes**, one claim file and one generated file of lemmas each, in `Theory/Derivations/` and `Derived/`:

| Files | Values | What a claim states |
|---|---:|---|
| `OneElement` | 186 | $q\leq p$, $b\leq a$, and the set of classes has at most one element (it holds the constant map) |
| `NonzeroValues` | 89 | the same bounds, degree at least 1, and an isomorphism to the group the atlas writes, or to $\pi_a(S^p)$ where it names that |
| `ZeroGroups` | 69 | an isomorphism to `Unit` |

All 344 follow from their items and rest on the three standard axioms only. **Left out:** the 10 values of the stable groups $\operatorname{SU}(\infty)$ and $\operatorname{Sp}(\infty)$, 6 one-element sets and 4 nonzero groups: the families give them, but no Lean statement speaks of the
stable groups. On the cells $\pi^{C_2}_{a,2}(S^{1,0})$, $3\leq a\leq7$, the claim is $\cong\pi_a(S^1)$, which is what the atlas shows; that this is 0 comes from another rule, not proved in Lean. A module builds in 3 to 7 s with its imports from the cache, at 3.8 GB.

## 5. The order of work

Each package ends with a certificate, a test with wrong ones, and a new row for "built" above.

1. **Families and vanishing regions, where the item is proved** (1,208 values). Built (§4), except $\pi_0(S^1)$, which is not a group, and the 10 values of the stable groups.
2. **The other families and vanishing regions with a statement** (6,112 more integral values). The same program; these inherit the `sorry` of their item. At 4 ms a lemma, as measured in §4, this is under half a minute, if their statements are as cheap to apply; the alternative is one list for each item, as in §4.
3. **Transport along one proved map rule**, starting with `freudenthal_iso` (3,516 values, classical unstable to stable). `Claim` then has to speak of cells of several atlases.
4. **Chains**: the conclusion of one step is a premise of the next. A list of steps in which each may use earlier ones replaces the two lists of §4.
5. **Sums and normal forms** (`rule_sum`), with the normal form of `Value`.
6. **Completion**, then **sheaves**, then **base change**: here most rules are stated and not proved, so a certificate moves the assumption and removes little.

Not planned: `exact_sequence`, and `transport_localized` before localized values have statements.

**How a derived value becomes "proved" on the site** is undecided. After package 1 Lean knows more than the site shows; a mark for such a value would be a new rule in `SPEC.md` and is Konrad's decision.
